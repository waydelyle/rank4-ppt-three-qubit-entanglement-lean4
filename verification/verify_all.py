#!/usr/bin/env python3
"""
Self-Contained Exact Algebraic, Lean-Static, and Release-Integrity Verifier
for Rank-4 Three-Qubit PPT States.

Verification order (semantic-first, single-read bytes_cache):
  1. All 9 exact algebraic state certificates in data/ over Q(sqrt(d))[i].
  2. Chen-Han-Kye (2017, eq. 21) / Han-Kye (2016, Thm 4.1) X-state checks.
  3. Exact 16 x 16 rational Q[i] symmetric extension at k = 7/6 across all 16 PTs.
  4. High-precision 50-decimal-place verification of data/exact_constants.json.
  5. Strict CSV & mathematical verification of data/extension_curve.csv.
  6. 12 hostile negative controls.
  7. Static Lean 4 audit (exact 9-file recursive inventory across the entire repo,
     comment/string/char-aware forbidden token scan, exact 547/748 decl counts,
     130 AxiomAudit.lean directives).
  8. Release integrity checks reusing the same bytes_cache: closed-schema
     .zenodo.json + ORCID ISO 7064 MOD 11-2, full PNG structural + Pillow checks,
     pinned immutable release SHA-256 digests, sorted LF-only SHA256SUMS,
     zero-exclusion recursive repository inventory, and strict .git validation.
"""

from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import copy
import decimal
import math
import os
import random
import re
import struct
import tempfile
import zlib
from fractions import Fraction
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
if os.fspath(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, os.fspath(SCRIPT_DIR))

import audit_lean_axioms
from release_guard import (
    _paeth_predictor,
    _unfilter_scanlines,
    _validate_json_tree,
    parse_strict_csv_bytes,
    parse_strict_float_token,
    parse_strict_json_bytes,
    parse_strict_json_text,
    read_regular_file_bytes,
    require,
    require_bool,
    require_bytes,
    require_finite_number,
    require_int,
    require_str,
    resolve_safe_path,
    run_release_integrity_checks,
    validate_orcid,
    validate_png_bytes,
)

ROOT = SCRIPT_DIR.parent
DATA_DIR = ROOT / "data"

_RADICAL_SCALAR_RE = re.compile(r"\A([+-]?(?:[1-9][0-9]*|0))?\*?sqrt\(([1-9][0-9]*)\)(?:/([1-9][0-9]*))?\Z")
_RATIONAL_SCALAR_RE = re.compile(r"\A-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?\Z")
_FIFTY_DP_RE = re.compile(r"\A0\.[0-9]{50}\Z")

EXTENSION_CURVE_HEADERS: tuple[str, ...] = (
    "a",
    "noise_sdp",
    "status",
    "max_constraint_violation",
)
VALID_SDP_STATUSES: frozenset[str] = frozenset({"optimal", "optimal_inaccurate"})


def _to_exact_fraction(value: object, name: str) -> Fraction:
    if isinstance(value, Fraction):
        return value
    if type(value) is int:
        return Fraction(value)
    raise ValueError(f"{name} must be Fraction or exact int, got {type(value).__name__}")


def _parse_rational_str(token: str, name: str = "rational") -> Fraction:
    require_str(token, name, non_empty=True)
    if _RATIONAL_SCALAR_RE.fullmatch(token) is None:
        raise ValueError(f"{name}: invalid rational token {token!r}")
    if token == "-0" or token.startswith("-0/"):
        raise ValueError(f"{name}: negative zero rejected")
    return Fraction(token)


# ---------------------------------------------------------------------------
# 1. Exact field Q(sqrt(d))[i]
# ---------------------------------------------------------------------------

class QuadC:
    """Exact element a + b*sqrt(d) + i*(c + e*sqrt(d)) over Q(sqrt(d))[i]."""

    __slots__ = ("a", "b", "c", "e", "d")

    def __init__(
        self,
        a: Fraction | int = 0,
        b: Fraction | int = 0,
        c: Fraction | int = 0,
        e: Fraction | int = 0,
        d: int = 1,
    ) -> None:
        require_int(d, "d", lo=1)
        fa = _to_exact_fraction(a, "a")
        fb = _to_exact_fraction(b, "b")
        fc = _to_exact_fraction(c, "c")
        fe = _to_exact_fraction(e, "e")
        r = math.isqrt(d)
        if r * r == d:
            fa = fa + fb * r
            fb = Fraction(0)
            fc = fc + fe * r
            fe = Fraction(0)
            d = 1
        self.a = fa
        self.b = fb
        self.c = fc
        self.e = fe
        self.d = d

    @staticmethod
    def zero(d: int) -> "QuadC":
        require_int(d, "d", lo=1)
        return QuadC(0, 0, 0, 0, d)

    @staticmethod
    def one(d: int) -> "QuadC":
        require_int(d, "d", lo=1)
        return QuadC(1, 0, 0, 0, d)

    @staticmethod
    def imag_unit(d: int) -> "QuadC":
        require_int(d, "d", lo=1)
        return QuadC(0, 0, 1, 0, d)

    def _check(self, other: "QuadC") -> int:
        if not isinstance(other, QuadC):
            raise ValueError(f"Expected QuadC, got {type(other).__name__}")
        if self.d == other.d:
            return self.d
        if self.d == 1:
            return other.d
        if other.d == 1:
            return self.d
        raise ValueError(f"Incompatible quadratic fields: {self.d} vs {other.d}")

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, QuadC):
            return False
        if self.b == 0 and self.e == 0 and other.b == 0 and other.e == 0:
            return self.a == other.a and self.c == other.c
        self._check(other)
        return (
            self.a == other.a
            and self.b == other.b
            and self.c == other.c
            and self.e == other.e
        )

    def is_zero(self) -> bool:
        return self.a == 0 and self.b == 0 and self.c == 0 and self.e == 0

    def is_real(self) -> bool:
        return self.c == 0 and self.e == 0

    def conj(self) -> "QuadC":
        return QuadC(self.a, self.b, -self.c, -self.e, self.d)

    def __neg__(self) -> "QuadC":
        return QuadC(-self.a, -self.b, -self.c, -self.e, self.d)

    def __add__(self, other: "QuadC") -> "QuadC":
        d = self._check(other)
        return QuadC(
            self.a + other.a,
            self.b + other.b,
            self.c + other.c,
            self.e + other.e,
            d,
        )

    def __sub__(self, other: "QuadC") -> "QuadC":
        d = self._check(other)
        return QuadC(
            self.a - other.a,
            self.b - other.b,
            self.c - other.c,
            self.e - other.e,
            d,
        )

    def __mul__(self, other: "QuadC") -> "QuadC":
        d = self._check(other)
        ra = self.a * other.a + self.b * other.b * d
        rb = self.a * other.b + self.b * other.a
        ia = self.c * other.c + self.e * other.e * d
        ib = self.c * other.e + self.e * other.c
        xa = self.a * other.c + self.b * other.e * d + self.c * other.a + self.e * other.b * d
        xb = self.a * other.e + self.b * other.c + self.c * other.b + self.e * other.a
        return QuadC(ra - ia, rb - ib, xa, xb, d)

    def inv(self) -> "QuadC":
        if self.is_zero():
            raise ZeroDivisionError("Inverse of zero QuadC")
        c = self.conj()
        prod = self * c
        require(prod.is_real(), "Norm product in QuadC.inv must be real")
        u, v = prod.a, prod.b
        denom = u * u - v * v * self.d
        if denom == 0:
            raise ZeroDivisionError("Zero norm in QuadC")
        return c * QuadC(u / denom, -v / denom, 0, 0, self.d)

    def __truediv__(self, other: "QuadC") -> "QuadC":
        if not isinstance(other, QuadC):
            raise ValueError(f"Expected QuadC divisor, got {type(other).__name__}")
        return self * other.inv()

    def real_sign(self) -> int:
        if not self.is_real():
            raise ValueError("Non-real QuadC in real_sign")
        a, b, d = self.a, self.b, self.d
        if a == 0 and b == 0:
            return 0
        if a >= 0 and b >= 0:
            return 1
        if a <= 0 and b <= 0:
            return -1
        lhs = a * a
        rhs = b * b * d
        if lhs == rhs:
            raise ValueError(f"Unexpected square relation for d={d}")
        if a > 0:
            return 1 if lhs > rhs else -1
        return 1 if rhs > lhs else -1

    def to_decimal(self, prec: int = 80) -> decimal.Decimal:
        require_int(prec, "prec", lo=1, hi=10000)
        if not self.is_real():
            raise ValueError("Cannot convert non-real QuadC to Decimal")
        with decimal.localcontext() as ctx:
            ctx.prec = prec
            da = decimal.Decimal(self.a.numerator) / decimal.Decimal(self.a.denominator)
            db = decimal.Decimal(self.b.numerator) / decimal.Decimal(self.b.denominator)
            return da + db * decimal.Decimal(self.d).sqrt()

    def complexity(self) -> int:
        return (
            self.a.numerator.bit_length()
            + self.a.denominator.bit_length()
            + self.b.numerator.bit_length()
            + self.b.denominator.bit_length()
        )

    def __repr__(self) -> str:
        return f"QuadC({self.a}, {self.b}, {self.c}, {self.e}, d={self.d})"


def parse_scalar(obj: object, d: int) -> QuadC:
    require_int(d, "d", lo=1)
    if type(obj) is int:
        return QuadC(obj, 0, 0, 0, d)
    if type(obj) is str:
        m = _RADICAL_SCALAR_RE.fullmatch(obj)
        if m is not None:
            g1 = m.group(1)
            if g1 in (None, "", "+"):
                num = 1
            elif g1 == "-":
                num = -1
            else:
                if g1 == "-0":
                    raise ValueError("Negative zero rejected in radical scalar")
                num = int(g1)
            rad = int(m.group(2))
            den = int(m.group(3)) if m.group(3) else 1
            if rad != d:
                raise ValueError(f"Radical {rad} != field_d {d} in {obj!r}")
            return QuadC(0, Fraction(num, den), 0, 0, d)
        return QuadC(_parse_rational_str(obj, "scalar"), 0, 0, 0, d)
    if type(obj) is list and len(obj) == 4:
        parts: list[Fraction] = []
        for idx, item in enumerate(obj):
            if type(item) is int:
                parts.append(Fraction(item))
            elif type(item) is str:
                parts.append(_parse_rational_str(item, f"scalar[{idx}]"))
            else:
                raise ValueError(f"Unsupported scalar component type at index {idx}: {type(item).__name__}")
        return QuadC(parts[0], parts[1], parts[2], parts[3], d)
    raise ValueError(f"Unsupported scalar format: {type(obj).__name__}")


def parse_matrix(
    mat_json: object,
    d: int,
    *,
    expected_rows: int | None = None,
    expected_cols: int | None = None,
) -> list[list[QuadC]]:
    require_int(d, "d", lo=1)
    if expected_rows is not None:
        require_int(expected_rows, "expected_rows", lo=1)
    if expected_cols is not None:
        require_int(expected_cols, "expected_cols", lo=1)
    if type(mat_json) is not list or not mat_json:
        raise ValueError("Matrix must be a non-empty list of rows")
    if expected_rows is not None and len(mat_json) != expected_rows:
        raise ValueError(f"Matrix row count {len(mat_json)} != expected {expected_rows}")
    cols: int | None = expected_cols
    out: list[list[QuadC]] = []
    for r_idx, row in enumerate(mat_json):
        if type(row) is not list or not row:
            raise ValueError(f"Matrix row {r_idx} must be a non-empty list")
        if cols is None:
            cols = len(row)
        elif len(row) != cols:
            raise ValueError(f"Matrix row {r_idx} column count {len(row)} != expected {cols}")
        out.append([parse_scalar(x, d) for x in row])
    return out


# ---------------------------------------------------------------------------
# 2. Exact matrix algebra & pivoted Sylvester congruence PSD + rank test
# ---------------------------------------------------------------------------

def mat_zero(n: int, m: int, d: int) -> list[list[QuadC]]:
    require_int(n, "n", lo=1)
    require_int(m, "m", lo=1)
    require_int(d, "d", lo=1)
    z = QuadC.zero(d)
    return [[z for _ in range(m)] for _ in range(n)]


def mat_eye(n: int, d: int) -> list[list[QuadC]]:
    require_int(n, "n", lo=1)
    require_int(d, "d", lo=1)
    M = mat_zero(n, n, d)
    one = QuadC.one(d)
    for i in range(n):
        M[i][i] = one
    return M


def mat_eq(A: list[list[QuadC]], B: list[list[QuadC]]) -> bool:
    if len(A) != len(B) or len(A[0]) != len(B[0]):
        return False
    return all(A[i][j] == B[i][j] for i in range(len(A)) for j in range(len(A[0])))


def mat_add(A: list[list[QuadC]], B: list[list[QuadC]]) -> list[list[QuadC]]:
    require(len(A) == len(B) and len(A[0]) == len(B[0]), "mat_add dimension mismatch")
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_scale(s: QuadC, A: list[list[QuadC]]) -> list[list[QuadC]]:
    if not isinstance(s, QuadC):
        raise ValueError("mat_scale scalar must be QuadC")
    return [[s * A[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_mul(A: list[list[QuadC]], B: list[list[QuadC]]) -> list[list[QuadC]]:
    n, k_dim, m = len(A), len(A[0]), len(B[0])
    require(k_dim == len(B), "mat_mul inner dimension mismatch")
    d = A[0][0].d
    out = mat_zero(n, m, d)
    for i in range(n):
        for k in range(k_dim):
            aik = A[i][k]
            if aik.is_zero():
                continue
            for j in range(m):
                bkj = B[k][j]
                if not bkj.is_zero():
                    out[i][j] = out[i][j] + aik * bkj
    return out


def mat_trans(A: list[list[QuadC]]) -> list[list[QuadC]]:
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def mat_dagger(A: list[list[QuadC]]) -> list[list[QuadC]]:
    return [[A[j][i].conj() for j in range(len(A))] for i in range(len(A[0]))]


def mat_trace(A: list[list[QuadC]]) -> QuadC:
    require(len(A) == len(A[0]), "mat_trace requires square matrix")
    acc = QuadC.zero(A[0][0].d)
    for i in range(len(A)):
        acc = acc + A[i][i]
    return acc


def mat_kron(A: list[list[QuadC]], B: list[list[QuadC]]) -> list[list[QuadC]]:
    rA, cA = len(A), len(A[0])
    rB, cB = len(B), len(B[0])
    d = A[0][0].d
    out = mat_zero(rA * rB, cA * cB, d)
    for i in range(rA):
        for j in range(cA):
            aij = A[i][j]
            if aij.is_zero():
                continue
            for p in range(rB):
                for q in range(cB):
                    out[i * rB + p][j * cB + q] = aij * B[p][q]
    return out


def is_hermitian(M: list[list[QuadC]]) -> bool:
    n = len(M)
    if n == 0 or any(len(row) != n for row in M):
        return False
    for i in range(n):
        if not M[i][i].is_real():
            return False
        for j in range(i + 1, n):
            if M[i][j] != M[j][i].conj():
                return False
    return True


def exact_psd_rank(M: list[list[QuadC]]) -> tuple[bool, int, str]:
    """Exact Sylvester congruence elimination over Q(sqrt(d))[i]."""
    if not is_hermitian(M):
        return False, -1, "not Hermitian"
    n = len(M)
    A = [row[:] for row in M]
    active = list(range(n))
    rank = 0
    while active:
        for idx in active:
            s = A[idx][idx].real_sign()
            if s < 0:
                return False, -1, f"negative pivot at index {idx}"
        zeros = [idx for idx in active if A[idx][idx].real_sign() == 0]
        if zeros:
            for z in zeros:
                for j in active:
                    if not A[z][j].is_zero():
                        return False, -1, f"zero diagonal at {z} with nonzero off-diagonal ({z},{j})"
            active = [idx for idx in active if idx not in zeros]
            continue
        p = min(active, key=lambda idx: A[idx][idx].complexity())
        piv = A[p][p]
        inv_piv = piv.inv()
        rem = [idx for idx in active if idx != p]
        for i in rem:
            aip = A[i][p]
            if aip.is_zero():
                continue
            factor = aip * inv_piv
            for j in rem:
                apj = A[p][j]
                if not apj.is_zero():
                    A[i][j] = A[i][j] - factor * apj
        rank += 1
        active = rem
    return True, rank, "OK"


def partial_transpose(
    M: list[list[QuadC]],
    n_qubits: int,
    cuts: tuple[int, ...],
) -> list[list[QuadC]]:
    require_int(n_qubits, "n_qubits", lo=1, hi=10)
    if type(cuts) is not tuple:
        raise ValueError("cuts must be tuple of exact ints")
    seen: set[int] = set()
    mask = 0
    for q in cuts:
        require_int(q, "cut", lo=0, hi=n_qubits - 1)
        if q in seen:
            raise ValueError(f"Duplicate qubit index {q} in cuts")
        seen.add(q)
        mask |= 1 << (n_qubits - 1 - q)

    dim = 1 << n_qubits
    require(len(M) == dim and all(len(row) == dim for row in M), "Matrix dimension mismatch in partial_transpose")
    d = M[0][0].d
    out = mat_zero(dim, dim, d)
    for r in range(dim):
        for c in range(dim):
            diff = (r ^ c) & mask
            out[r ^ diff][c ^ diff] = M[r][c]
    return out


def single_qubit_marginals(rho: list[list[QuadC]]) -> list[list[list[QuadC]]]:
    require(len(rho) == 8 and all(len(row) == 8 for row in rho), "single_qubit_marginals expects 8x8 matrix")
    d = rho[0][0].d
    margs = []
    for target_q in range(3):
        m = mat_zero(2, 2, d)
        shift = 2 - target_q
        for r in range(8):
            rq = (r >> shift) & 1
            r_rest = r & ~(1 << shift)
            for c in range(8):
                cq = (c >> shift) & 1
                c_rest = c & ~(1 << shift)
                if r_rest == c_rest:
                    m[rq][cq] = m[rq][cq] + rho[r][c]
        margs.append(m)
    return margs


def is_lmm(rho: list[list[QuadC]]) -> bool:
    d = rho[0][0].d
    half = QuadC(Fraction(1, 2), 0, 0, 0, d)
    half_I = [[half, QuadC.zero(d)], [QuadC.zero(d), half]]
    return all(mat_eq(m, half_I) for m in single_qubit_marginals(rho))


def lorentz_Q(rho: list[list[QuadC]]) -> QuadC:
    require(len(rho) == 8 and all(len(row) == 8 for row in rho), "lorentz_Q expects 8x8 matrix")
    d = rho[0][0].d
    iY = [[QuadC.zero(d), QuadC.one(d)], [-QuadC.one(d), QuadC.zero(d)]]
    E = mat_kron(mat_kron(iY, iY), iY)
    return -mat_trace(mat_mul(mat_mul(mat_trans(rho), E), mat_mul(rho, E)))


# ---------------------------------------------------------------------------
# 3. Primal and Sym^2(A) dual verifiers
# ---------------------------------------------------------------------------

def qubit_from_bloch(bx: QuadC, by: QuadC, bz: QuadC) -> list[list[QuadC]]:
    if not (isinstance(bx, QuadC) and isinstance(by, QuadC) and isinstance(bz, QuadC)):
        raise ValueError("Bloch components must be QuadC")
    d = bx.d
    half = QuadC(Fraction(1, 2), 0, 0, 0, d)
    one = QuadC.one(d)
    iu = QuadC.imag_unit(d)
    return [
        [half * (one + bz), half * (bx - iu * by)],
        [half * (bx + iu * by), half * (one - bz)],
    ]


def verify_primal(target: list[list[QuadC]], primal_terms: list[dict[str, Any]], d: int) -> None:
    require_int(d, "d", lo=1)
    if type(primal_terms) is not list or not primal_terms:
        raise ValueError("primal_terms must be a non-empty list")
    total_w = QuadC.zero(d)
    accum = mat_zero(8, 8, d)
    one = QuadC.one(d)
    for idx, term in enumerate(primal_terms):
        if type(term) is not dict or set(term.keys()) != {"weight", "bloch"}:
            raise ValueError(f"Primal term {idx} invalid schema")
        w = parse_scalar(term["weight"], d)
        if not w.is_real() or w.real_sign() < 0:
            raise ValueError(f"Primal term {idx} invalid weight")
        total_w = total_w + w
        bloch_list = term["bloch"]
        if type(bloch_list) is not list or len(bloch_list) != 3:
            raise ValueError(f"Primal term {idx} expects 3 Bloch vectors")
        q_mats = []
        for q_idx, bv in enumerate(bloch_list):
            if type(bv) is not list or len(bv) != 3:
                raise ValueError(f"Primal term {idx} site {q_idx} expects 3 coordinates")
            bx, by, bz = [parse_scalar(x, d) for x in bv]
            if not (bx.is_real() and by.is_real() and bz.is_real()):
                raise ValueError(f"Primal term {idx} site {q_idx} non-real Bloch")
            norm_sq = bx * bx + by * by + bz * bz
            if (one - norm_sq).real_sign() < 0:
                raise ValueError(f"Primal term {idx} site {q_idx} Bloch norm > 1")
            q_mats.append(qubit_from_bloch(bx, by, bz))
        prod = mat_kron(mat_kron(q_mats[0], q_mats[1]), q_mats[2])
        accum = mat_add(accum, mat_scale(w, prod))
    if total_w != one:
        raise ValueError("Primal weights do not sum to 1")
    if not mat_eq(accum, target):
        raise ValueError("Primal mixture does not equal target state")


CUT_NAME_MAP: dict[str, tuple[int, ...]] = {
    "NONE": (),
    "A1": (0,),
    "A2": (1,),
    "B": (2,),
    "C": (3,),
    "A1A2": (0, 1),
    "A1B": (0, 2),
    "A1C": (0, 3),
    "A2B": (1, 2),
    "A2C": (1, 3),
    "BC": (2, 3),
}


def sym2A_isometry_int(d: int) -> list[list[QuadC]]:
    require_int(d, "d", lo=1)
    V_int = mat_zero(16, 12, d)
    one = QuadC.one(d)
    for bc in range(4):
        V_int[0 * 8 + 0 * 4 + bc][0 * 4 + bc] = one
        V_int[0 * 8 + 1 * 4 + bc][1 * 4 + bc] = one
        V_int[1 * 8 + 0 * 4 + bc][1 * 4 + bc] = one
        V_int[1 * 8 + 1 * 4 + bc][2 * 4 + bc] = one
    return V_int


def verify_dps_sym2A(
    rho: list[list[QuadC]],
    target: list[list[QuadC]],
    W: list[list[QuadC]],
    cert: dict[str, Any],
    strict_target: bool,
    d: int,
) -> tuple[QuadC, QuadC, QuadC]:
    require_bool(strict_target, "strict_target")
    require_int(d, "d", lo=1)
    if type(cert) is not dict or not {"Q0", "Q_cuts"}.issubset(cert.keys()):
        raise ValueError("witness_cert missing Q0 or Q_cuts")
    if not is_hermitian(W):
        raise ValueError("Witness W is not Hermitian")
    Q0 = parse_matrix(cert["Q0"], d, expected_rows=12, expected_cols=12)
    ok0, _, msg0 = exact_psd_rank(Q0)
    if not ok0:
        raise ValueError(f"Q0 not PSD: {msg0}")

    W_ext = mat_zero(16, 16, d)
    for a1 in range(2):
        for a2 in range(2):
            for bc in range(4):
                r16 = 8 * a1 + 4 * a2 + bc
                for a1p in range(2):
                    for bcp in range(4):
                        c16 = 8 * a1p + 4 * a2 + bcp
                        W_ext[r16][c16] = W[4 * a1 + bc][4 * a1p + bcp]

    q_cuts = cert["Q_cuts"]
    if type(q_cuts) is not dict or not q_cuts:
        raise ValueError("Q_cuts must be a non-empty dict")

    sum_pt = mat_zero(16, 16, d)
    for cut_name, q_json in q_cuts.items():
        if type(cut_name) is not str or cut_name not in CUT_NAME_MAP:
            raise ValueError(f"Unknown cut name {cut_name!r}")
        Q_cut = parse_matrix(q_json, d, expected_rows=16, expected_cols=16)
        okc, _, msgc = exact_psd_rank(Q_cut)
        if not okc:
            raise ValueError(f"Q_cut[{cut_name}] not PSD: {msgc}")
        sum_pt = mat_add(sum_pt, partial_transpose(Q_cut, 4, CUT_NAME_MAP[cut_name]))

    Diff_16 = mat_add(W_ext, mat_scale(-QuadC.one(d), sum_pt))
    V_int = sym2A_isometry_int(d)
    LHS_int = mat_mul(mat_mul(mat_dagger(V_int), Diff_16), V_int)
    for i in range(12):
        for j in range(12):
            si = 2 if 4 <= i < 8 else 1
            sj = 2 if 4 <= j < 8 else 1
            prod_s = si * sj
            if prod_s == 1:
                if LHS_int[i][j] != Q0[i][j]:
                    raise ValueError(f"dps_sym2A mismatch at ({i},{j})")
            elif prod_s == 4:
                if LHS_int[i][j] != QuadC(2, 0, 0, 0, d) * Q0[i][j]:
                    raise ValueError(f"dps_sym2A mismatch at ({i},{j})")
            else:
                if d == 2:
                    if LHS_int[i][j] != QuadC(0, 1, 0, 0, 2) * Q0[i][j]:
                        raise ValueError(f"dps_sym2A mismatch at ({i},{j})")
                elif not (LHS_int[i][j].is_zero() and Q0[i][j].is_zero()):
                    raise ValueError(f"dps_sym2A cross mismatch at ({i},{j})")

    tr_rho = mat_trace(mat_mul(W, rho))
    tr_tgt = mat_trace(mat_mul(W, target))
    tr_mm = mat_trace(W) * QuadC(Fraction(1, 8), 0, 0, 0, d)
    if not (tr_rho.is_real() and tr_tgt.is_real() and tr_mm.is_real()):
        raise ValueError("Non-real witness trace")
    if tr_rho.real_sign() >= 0:
        raise ValueError("Tr(W rho) not negative")
    if strict_target:
        if tr_tgt.real_sign() >= 0:
            raise ValueError("Tr(W target) not strictly negative")
    else:
        if tr_tgt.real_sign() > 0:
            raise ValueError("Tr(W target) positive")
    if tr_mm.real_sign() <= 0:
        raise ValueError("Tr(W I/8) not positive")
    return tr_rho, tr_tgt, tr_mm


# ---------------------------------------------------------------------------
# 4. Verify all 9 algebraic state certificates
# ---------------------------------------------------------------------------

def verify_one_certificate(cert_data: dict[str, Any], source_file: str) -> dict[str, Any]:
    if type(cert_data) is not dict:
        raise ValueError(f"{source_file}: certificate entry must be dict")
    require_str(source_file, "source_file", non_empty=True)
    name = require_str(cert_data.get("name"), f"{source_file}.name", non_empty=True)
    d = require_int(cert_data.get("field_d"), f"{name}.field_d", lo=1)
    rho = parse_matrix(cert_data.get("rho"), d, expected_rows=8, expected_cols=8)
    t = parse_scalar(cert_data.get("visibility"), d)
    if not t.is_real() or t.real_sign() <= 0 or (QuadC.one(d) - t).real_sign() < 0:
        raise ValueError(f"{name}: invalid visibility")

    if not is_hermitian(rho):
        raise ValueError(f"{name}: rho not Hermitian")
    if mat_trace(rho) != QuadC.one(d):
        raise ValueError(f"{name}: Tr(rho) != 1")

    ok, rank, msg = exact_psd_rank(rho)
    if not ok or rank != 4:
        raise ValueError(f"{name}: PSD={ok} rank={rank} msg={msg}")

    is_proj = mat_eq(mat_scale(QuadC(4, 0, 0, 0, d), mat_mul(rho, rho)), rho)
    req_proj = cert_data.get("require_projector", False)
    require_bool(req_proj, f"{name}.require_projector")
    if req_proj and not is_proj:
        raise ValueError(f"{name}: required projector but 4 rho^2 != rho")
    if source_file == "unequal.json" and is_proj:
        raise ValueError(f"{name}: expected non-projector unequal spectrum")

    pt_ranks: dict[str, int] = {}
    for q_idx, label in [(0, "A"), (1, "B"), (2, "C")]:
        ok_pt, r_pt, msg_pt = exact_psd_rank(partial_transpose(rho, 3, (q_idx,)))
        if not ok_pt:
            raise ValueError(f"{name}: PT({label}) not PSD: {msg_pt}")
        pt_ranks[label] = r_pt

    Q = lorentz_Q(rho)
    if not Q.is_real():
        raise ValueError(f"{name}: Q not real")
    if "require_type_I" in cert_data:
        if require_bool(cert_data["require_type_I"], f"{name}.require_type_I") and Q.real_sign() <= 0:
            raise ValueError(f"{name}: expected Type I (Q > 0)")
    if "require_type_II" in cert_data:
        if require_bool(cert_data["require_type_II"], f"{name}.require_type_II") and Q.real_sign() != 0:
            raise ValueError(f"{name}: expected Type II (Q == 0)")

    lmm = is_lmm(rho)
    target = mat_add(
        mat_scale(t, rho),
        mat_scale((QuadC.one(d) - t) * QuadC(Fraction(1, 8), 0, 0, 0, d), mat_eye(8, d)),
    )

    dual_status = "none"
    if cert_data.get("witness") is not None:
        W = parse_matrix(cert_data["witness"], d, expected_rows=8, expected_cols=8)
        strict_w = cert_data.get("strict_witness", False)
        require_bool(strict_w, f"{name}.strict_witness")
        _, tr_tgt, _ = verify_dps_sym2A(rho, target, W, cert_data["witness_cert"], strict_w, d)
        dual_status = f"Sym2A(Q(sqrt({d}))[i], TrWtgt{'<0' if tr_tgt.real_sign() < 0 else '==0'})"

    primal_status = "none"
    if cert_data.get("primal") is not None:
        verify_primal(target, cert_data["primal"], d)
        primal_status = f"exact({len(cert_data['primal'])} terms)"

    return {
        "file": source_file,
        "name": name,
        "d": d,
        "rank": rank,
        "projector": is_proj,
        "lmm": lmm,
        "pt_ranks": pt_ranks,
        "Q_sign": Q.real_sign(),
        "t": t,
        "dual": dual_status,
        "primal": primal_status,
    }


def run_all_9_certificates(
    repo_root: Path = ROOT,
    *,
    bytes_cache: dict[Path, bytes] | None = None,
) -> list[dict[str, Any]]:
    print("=== 1. EXACT ALGEBRAIC CERTIFICATES (9/9 CASES) ===")
    data_dir = repo_root / "data"
    files = ["endpoint.json", "close.json", "single.json", "tilted.json", "biased.json", "unequal.json"]
    results: list[dict[str, Any]] = []
    for fn in files:
        raw = read_regular_file_bytes(data_dir / fn, bytes_cache=bytes_cache)
        data = parse_strict_json_bytes(raw, label=f"data/{fn}", allow_floats=False)
        if type(data) is not dict:
            raise ValueError(f"data/{fn}: top-level JSON must be object")
        if "cases" in data:
            cases = data["cases"]
            if type(cases) is not list or not cases:
                raise ValueError(f"data/{fn}: 'cases' must be non-empty list")
        else:
            cases = [data]
        for c in cases:
            res = verify_one_certificate(c, fn)
            results.append(res)
            print(
                f"  PASS {res['file']:13s} {res['name']:24s} "
                f"rank={res['rank']} proj={str(res['projector']):5s} lmm={str(res['lmm']):5s} "
                f"Q_sign={res['Q_sign']:+d} dual={res['dual']} primal={res['primal']}"
            )
    require(len(results) == 9, f"Expected 9 certificates, got {len(results)}")

    by_name = {r["name"]: r for r in results}
    close_lo = decimal.Decimal(1) - by_name["unequal_close_lower"]["t"].to_decimal(60)
    close_hi = decimal.Decimal(1) - by_name["unequal_close_upper"]["t"].to_decimal(60)
    ep_lo = decimal.Decimal(1) - by_name["unequal_endpoint_lower"]["t"].to_decimal(60)
    ep_hi = decimal.Decimal(1) - by_name["unequal_endpoint_upper"]["t"].to_decimal(60)
    require(
        decimal.Decimal("0.29289290257") < close_lo < close_hi < decimal.Decimal("0.29289304401"),
        "unequal_close outward-rounded interval check failed",
    )
    require(
        decimal.Decimal("0.42264967307") < ep_lo < ep_hi < decimal.Decimal("0.42264978855"),
        "unequal_endpoint outward-rounded interval check failed",
    )
    print("  PASS unequal-spectrum outward-rounded intervals verified")
    return results


# ---------------------------------------------------------------------------
# 5. Chen-Han-Kye (2017, eq. 21) / Han-Kye (2016, Thm 4.1) X-state checks
# ---------------------------------------------------------------------------

def chk_eq21_separable(a_diag: list[float], b_diag: list[float], u: float, v: float) -> bool:
    """
    Han-Kye (2016, Thm 4.1) / Chen-Han-Kye (2017, Thm 3.2, eq. 21) for
    three-qubit X-states with anti-diagonals (u+iv, u-iv, u-iv, u+iv).
    """
    if type(a_diag) is not list or len(a_diag) != 4:
        raise ValueError("a_diag must be list of 4 finite numbers")
    if type(b_diag) is not list or len(b_diag) != 4:
        raise ValueError("b_diag must be list of 4 finite numbers")
    ad = [require_finite_number(x, f"a_diag[{i}]") for i, x in enumerate(a_diag)]
    bd = [require_finite_number(x, f"b_diag[{i}]") for i, x in enumerate(b_diag)]
    uf = require_finite_number(u, "u")
    vf = require_finite_number(v, "v")

    delta = min(
        [math.sqrt(max(0.0, ad[i] * bd[i])) for i in range(4)]
        + [
            (max(0.0, ad[0] * bd[1] * bd[2] * ad[3])) ** 0.25,
            (max(0.0, bd[0] * ad[1] * ad[2] * bd[3])) ** 0.25,
        ]
    )
    rhs = abs(uf) + abs(vf)
    return delta >= rhs - 1e-12


def run_chen_han_kye_checks() -> None:
    print("\n=== 2. CHEN-HAN-KYE (2017, EQ. 21) X-STATE SPECIALIZATION CHECKS ===")
    rng = random.Random(20261230)
    for _ in range(200):
        u = rng.uniform(-1.0, 1.0)
        v = rng.uniform(-1.0, 1.0)
        c1 = complex(u, v)
        c2 = complex(u, -v)
        r = abs(c1)
        require(abs(abs(c2) - r) < 1e-15, "Anti-diagonal magnitude mismatch")
        if r > 0:
            sin_half_phi = abs(2 * u * v) / (u * u + v * v)
            lhs = r * math.sqrt(1.0 + sin_half_phi)
            require(abs(lhs - (abs(u) + abs(v))) < 1e-14, "Phase identity check failed")

    for _ in range(1000):
        c1, c2, c3 = rng.gauss(0, 1), rng.gauss(0, 1), rng.gauss(0, 1)
        nrm = math.sqrt(c1 * c1 + c2 * c2 + c3 * c3)
        c1, c2, c3 = c1 / nrm, c2 / nrm, c3 / nrm
        t = rng.uniform(0.01, 0.99)
        if abs(t * (abs(c1) + abs(c2) + abs(c3)) - 1.0) >= 1e-8:
            a_d = [1 + t * c3, 1 - t * c3, 1 - t * c3, 1 + t * c3]
            b_d = [1 - t * c3, 1 + t * c3, 1 + t * c3, 1 - t * c3]
            require(
                chk_eq21_separable(a_d, b_d, t * c1, t * c2) == (t * (abs(c1) + abs(c2) + abs(c3)) <= 1.0),
                "CHK Case 1 disagreement",
            )

        a, u, v = rng.gauss(0, 1), rng.gauss(0, 1), rng.gauss(0, 1)
        nrm = math.sqrt(a * a + u * u + v * v)
        a, u, v = a / nrm, u / nrm, v / nrm
        if abs(t * t * (a * a + (abs(u) + abs(v)) ** 2) - 1.0) >= 1e-8:
            a_d = [1 + t * a, 1 + t * a, 1 + t * a, 1 + t * a]
            b_d = [1 - t * a, 1 - t * a, 1 - t * a, 1 - t * a]
            require(
                chk_eq21_separable(a_d, b_d, t * u, t * v)
                == (t * t * (a * a + (abs(u) + abs(v)) ** 2) <= 1.0),
                "CHK Case 2 disagreement",
            )

        a = rng.uniform(0.0, 0.499)
        rem = math.sqrt(max(0.0, 1.0 - 4 * a * a))
        ang = rng.uniform(0, 2 * math.pi)
        u, v = rem * math.cos(ang), rem * math.sin(ang)
        y = 2 * t * a
        H = t * (abs(u) + abs(v))
        if abs(H**4 - (1 + y) * (1 - y) ** 3) >= 1e-8:
            a_d = [1 + y, 1 + y, 1 + y, 1 - y]
            b_d = [1 - y, 1 - y, 1 - y, 1 + y]
            require(
                chk_eq21_separable(a_d, b_d, t * u, t * v) == (H**4 <= (1 + y) * (1 - y) ** 3),
                "CHK Case 3 disagreement",
            )

    print("  PASS 3,000 randomized Cases 1-3 checks match Chen-Han-Kye eq. (21) with 0 disagreements")


# ---------------------------------------------------------------------------
# 6. Exact 16 x 16 white-noise ray symmetric extension (k = 7/6)
# ---------------------------------------------------------------------------

def build_extension_from_blocks(
    T: list[list[QuadC]],
    D0: list[list[QuadC]],
    U: list[list[QuadC]],
    V: list[list[QuadC]],
) -> list[list[QuadC]]:
    d = 1
    T00 = [[T[r][c] for c in range(4)] for r in range(4)]
    T01 = [[T[r][c] for c in range(4, 8)] for r in range(4)]
    T11 = [[T[r][c] for c in range(4, 8)] for r in range(4, 8)]
    L = mat_add(T01, mat_scale(-QuadC.one(d), U))
    B = [
        [mat_add(T00, mat_scale(-QuadC.one(d), D0)), U, V],
        [mat_dagger(U), D0, L],
        [mat_dagger(V), mat_dagger(L), mat_add(T11, mat_scale(-QuadC.one(d), D0))],
    ]
    M = mat_zero(16, 16, d)
    for a1 in range(2):
        for a2 in range(2):
            r_blk = a1 + a2
            for bc in range(4):
                r16 = 8 * a1 + 4 * a2 + bc
                for a1p in range(2):
                    for a2p in range(2):
                        c_blk = a1p + a2p
                        for bcp in range(4):
                            c16 = 8 * a1p + 4 * a2p + bcp
                            M[r16][c16] = B[r_blk][c_blk][bc][bcp]
    return M


def check_bose_and_marginal(M: list[list[QuadC]], T: list[list[QuadC]]) -> None:
    if mat_trace(M) != QuadC.one(1):
        raise ValueError("Tr(M) != 1")
    SWAP = mat_zero(16, 16, 1)
    for a1 in range(2):
        for a2 in range(2):
            for bc in range(4):
                SWAP[8 * a2 + 4 * a1 + bc][8 * a1 + 4 * a2 + bc] = QuadC.one(1)
    if not (mat_eq(mat_mul(SWAP, M), M) and mat_eq(mat_mul(M, SWAP), M)):
        raise ValueError("M fails Bose symmetry SWAP_{A1,A2} M = M")
    trA2 = mat_zero(8, 8, 1)
    for a in range(2):
        for bc in range(4):
            for ap in range(2):
                for bcp in range(4):
                    acc = QuadC.zero(1)
                    for k in range(2):
                        acc = acc + M[8 * a + 4 * k + bc][8 * ap + 4 * k + bcp]
                    trA2[4 * a + bc][4 * ap + bcp] = acc
    if not mat_eq(trA2, T):
        raise ValueError("Tr_{A2}(M) != target state T")


def get_k76_extension_objects(
    repo_root: Path = ROOT,
    *,
    bytes_cache: dict[Path, bytes] | None = None,
) -> tuple[
    list[list[QuadC]],
    list[list[QuadC]],
    list[list[QuadC]],
    list[list[QuadC]],
    list[list[QuadC]],
    list[list[QuadC]],
    list[list[QuadC]],
]:
    data_dir = repo_root / "data"
    biased = parse_strict_json_bytes(
        read_regular_file_bytes(data_dir / "biased.json", bytes_cache=bytes_cache),
        label="data/biased.json",
        allow_floats=False,
    )
    ext_blocks = parse_strict_json_bytes(
        read_regular_file_bytes(data_dir / "extension.json", bytes_cache=bytes_cache),
        label="data/extension.json",
        allow_floats=False,
    )
    if type(biased) is not dict:
        raise ValueError("data/biased.json root must be object")
    if type(ext_blocks) is not list or len(ext_blocks) != 3:
        raise ValueError("data/extension.json must be a 3-block list")

    d = require_int(biased.get("field_d"), "biased.field_d", lo=1)
    require(d == 5793313 and 1105**2 + (3024**2) // 2 == d, "Unexpected field_d in biased.json")
    rho = parse_matrix(biased["rho"], d, expected_rows=8, expected_cols=8)
    t0 = parse_scalar(biased["visibility"], d)
    require(t0 == QuadC(0, Fraction(1, 3697), 0, 0, d), "Unexpected visibility t0 in biased.json")
    t1 = t0 * QuadC(Fraction(1001, 1000), 0, 0, 0, d)
    target_qd = mat_add(
        mat_scale(t1, rho),
        mat_scale((QuadC.one(d) - t1) * QuadC(Fraction(1, 8), 0, 0, 0, d), mat_eye(8, d)),
    )
    T = mat_zero(8, 8, 1)
    for r in range(8):
        for c in range(8):
            v = target_qd[r][c]
            if v.b != 0 or v.e != 0:
                raise ValueError(f"sqrt(d) did not cancel at ({r},{c})")
            T[r][c] = QuadC(v.a, 0, v.c, 0, 1)

    scale = Fraction(1, 10**9)

    def parse_blk(raw: object, blk_name: str) -> list[list[QuadC]]:
        if type(raw) is not list or len(raw) != 4:
            raise ValueError(f"extension.json {blk_name}: expected 4 rows")
        out: list[list[QuadC]] = []
        for r_idx, row in enumerate(raw):
            if type(row) is not list or len(row) != 4:
                raise ValueError(f"extension.json {blk_name}[{r_idx}]: expected 4 cols")
            parsed_row: list[QuadC] = []
            for c_idx, cell in enumerate(row):
                if type(cell) is not list or len(cell) != 2:
                    raise ValueError(f"extension.json {blk_name}[{r_idx},{c_idx}]: expected [re, im]")
                re_int = require_int(cell[0], f"{blk_name}[{r_idx},{c_idx}].re")
                im_int = require_int(cell[1], f"{blk_name}[{r_idx},{c_idx}].im")
                parsed_row.append(QuadC(Fraction(re_int) * scale, 0, Fraction(im_int) * scale, 0, 1))
            out.append(parsed_row)
        return out

    D0_json = parse_blk(ext_blocks[0], "D0")
    U_json = parse_blk(ext_blocks[1], "U")
    V_json = parse_blk(ext_blocks[2], "V")

    D0_formula = mat_zero(4, 4, 1)
    for idx, val in enumerate([70510699, 49413276, 49413276, 38035757]):
        D0_formula[idx][idx] = QuadC(Fraction(val, 10**9), 0, 0, 0, 1)
    X2 = [[QuadC.zero(1), QuadC.one(1)], [QuadC.one(1), QuadC.zero(1)]]
    Y2 = [[QuadC.zero(1), -QuadC.imag_unit(1)], [QuadC.imag_unit(1), QuadC.zero(1)]]
    XX = mat_kron(X2, X2)
    YY = mat_kron(Y2, Y2)
    c_u = QuadC(Fraction(29505092, 10**9), 0, 0, 0, 1)
    U_formula = mat_scale(c_u, mat_add(XX, mat_scale(-QuadC.imag_unit(1), YY)))
    V_formula = mat_zero(4, 4, 1)

    return T, D0_json, U_json, V_json, D0_formula, U_formula, V_formula


def run_k76_extension_verification(
    repo_root: Path = ROOT,
    *,
    bytes_cache: dict[Path, bytes] | None = None,
) -> None:
    print("\n=== 3. EXACT 16x16 WHITE-NOISE RAY SYMMETRIC EXTENSION (k = 7/6) ===")
    T, D0_j, U_j, V_j, D0_f, U_f, V_f = get_k76_extension_objects(repo_root, bytes_cache=bytes_cache)
    require(mat_eq(D0_j, D0_f), "D0 mismatch between JSON and THEOREM_COMPENDIUM.md formula")
    require(mat_eq(U_j, U_f), "U mismatch between JSON and THEOREM_COMPENDIUM.md formula")
    require(mat_eq(V_j, V_f), "V mismatch between JSON and THEOREM_COMPENDIUM.md formula")
    print("  PASS fixed THEOREM_COMPENDIUM.md formula matches data/extension.json entrywise")

    M = build_extension_from_blocks(T, D0_f, U_f, V_f)
    check_bose_and_marginal(M, T)

    expected_ranks = {
        (): 12,
        (0,): 16,
        (1,): 16,
        (2,): 12,
        (3,): 12,
        (0, 1): 12,
        (0, 2): 16,
        (0, 3): 16,
    }
    for mask in range(16):
        cuts = tuple(q for q in range(4) if (mask >> q) & 1)
        ok, rk, msg = exact_psd_rank(partial_transpose(M, 4, cuts))
        if not ok:
            raise ValueError(f"PT cut {cuts} not PSD: {msg}")
        if cuts in expected_ranks and rk != expected_ranks[cuts]:
            raise ValueError(f"Rank mismatch on {cuts}: {rk} != {expected_ranks[cuts]}")
    print("  PASS all 16/16 partial transposes exact PSD (ranks 12,16,16,12,12,12,16,16)")

    y0, H0 = Fraction(1105, 3697), Fraction(3024, 3697)
    require(H0**4 == (1 + y0) * (1 - y0) ** 3, "Contact point quartic identity failed")
    y1, H1 = Fraction(1001, 1000) * y0, Fraction(1001, 1000) * H0
    res = H1**4 - (1 + y1) * (1 - y1) ** 3
    require(
        res == Fraction(114330580074194179233, 50529889873000000000000) and res > 0,
        "Exact quartic residual mismatch at t_1",
    )
    print(f"  PASS strict entanglement of noisy rho(t_1): quartic residual = {res} > 0")


# ---------------------------------------------------------------------------
# 7. High-precision verification of 50-decimal-place constants
# ---------------------------------------------------------------------------

def run_50digit_constants_check(
    repo_root: Path = ROOT,
    *,
    bytes_cache: dict[Path, bytes] | None = None,
) -> None:
    print("\n=== 4. HIGH-PRECISION VERIFICATION OF NON-LMM TYPE II MAXIMUM ===")
    raw = read_regular_file_bytes(repo_root / "data" / "exact_constants.json", bytes_cache=bytes_cache)
    doc = parse_strict_json_bytes(raw, label="data/exact_constants.json", allow_floats=False)
    if type(doc) is not dict or "constants_50dp" not in doc or type(doc["constants_50dp"]) is not dict:
        raise ValueError("data/exact_constants.json missing constants_50dp object")
    consts = doc["constants_50dp"]
    expected_keys = {
        "y_star",
        "lambda_max_nonlmm_typeII",
        "a_star",
        "u_star_eq_v_star",
        "lambda_k_7_6",
    }
    require(set(consts.keys()) == expected_keys, "constants_50dp key mismatch")

    def p(y: Fraction) -> Fraction:
        return ((20 * y + 16) * y - 3) * y - 1

    lo, hi = Fraction(29, 100), Fraction(3, 10)
    require(p(lo) < 0 < p(hi), "Initial bracket for defining cubic invalid")
    for _ in range(300):
        mid = (lo + hi) / 2
        if p(mid) < 0:
            lo = mid
        else:
            hi = mid
    require(p(lo) < 0 < p(hi), "Refined bracket for defining cubic invalid")

    def eval_at_decimal(y_frac: Fraction, prec: int = 120) -> dict[str, decimal.Decimal]:
        require_int(prec, "prec", lo=60, hi=10000)
        with decimal.localcontext() as ctx:
            ctx.prec = prec
            y = decimal.Decimal(y_frac.numerator) / decimal.Decimal(y_frac.denominator)
            R = (1 + y) * (1 - y) ** 3
            t = (y * y + R.sqrt() / 2).sqrt()
            a = y / (2 * t)
            u = ((1 - 4 * a * a) / 2).sqrt()
            k76 = 1 - decimal.Decimal(5793313).sqrt() / decimal.Decimal(3697)
            return {
                "y_star": y,
                "lambda_max_nonlmm_typeII": 1 - t,
                "a_star": a,
                "u_star_eq_v_star": u,
                "lambda_k_7_6": k76,
            }

    v_lo = eval_at_decimal(lo)
    v_hi = eval_at_decimal(hi)
    tol = decimal.Decimal("5e-51")
    for key, expected_str in consts.items():
        require_str(expected_str, f"constants_50dp.{key}", non_empty=True)
        require(
            _FIFTY_DP_RE.fullmatch(expected_str) is not None,
            f"constants_50dp.{key} is not a 50-decimal-place string",
        )
        target = decimal.Decimal(expected_str)
        err_lo = abs(v_lo[key] - target)
        err_hi = abs(v_hi[key] - target)
        if not (err_lo < tol and err_hi < tol):
            raise ValueError(f"50-dp mismatch for {key}")
        print(f"  PASS 50-dp {key:25s} = {expected_str}")

    try:
        import flint

        flint.ctx.dps = 110
        a_lo = flint.arb(lo.numerator) / flint.arb(lo.denominator)
        a_hi = flint.arb(hi.numerator) / flint.arb(hi.denominator)
        y_ball = a_lo.union(a_hi)
        require(
            bool((flint.arb(60) * y_ball**2 + flint.arb(32) * y_ball - flint.arb(3)) > 0),
            "Arb monotonicity derivative check failed",
        )
        R = (flint.arb(1) + y_ball) * (flint.arb(1) - y_ball) ** 3
        t = (y_ball**2 + R.sqrt() / 2).sqrt()
        lam = flint.arb(1) - t
        a = y_ball / (2 * t)
        u = ((flint.arb(1) - 4 * a**2) / 2).sqrt()
        k76 = flint.arb(1) - flint.arb(5793313).sqrt() / 3697
        arb_map = {
            "y_star": y_ball,
            "lambda_max_nonlmm_typeII": lam,
            "a_star": a,
            "u_star_eq_v_star": u,
            "lambda_k_7_6": k76,
        }
        half_ulp = flint.arb(5) / flint.arb(10**51)
        for key, expected_str in consts.items():
            f_exp = Fraction(expected_str)
            b_exp = flint.arb(f_exp.numerator) / flint.arb(f_exp.denominator)
            require(bool(abs(arb_map[key] - b_exp) < half_ulp), f"Arb check failed for {key}")
        print("  PASS optional python-flint Arb 110-digit rigorous interval verification")
    except ImportError:
        print("  NOTE python-flint not installed; exact 300-bisection + 120-digit Decimal check passed")


# ---------------------------------------------------------------------------
# 8. Strict CSV & mathematical check of data/extension_curve.csv
# ---------------------------------------------------------------------------

def exact_case3_noise_scalar(a: float) -> float:
    af = require_finite_number(a, "a", lo=0.0, hi=0.5)
    lo = 0.0
    hi = 1.0
    c_sq = (1.0 - 4.0 * af * af) ** 2
    for _ in range(64):
        t = 0.5 * (lo + hi)
        y = 2.0 * t * af
        if 4.0 * (t**4) * c_sq <= (1.0 + y) * ((1.0 - y) ** 3):
            lo = t
        else:
            hi = t
    return 1.0 - lo


def run_extension_curve_csv_check(
    repo_root: Path = ROOT,
    *,
    bytes_cache: dict[Path, bytes] | None = None,
) -> int:
    print("\n=== 5. STRICT CSV & SEMANTIC CHECK OF data/extension_curve.csv ===")
    raw = read_regular_file_bytes(repo_root / "data" / "extension_curve.csv", bytes_cache=bytes_cache)
    rows = parse_strict_csv_bytes(raw, EXTENSION_CURVE_HEADERS, label="data/extension_curve.csv")
    require(len(rows) >= 2, "extension_curve.csv must have at least 2 data rows")

    prev_a: float | None = None
    max_excess = -1.0
    for idx, row in enumerate(rows, start=1):
        a_val = parse_strict_float_token(row[0], label=f"extension_curve.csv[{idx}].a")
        noise_val = parse_strict_float_token(row[1], label=f"extension_curve.csv[{idx}].noise_sdp")
        status_val = row[2]
        viol_val = parse_strict_float_token(row[3], label=f"extension_curve.csv[{idx}].max_constraint_violation")

        require(0.0 <= a_val <= 0.5, f"Row {idx}: a out of [0, 0.5]")
        require(0.0 <= noise_val <= 1.0, f"Row {idx}: noise_sdp out of [0, 1]")
        require(status_val in VALID_SDP_STATUSES, f"Row {idx}: unexpected status {status_val!r}")
        require(0.0 <= viol_val <= 1e-6, f"Row {idx}: constraint violation exceeds 1e-6")
        if prev_a is not None:
            require(a_val > prev_a, f"Row {idx}: a grid not strictly increasing")
        else:
            require(a_val == 0.0, "extension_curve.csv must start at a == 0.0")
        prev_a = a_val

        exact_val = exact_case3_noise_scalar(a_val)
        excess = noise_val - exact_val
        if excess > max_excess:
            max_excess = excess
        require(excess < 1e-6, f"Row {idx}: SDP estimate exceeds exact threshold by {excess}")
        require(abs(excess) < 0.05, f"Row {idx}: SDP estimate deviates excessively from exact curve")

    require(prev_a == 0.5, "extension_curve.csv must end at a == 0.5")
    print(f"  PASS data/extension_curve.csv ({len(rows)} rows, max(sdp - exact) = {max_excess:.3e})")
    return len(rows)


# ---------------------------------------------------------------------------
# 9. Hostile negative controls (12 controls)
# ---------------------------------------------------------------------------

def expect_fail(label: str, fn: Any) -> None:
    try:
        fn()
    except ValueError as exc:
        print(f"  REJECT (expected) [{label}]: {exc}")
        return
    raise ValueError(f"HOSTILE NEGATIVE CONTROL FAILED TO REJECT: {label}")


def run_hostile_negative_controls(
    repo_root: Path = ROOT,
    *,
    bytes_cache: dict[Path, bytes] | None = None,
) -> None:
    print("\n=== 6. HOSTILE NEGATIVE CONTROLS (12/12 MUST REJECT) ===")
    data_dir = repo_root / "data"
    T, D0, U, V, _, _, _ = get_k76_extension_objects(repo_root, bytes_cache=bytes_cache)
    M_good = build_extension_from_blocks(T, D0, U, V)

    def ctrl_old_defective_U() -> None:
        c_u = Fraction(29505092, 10**9)
        U_bad = mat_zero(4, 4, 1)
        for r in range(4):
            U_bad[r][3 - r] = QuadC(c_u, 0, c_u, 0, 1)
        M_bad = build_extension_from_blocks(T, D0, U_bad, V)
        det5_14 = M_bad[5][5] * M_bad[14][14] - M_bad[5][14] * M_bad[14][5]
        expected_minor = QuadC(Fraction(-4349432609461083458321, 854238062500000000000000), 0, 0, 0, 1)
        require(det5_14 == expected_minor and det5_14.real_sign() < 0, "Unexpected minor(5,14)")
        ok, _, msg = exact_psd_rank(M_bad)
        require(ok, f"defective (1+i)J_4 rejected as indefinite ({msg}); minor(5,14)<0 confirmed")

    expect_fail("01_old_defective_U_block", ctrl_old_defective_U)

    def ctrl_singlet_neg_eig() -> None:
        M2 = copy.deepcopy(M_good)
        eps = QuadC(Fraction(1, 2 * 10**12), 0, 0, 0, 1)
        M2[4][4] = M2[4][4] - eps
        M2[8][8] = M2[8][8] - eps
        M2[4][8] = M2[4][8] + eps
        M2[8][4] = M2[8][4] + eps
        ok, _, msg = exact_psd_rank(M2)
        require(ok, f"negative singlet perturbation rejected ({msg})")

    expect_fail("02_negative_singlet_perturbation", ctrl_singlet_neg_eig)

    def ctrl_singlet_pos_mass() -> None:
        M3 = copy.deepcopy(M_good)
        eps = QuadC(Fraction(1, 200), 0, 0, 0, 1)
        M3 = mat_scale(QuadC(Fraction(99, 100), 0, 0, 0, 1), M3)
        M3[4][4] = M3[4][4] + eps
        M3[8][8] = M3[8][8] + eps
        M3[4][8] = M3[4][8] - eps
        M3[8][4] = M3[8][4] - eps
        check_bose_and_marginal(M3, T)

    expect_fail("03_positive_singlet_breaks_bose", ctrl_singlet_pos_mass)

    biased_doc = parse_strict_json_bytes(
        read_regular_file_bytes(data_dir / "biased.json", bytes_cache=bytes_cache),
        label="data/biased.json",
        allow_floats=False,
    )

    def ctrl_wrong_marginal() -> None:
        d = require_int(biased_doc["field_d"], "biased.field_d", lo=1)
        rho = parse_matrix(biased_doc["rho"], d, expected_rows=8, expected_cols=8)
        t2 = parse_scalar(biased_doc["visibility"], d) * QuadC(Fraction(1002, 1000), 0, 0, 0, d)
        tgt = mat_add(
            mat_scale(t2, rho),
            mat_scale((QuadC.one(d) - t2) * QuadC(Fraction(1, 8), 0, 0, 0, d), mat_eye(8, d)),
        )
        T_wrong = [[QuadC(tgt[r][c].a, 0, tgt[r][c].c, 0, 1) for c in range(8)] for r in range(8)]
        check_bose_and_marginal(M_good, T_wrong)

    expect_fail("04_wrong_marginal_1002", ctrl_wrong_marginal)

    def ctrl_lower_visibility_separable() -> None:
        y = Fraction(999, 1000) * Fraction(1105, 3697)
        H = Fraction(999, 1000) * Fraction(3024, 3697)
        require(H**4 - (1 + y) * (1 - y) ** 3 > 0, "quartic violation fails at 999/1000 (state is separable)")

    expect_fail("05_separable_visibility_999", ctrl_lower_visibility_separable)

    def ctrl_break_pt_A1() -> None:
        M6 = copy.deepcopy(M_good)
        big = QuadC(Fraction(1, 2), 0, 0, 0, 1)
        M6[0][15] = M6[0][15] + big
        M6[15][0] = M6[15][0] + big
        ok, _, msg = exact_psd_rank(partial_transpose(M6, 4, (0,)))
        require(ok, f"PT(A1) broken ({msg})")

    expect_fail("06_break_extension_PT_A1", ctrl_break_pt_A1)

    def ctrl_npt_rank4_projector() -> None:
        rho_npt = mat_zero(8, 8, 1)
        q18 = QuadC(Fraction(1, 8), 0, 0, 0, 1)
        q14 = QuadC(Fraction(1, 4), 0, 0, 0, 1)
        rho_npt[0][0] = q18
        rho_npt[0][7] = q18
        rho_npt[7][0] = q18
        rho_npt[7][7] = q18
        rho_npt[1][1] = q14
        rho_npt[2][2] = q14
        rho_npt[4][4] = q14
        ok, _, msg = exact_psd_rank(partial_transpose(rho_npt, 3, (0,)))
        require(ok, f"NPT rank-4 projector rejected by PT(A) ({msg})")

    expect_fail("07_npt_rank4_projector", ctrl_npt_rank4_projector)

    ep = parse_strict_json_bytes(
        read_regular_file_bytes(data_dir / "endpoint.json", bytes_cache=bytes_cache),
        label="data/endpoint.json",
        allow_floats=False,
    )

    def ctrl_bloch_outside_ball() -> None:
        ep_bad = copy.deepcopy(ep)
        ep_bad["primal"][0]["bloch"][0] = ["2", "0", "0"]
        verify_one_certificate(ep_bad, "endpoint.json")

    expect_fail("08_bloch_outside_unit_ball", ctrl_bloch_outside_ball)

    def ctrl_negative_primal_weight() -> None:
        ep_bad = copy.deepcopy(ep)
        ep_bad["primal"][0]["weight"] = "-1/12"
        verify_one_certificate(ep_bad, "endpoint.json")

    expect_fail("09_negative_primal_weight", ctrl_negative_primal_weight)

    def ctrl_dual_neg_diag() -> None:
        ep_bad = copy.deepcopy(ep)
        first_cut = next(iter(ep_bad["witness_cert"]["Q_cuts"]))
        ep_bad["witness_cert"]["Q_cuts"][first_cut][0][0] = [-1, 0, 0, 0]
        verify_one_certificate(ep_bad, "endpoint.json")

    expect_fail("10_dual_negative_diagonal", ctrl_dual_neg_diag)

    def ctrl_dual_identity_mismatch() -> None:
        ep_bad = copy.deepcopy(ep)
        first_cut = next(iter(ep_bad["witness_cert"]["Q_cuts"]))
        cell = ep_bad["witness_cert"]["Q_cuts"][first_cut][0][0]
        if type(cell) is list:
            ep_bad["witness_cert"]["Q_cuts"][first_cut][0][0] = [
                str(Fraction(cell[0]) + 1),
                cell[1],
                cell[2],
                cell[3],
            ]
        else:
            ep_bad["witness_cert"]["Q_cuts"][first_cut][0][0] = str(Fraction(cell) + 1)
        verify_one_certificate(ep_bad, "endpoint.json")

    expect_fail("11_dual_compression_identity_mismatch", ctrl_dual_identity_mismatch)

    sng = parse_strict_json_bytes(
        read_regular_file_bytes(data_dir / "single.json", bytes_cache=bytes_cache),
        label="data/single.json",
        allow_floats=False,
    )

    def ctrl_wrong_single_visibility() -> None:
        sng_bad = copy.deepcopy(sng)
        sng_bad["visibility"] = "sqrt(17)/6"
        verify_one_certificate(sng_bad, "single.json")

    expect_fail("12_wrong_visibility_single", ctrl_wrong_single_visibility)
    print("  PASS all 12/12 hostile negative controls properly rejected")


# ---------------------------------------------------------------------------
# 10. Semantic-first full verification & --selftest
# ---------------------------------------------------------------------------

def run_all_verifications(repo_root: Path = ROOT) -> dict[str, Any]:
    resolved_root = resolve_safe_path(os.fspath(repo_root), must_exist=True, expect_dir=True)
    bytes_cache: dict[Path, bytes] = {}

    # SEMANTIC & LEAN AUDITS FIRST
    certs = run_all_9_certificates(resolved_root, bytes_cache=bytes_cache)
    run_chen_han_kye_checks()
    run_k76_extension_verification(resolved_root, bytes_cache=bytes_cache)
    run_50digit_constants_check(resolved_root, bytes_cache=bytes_cache)
    csv_rows = run_extension_curve_csv_check(resolved_root, bytes_cache=bytes_cache)
    run_hostile_negative_controls(resolved_root, bytes_cache=bytes_cache)

    print("\n=== 7. STATIC LEAN 4.36.0 AUDIT (ZERO-EXCLUSION INVENTORY + LEXER) ===")
    lean_res = audit_lean_axioms.run_static_lean_audit(resolved_root, bytes_cache=bytes_cache)
    print(
        f"  PASS {lean_res['lean_files']} .lean files, 0 forbidden hits, "
        f"{lean_res['total_theorems']} theorems ({lean_res['public_theorems']} pub + "
        f"{lean_res['private_theorems']} priv), {lean_res['total_explicit_decls']} decls, "
        f"{lean_res['axiom_audit_directives']} AxiomAudit directives"
    )

    # RELEASE INTEGRITY SECOND (reusing single-read bytes_cache)
    print("\n=== 8. RELEASE INTEGRITY (ZENODO + PNG + PINS + SHA256SUMS + INVENTORY + .GIT) ===")
    rel_res = run_release_integrity_checks(resolved_root, bytes_cache=bytes_cache)
    print(
        f"  PASS .zenodo.json version={rel_res['zenodo_version']}, "
        f"PNGs={len(rel_res['pngs'])} verified, "
        f"pinned={rel_res['pinned_count']}, "
        f"SHA256SUMS={rel_res['sha256sums_count']}, "
        f"inventory={rel_res['inventory']['files']} files / {rel_res['inventory']['dirs']} dirs, "
        f"git_checked={rel_res['inventory']['has_git']}"
    )
    print("\nALL VERIFICATION CHECKS PASSED 100%")
    return {
        "certs": len(certs),
        "csv_rows": csv_rows,
        "lean": lean_res,
        "release": rel_res,
    }


def _build_minimal_png(
    width: int,
    height: int,
    bit_depth: int,
    color_type: int,
    raw_scanlines: bytes,
    *,
    extra_chunks_before_idat: list[tuple[bytes, bytes]] | None = None,
) -> bytes:
    require_int(width, "width", lo=1, hi=65535)
    require_int(height, "height", lo=1, hi=65535)
    require_int(bit_depth, "bit_depth", lo=1, hi=16)
    require_int(color_type, "color_type", lo=0, hi=6)
    require_bytes(raw_scanlines, "raw_scanlines")
    def mk_chunk(ctype: bytes, payload: bytes) -> bytes:
        crc = zlib.crc32(payload, zlib.crc32(ctype)) & 0xFFFFFFFF
        return struct.pack(">I", len(payload)) + ctype + payload + struct.pack(">I", crc)

    parts = [b"\x89PNG\r\n\x1a\n"]
    ihdr = struct.pack(">IIBBBBB", width, height, bit_depth, color_type, 0, 0, 0)
    parts.append(mk_chunk(b"IHDR", ihdr))
    if extra_chunks_before_idat:
        for ct, pl in extra_chunks_before_idat:
            parts.append(mk_chunk(ct, pl))
    parts.append(mk_chunk(b"IDAT", zlib.compress(raw_scanlines)))
    parts.append(mk_chunk(b"IEND", b""))
    return b"".join(parts)


def run_selftest() -> None:
    print("=== VERIFY_ALL SELFTEST ===")

    def expect_err(label: str, fn: Any) -> None:
        try:
            fn()
        except ValueError:
            return
        raise ValueError(f"Selftest failed to reject: {label}")

    # Strict int checks across public and private helpers
    expect_err("require_int_bool", lambda: require_int(True, "x"))
    expect_err("require_int_float", lambda: require_int(1.0, "x"))
    expect_err("require_int_bool_lo", lambda: require_int(1, "x", lo=False))
    expect_err("require_int_float_hi", lambda: require_int(1, "x", hi=2.0))
    expect_err("quadc_bool_a", lambda: QuadC(True, 0, 0, 0, 1))
    expect_err("quadc_bool_d", lambda: QuadC(1, 0, 0, 0, True))
    expect_err("quadc_float_prec", lambda: QuadC(1, 0, 0, 0, 1).to_decimal(prec=80.0))
    expect_err("parse_scalar_bool", lambda: parse_scalar(True, 1))
    expect_err("parse_scalar_trailing_lf", lambda: parse_scalar("1/2\n", 1))
    expect_err("paeth_bool", lambda: _paeth_predictor(True, 0, 0))
    expect_err("unfilter_bool_w", lambda: _unfilter_scanlines(b"\x00\x00", True, 1, 8))
    expect_err("json_tree_bool_depth", lambda: _validate_json_tree({}, max_depth=True))
    expect_err("partial_transpose_bool_n", lambda: partial_transpose(mat_eye(2, 1), True, ()))

    # Strict JSON parser checks
    expect_err("json_nan", lambda: parse_strict_json_text("NaN", allow_floats=True))
    expect_err("json_inf", lambda: parse_strict_json_text("Infinity", allow_floats=True))
    expect_err("json_neg_zero_int", lambda: parse_strict_json_text("-0"))
    expect_err("json_neg_zero_float", lambda: parse_strict_json_text("-0.0", allow_floats=True))
    expect_err("json_float_overflow", lambda: parse_strict_json_text("1e999", allow_floats=True))
    expect_err("json_float_underflow", lambda: parse_strict_json_text("1e-999", allow_floats=True))
    expect_err("json_dup_key", lambda: parse_strict_json_text('{"a": 1, "a": 2}'))
    expect_err("json_ctrl_str", lambda: parse_strict_json_text('{"a": "\\u0001"}'))
    expect_err("json_surrogate", lambda: parse_strict_json_text('{"a": "\\ud800"}'))

    # ORCID checks
    require(validate_orcid("0009-0002-3379-4540") == "0009-0002-3379-4540", "Valid ORCID failed")
    expect_err("orcid_bad_check", lambda: validate_orcid("0009-0002-3379-4541"))
    expect_err("orcid_trailing_lf", lambda: validate_orcid("0009-0002-3379-4540\n"))

    # Strict CSV checks
    expect_err(
        "csv_multiline",
        lambda: parse_strict_csv_bytes(b'a,b\n"1\n2",3\n', ("a", "b")),
    )
    expect_err(
        "csv_wrong_header",
        lambda: parse_strict_csv_bytes(b"b,a\n1,2\n", ("a", "b")),
    )

    # PNG structural checks (unknown critical ABCD, tRNS ordering & bounds, expected_size bool)
    valid_gray = _build_minimal_png(1, 1, 8, 0, b"\x00\x00")
    validate_png_bytes(valid_gray, expected_size=(1, 1))
    expect_err("png_expected_size_bool", lambda: validate_png_bytes(valid_gray, expected_size=(True, 1)))
    bad_crit = _build_minimal_png(1, 1, 8, 0, b"\x00\x00", extra_chunks_before_idat=[(b"ABCD", b"")])
    expect_err("png_unknown_critical_ABCD", lambda: validate_png_bytes(bad_crit))
    bad_trns_gray_oob = _build_minimal_png(
        1, 1, 4, 0, b"\x00\x00", extra_chunks_before_idat=[(b"tRNS", struct.pack(">H", 16))]
    )
    expect_err("png_trns_gray_oob", lambda: validate_png_bytes(bad_trns_gray_oob))
    bad_trns_rgba = _build_minimal_png(
        1, 1, 8, 6, b"\x00\x00\x00\x00\x00", extra_chunks_before_idat=[(b"tRNS", b"\x00")]
    )
    expect_err("png_trns_rgba_forbidden", lambda: validate_png_bytes(bad_trns_rgba))
    bad_trns_before_plte = _build_minimal_png(
        1,
        1,
        8,
        2,
        b"\x00\x00\x00\x00",
        extra_chunks_before_idat=[
            (b"tRNS", struct.pack(">HHH", 0, 0, 0)),
            (b"PLTE", b"\x00\x00\x00"),
        ],
    )
    expect_err("png_trns_before_plte", lambda: validate_png_bytes(bad_trns_before_plte))

    # Non-blocking FIFO & raw trailing '/' and '/.' rejection
    with tempfile.TemporaryDirectory() as td:
        base = resolve_safe_path(td, must_exist=True, expect_dir=True)
        reg = base / "f.txt"
        reg.write_bytes(b"ok\n")
        fifo = base / "pipe.fifo"
        os.mkfifo(os.fspath(fifo))
        expect_err("fifo_nonblocking_reject", lambda: read_regular_file_bytes(fifo))
        expect_err("trailing_slash_file", lambda: resolve_safe_path(os.fspath(reg) + "/", expect_file=True))
        expect_err("trailing_dot_file", lambda: resolve_safe_path(os.fspath(reg) + "/.", expect_file=True))
        expect_err("file_dotdot", lambda: resolve_safe_path(os.fspath(reg) + "/../f.txt", expect_file=True))

    print("  PASS all unit selftests in verify_all.py")


def main(argv: list[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if args == ["--selftest"]:
        run_selftest()
        return 0
    if args:
        raise ValueError(f"Unsupported arguments: {args!r}. Supported: --selftest")
    run_all_verifications(ROOT)
    return 0


if __name__ == "__main__":
    sys.exit(main())
