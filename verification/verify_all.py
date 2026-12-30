#!/usr/bin/env python3
"""
Self-Contained Exact Algebraic & Numerical Verifier for Rank-4 Three-Qubit PPT States.

Requires ONLY the Python 3 standard library (fractions, decimal, json, math, pathlib, re).
If `python-flint` is installed, it also runs rigorous Arb interval arithmetic checks.

Verifies:
  1. All 9 exact algebraic state certificates in data/ over Q(sqrt(d))[i]:
     endpoint.json (Q(sqrt(3))[i] primal + Sym^2(A) dual), close.json, single.json,
     tilted.json, biased.json, and unequal.json (4 unequal-spectrum bracket cases).
  2. Chen-Han-Kye (2017, eq. 21) / Han-Kye (2016, Thm 4.1) three-qubit X-state
     specialization checks across Type II Cases 1, 2, 3 and common-axis boosts.
  3. Exact 16 x 16 rational Q[i] symmetric extension at k = 7/6 on the white-noise ray
     rho(t_1) of the rank-4 PPT projector, reconstructed BOTH from the printed formula
     U = 10^{-9}(29505092)(X otimes X - i Y otimes Y) AND from data/extension.json:
     entrywise equality, Hermiticity, unit trace, exact Bose symmetry, exact marginal,
     all 16/16 partial transposes PSD, and exact quartic entanglement residual > 0.
  4. High-precision verification of all 50-decimal-place constants in
     data/exact_constants.json, including the exact non-LMM Type II maximum
     0.34897411054013900669432628960942317744318487907599 (via 300 exact rational
     bisections + 120-digit Decimal enclosure, plus optional python-flint Arb).
  5. 12 hostile negative controls, including confirming that the defective uniform-phase
     block U_bad = 10^{-9}(29505092)(1 + i) J_4 yields an indefinite 16 x 16 matrix
     with negative 2 x 2 principal minor on indices (5, 14).
"""

from __future__ import annotations

import copy
import decimal
import json
import math
import random
import re
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data"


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
        if d <= 0:
            raise ValueError(f"field_d must be positive, got {d}")
        fa = a if isinstance(a, Fraction) else Fraction(a)
        fb = b if isinstance(b, Fraction) else Fraction(b)
        fc = c if isinstance(c, Fraction) else Fraction(c)
        fe = e if isinstance(e, Fraction) else Fraction(e)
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
        return QuadC(0, 0, 0, 0, d)

    @staticmethod
    def one(d: int) -> "QuadC":
        return QuadC(1, 0, 0, 0, d)

    @staticmethod
    def imag_unit(d: int) -> "QuadC":
        return QuadC(0, 0, 1, 0, d)

    def _check(self, other: "QuadC") -> int:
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
        assert prod.is_real()
        u, v = prod.a, prod.b
        denom = u * u - v * v * self.d
        if denom == 0:
            raise ZeroDivisionError("Zero norm in QuadC")
        return c * QuadC(u / denom, -v / denom, 0, 0, self.d)

    def __truediv__(self, other: "QuadC") -> "QuadC":
        return self * other.inv()

    def real_sign(self) -> int:
        if not self.is_real():
            raise ValueError(f"Non-real QuadC in real_sign: {self}")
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
            raise AssertionError(f"Unexpected square relation for d={d}")
        if a > 0:
            return 1 if lhs > rhs else -1
        return 1 if rhs > lhs else -1

    def to_decimal(self, prec: int = 80) -> decimal.Decimal:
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


def parse_scalar(obj, d: int) -> QuadC:
    if isinstance(obj, int):
        return QuadC(obj, 0, 0, 0, d)
    if isinstance(obj, str):
        s = obj.strip()
        m = re.fullmatch(r"([+-]?\d+)?\*?sqrt\((\d+)\)(?:/(\d+))?", s)
        if m:
            num = int(m.group(1)) if m.group(1) not in (None, "", "+") else 1
            if m.group(1) == "-":
                num = -1
            rad = int(m.group(2))
            den = int(m.group(3)) if m.group(3) else 1
            if rad != d:
                raise ValueError(f"Radical {rad} != field_d {d} in {s}")
            return QuadC(0, Fraction(num, den), 0, 0, d)
        return QuadC(Fraction(s), 0, 0, 0, d)
    if isinstance(obj, list) and len(obj) == 4:
        return QuadC(
            Fraction(obj[0]),
            Fraction(obj[1]),
            Fraction(obj[2]),
            Fraction(obj[3]),
            d,
        )
    raise ValueError(f"Unsupported scalar format: {obj!r}")


def parse_matrix(mat_json, d: int) -> list[list[QuadC]]:
    return [[parse_scalar(x, d) for x in row] for row in mat_json]


# ---------------------------------------------------------------------------
# 2. Exact matrix algebra & pivoted Sylvester congruence PSD + rank test
# ---------------------------------------------------------------------------

def mat_zero(n: int, m: int, d: int) -> list[list[QuadC]]:
    z = QuadC.zero(d)
    return [[z for _ in range(m)] for _ in range(n)]


def mat_eye(n: int, d: int) -> list[list[QuadC]]:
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
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_scale(s: QuadC, A: list[list[QuadC]]) -> list[list[QuadC]]:
    return [[s * A[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_mul(A: list[list[QuadC]], B: list[list[QuadC]]) -> list[list[QuadC]]:
    n, k_dim, m = len(A), len(A[0]), len(B[0])
    assert k_dim == len(B)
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
                return False, -1, f"negative pivot at index {idx}: {A[idx][idx]}"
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


def partial_transpose(M: list[list[QuadC]], n_qubits: int, cuts: tuple[int, ...]) -> list[list[QuadC]]:
    dim = 1 << n_qubits
    d = M[0][0].d
    out = mat_zero(dim, dim, d)
    mask = 0
    for q in cuts:
        mask |= 1 << (n_qubits - 1 - q)
    for r in range(dim):
        for c in range(dim):
            diff = (r ^ c) & mask
            out[r ^ diff][c ^ diff] = M[r][c]
    return out


def single_qubit_marginals(rho: list[list[QuadC]]) -> list[list[list[QuadC]]]:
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
    d = rho[0][0].d
    iY = [[QuadC.zero(d), QuadC.one(d)], [-QuadC.one(d), QuadC.zero(d)]]
    E = mat_kron(mat_kron(iY, iY), iY)
    return -mat_trace(mat_mul(mat_mul(mat_trans(rho), E), mat_mul(rho, E)))


# ---------------------------------------------------------------------------
# 3. Primal and Sym^2(A) dual verifiers
# ---------------------------------------------------------------------------

def qubit_from_bloch(bx: QuadC, by: QuadC, bz: QuadC) -> list[list[QuadC]]:
    d = bx.d
    half = QuadC(Fraction(1, 2), 0, 0, 0, d)
    one = QuadC.one(d)
    iu = QuadC.imag_unit(d)
    return [
        [half * (one + bz), half * (bx - iu * by)],
        [half * (bx + iu * by), half * (one - bz)],
    ]


def verify_primal(target: list[list[QuadC]], primal_terms: list[dict], d: int) -> None:
    total_w = QuadC.zero(d)
    accum = mat_zero(8, 8, d)
    one = QuadC.one(d)
    for idx, term in enumerate(primal_terms):
        w = parse_scalar(term["weight"], d)
        if not w.is_real() or w.real_sign() < 0:
            raise AssertionError(f"Primal term {idx} invalid weight {w}")
        total_w = total_w + w
        bloch_list = term["bloch"]
        if len(bloch_list) != 3:
            raise AssertionError(f"Primal term {idx} expects 3 Bloch vectors")
        q_mats = []
        for q_idx, bv in enumerate(bloch_list):
            bx, by, bz = [parse_scalar(x, d) for x in bv]
            if not (bx.is_real() and by.is_real() and bz.is_real()):
                raise AssertionError(f"Primal term {idx} site {q_idx} non-real Bloch")
            norm_sq = bx * bx + by * by + bz * bz
            if (one - norm_sq).real_sign() < 0:
                raise AssertionError(f"Primal term {idx} site {q_idx} Bloch norm > 1")
            q_mats.append(qubit_from_bloch(bx, by, bz))
        prod = mat_kron(mat_kron(q_mats[0], q_mats[1]), q_mats[2])
        accum = mat_add(accum, mat_scale(w, prod))
    if total_w != one:
        raise AssertionError(f"Primal weights sum to {total_w} != 1")
    if not mat_eq(accum, target):
        raise AssertionError("Primal mixture does not equal target state")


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
    cert: dict,
    strict_target: bool,
    d: int,
) -> tuple[QuadC, QuadC, QuadC]:
    if not is_hermitian(W):
        raise AssertionError("Witness W is not Hermitian")
    Q0 = parse_matrix(cert["Q0"], d)
    ok0, _, msg0 = exact_psd_rank(Q0)
    if not ok0:
        raise AssertionError(f"Q0 not PSD: {msg0}")

    W_ext = mat_zero(16, 16, d)
    for a1 in range(2):
        for a2 in range(2):
            for bc in range(4):
                r16 = 8 * a1 + 4 * a2 + bc
                for a1p in range(2):
                    for bcp in range(4):
                        c16 = 8 * a1p + 4 * a2 + bcp
                        W_ext[r16][c16] = W[4 * a1 + bc][4 * a1p + bcp]

    sum_pt = mat_zero(16, 16, d)
    for cut_name, q_json in cert["Q_cuts"].items():
        if cut_name not in CUT_NAME_MAP:
            raise AssertionError(f"Unknown cut name {cut_name}")
        Q_cut = parse_matrix(q_json, d)
        okc, _, msgc = exact_psd_rank(Q_cut)
        if not okc:
            raise AssertionError(f"Q_cut[{cut_name}] not PSD: {msgc}")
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
                    raise AssertionError(f"dps_sym2A mismatch at ({i},{j})")
            elif prod_s == 4:
                if LHS_int[i][j] != QuadC(2, 0, 0, 0, d) * Q0[i][j]:
                    raise AssertionError(f"dps_sym2A mismatch at ({i},{j})")
            else:
                if d == 2:
                    if LHS_int[i][j] != QuadC(0, 1, 0, 0, 2) * Q0[i][j]:
                        raise AssertionError(f"dps_sym2A mismatch at ({i},{j})")
                elif not (LHS_int[i][j].is_zero() and Q0[i][j].is_zero()):
                    raise AssertionError(f"dps_sym2A cross mismatch at ({i},{j})")

    tr_rho = mat_trace(mat_mul(W, rho))
    tr_tgt = mat_trace(mat_mul(W, target))
    tr_mm = mat_trace(W) * QuadC(Fraction(1, 8), 0, 0, 0, d)
    if not (tr_rho.is_real() and tr_tgt.is_real() and tr_mm.is_real()):
        raise AssertionError("Non-real witness trace")
    if tr_rho.real_sign() >= 0:
        raise AssertionError(f"Tr(W rho) not negative: {tr_rho}")
    if strict_target:
        if tr_tgt.real_sign() >= 0:
            raise AssertionError(f"Tr(W target) not strictly negative: {tr_tgt}")
    else:
        if tr_tgt.real_sign() > 0:
            raise AssertionError(f"Tr(W target) positive: {tr_tgt}")
    if tr_mm.real_sign() <= 0:
        raise AssertionError(f"Tr(W I/8) not positive: {tr_mm}")
    return tr_rho, tr_tgt, tr_mm


# ---------------------------------------------------------------------------
# 4. Verify all 9 algebraic state certificates
# ---------------------------------------------------------------------------

def verify_one_certificate(cert_data: dict, source_file: str) -> dict:
    name = cert_data["name"]
    d = int(cert_data["field_d"])
    rho = parse_matrix(cert_data["rho"], d)
    t = parse_scalar(cert_data["visibility"], d)
    if not t.is_real() or t.real_sign() <= 0 or (QuadC.one(d) - t).real_sign() < 0:
        raise AssertionError(f"{name}: invalid visibility {t}")

    if not is_hermitian(rho):
        raise AssertionError(f"{name}: rho not Hermitian")
    if mat_trace(rho) != QuadC.one(d):
        raise AssertionError(f"{name}: Tr(rho) != 1")

    ok, rank, msg = exact_psd_rank(rho)
    if not ok or rank != 4:
        raise AssertionError(f"{name}: PSD={ok} rank={rank} msg={msg}")

    is_proj = mat_eq(mat_scale(QuadC(4, 0, 0, 0, d), mat_mul(rho, rho)), rho)
    if cert_data.get("require_projector", False) and not is_proj:
        raise AssertionError(f"{name}: required projector but 4 rho^2 != rho")
    if source_file == "unequal.json" and is_proj:
        raise AssertionError(f"{name}: expected non-projector unequal spectrum")

    pt_ranks = {}
    for q_idx, label in [(0, "A"), (1, "B"), (2, "C")]:
        ok_pt, r_pt, msg_pt = exact_psd_rank(partial_transpose(rho, 3, (q_idx,)))
        if not ok_pt:
            raise AssertionError(f"{name}: PT({label}) not PSD: {msg_pt}")
        pt_ranks[label] = r_pt

    Q = lorentz_Q(rho)
    if not Q.is_real():
        raise AssertionError(f"{name}: Q not real")
    if cert_data.get("require_type_I") and Q.real_sign() <= 0:
        raise AssertionError(f"{name}: expected Type I (Q > 0)")
    if cert_data.get("require_type_II") and Q.real_sign() != 0:
        raise AssertionError(f"{name}: expected Type II (Q == 0)")

    lmm = is_lmm(rho)
    target = mat_add(
        mat_scale(t, rho),
        mat_scale((QuadC.one(d) - t) * QuadC(Fraction(1, 8), 0, 0, 0, d), mat_eye(8, d)),
    )

    dual_status = "none"
    if cert_data.get("witness") is not None:
        W = parse_matrix(cert_data["witness"], d)
        strict_w = bool(cert_data.get("strict_witness", False))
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


def run_all_9_certificates() -> list[dict]:
    print("=== 1. EXACT ALGEBRAIC CERTIFICATES (9/9 CASES) ===")
    files = ["endpoint.json", "close.json", "single.json", "tilted.json", "biased.json", "unequal.json"]
    results = []
    for fn in files:
        with open(DATA_DIR / fn, "r", encoding="utf-8") as f:
            data = json.load(f)
        cases = data["cases"] if "cases" in data else [data]
        for c in cases:
            res = verify_one_certificate(c, fn)
            results.append(res)
            print(
                f"  PASS {res['file']:13s} {res['name']:24s} "
                f"rank={res['rank']} proj={str(res['projector']):5s} lmm={str(res['lmm']):5s} "
                f"Q_sign={res['Q_sign']:+d} dual={res['dual']} primal={res['primal']}"
            )
    assert len(results) == 9

    by_name = {r["name"]: r for r in results}
    close_lo = decimal.Decimal(1) - by_name["unequal_close_lower"]["t"].to_decimal(60)
    close_hi = decimal.Decimal(1) - by_name["unequal_close_upper"]["t"].to_decimal(60)
    ep_lo = decimal.Decimal(1) - by_name["unequal_endpoint_lower"]["t"].to_decimal(60)
    ep_hi = decimal.Decimal(1) - by_name["unequal_endpoint_upper"]["t"].to_decimal(60)
    assert decimal.Decimal("0.29289290257") < close_lo < close_hi < decimal.Decimal("0.29289304401")
    assert decimal.Decimal("0.42264967307") < ep_lo < ep_hi < decimal.Decimal("0.42264978855")
    print("  PASS unequal-spectrum outward-rounded intervals verified")
    return results


# ---------------------------------------------------------------------------
# 5. Chen-Han-Kye (2017, eq. 21) / Han-Kye (2016, Thm 4.1) X-state checks
# ---------------------------------------------------------------------------

def chk_eq21_separable(a_diag: list[float], b_diag: list[float], u: float, v: float) -> bool:
    """
    Han-Kye (2016, Thm 4.1) / Chen-Han-Kye (2017, Thm 3.2, eq. 21) for
    three-qubit X-states with anti-diagonals (u+iv, u-iv, u-iv, u+iv).
    Note: r^2 = u^2 + v^2, phase difference phi satisfies r^2 |sin(phi/2)| = 2|uv|,
    so r * sqrt(1 + |sin(phi/2)|) = |u| + |v| identically.
    """
    delta = min(
        [math.sqrt(max(0.0, a_diag[i] * b_diag[i])) for i in range(4)]
        + [
            (max(0.0, a_diag[0] * b_diag[1] * b_diag[2] * a_diag[3])) ** 0.25,
            (max(0.0, b_diag[0] * a_diag[1] * a_diag[2] * b_diag[3])) ** 0.25,
        ]
    )
    rhs = abs(u) + abs(v)
    return delta >= rhs - 1e-12


def run_chen_han_kye_checks() -> None:
    print("\n=== 2. CHEN-HAN-KYE (2017, EQ. 21) X-STATE SPECIALIZATION CHECKS ===")
    rng = random.Random(20261230)
    # Verify algebraic identity r * sqrt(1 + |sin(phi/2)|) == |u| + |v|
    for _ in range(200):
        u = rng.uniform(-1.0, 1.0)
        v = rng.uniform(-1.0, 1.0)
        c1 = complex(u, v)
        c2 = complex(u, -v)
        r = abs(c1)
        assert abs(abs(c2) - r) < 1e-15
        if r > 0:
            # Phase difference of c1, c2, c3, c4 = (u+iv, u-iv, u-iv, u+iv):
            # phi = arg(c1) + arg(c4) - arg(c2) - arg(c3) = 4 * arg(u + i v)
            # |sin(phi/2)| = |sin(2 arg(u+iv))| = |2 u v| / (u^2 + v^2)
            sin_half_phi = abs(2 * u * v) / (u * u + v * v)
            lhs = r * math.sqrt(1.0 + sin_half_phi)
            assert abs(lhs - (abs(u) + abs(v))) < 1e-14

    # Case 1, Case 2, Case 3 agreement over 3000 randomized tests
    for _ in range(1000):
        # Case 1: 8 rho(t) = I + t(c1 XXX + c2 YYY + c3 ZZZ)
        c1, c2, c3 = rng.gauss(0, 1), rng.gauss(0, 1), rng.gauss(0, 1)
        nrm = math.sqrt(c1 * c1 + c2 * c2 + c3 * c3)
        c1, c2, c3 = c1 / nrm, c2 / nrm, c3 / nrm
        t = rng.uniform(0.01, 0.99)
        if abs(t * (abs(c1) + abs(c2) + abs(c3)) - 1.0) < 1e-8:
            continue
        # Diagonals in Z-basis: (000,111), (001,110), (010,101), (011,100)
        # ZZZ eigenvalues: +1,-1; -1,+1; -1,+1; +1,-1
        a_d = [1 + t * c3, 1 - t * c3, 1 - t * c3, 1 + t * c3]
        b_d = [1 - t * c3, 1 + t * c3, 1 + t * c3, 1 - t * c3]
        assert chk_eq21_separable(a_d, b_d, t * c1, t * c2) == (t * (abs(c1) + abs(c2) + abs(c3)) <= 1.0)

        # Case 2 (relabelled Z as boosted axis): 8 rho(t) = I + t(a ZII + u XXX + v YYY)
        a, u, v = rng.gauss(0, 1), rng.gauss(0, 1), rng.gauss(0, 1)
        nrm = math.sqrt(a * a + u * u + v * v)
        a, u, v = a / nrm, u / nrm, v / nrm
        if abs(t * t * (a * a + (abs(u) + abs(v)) ** 2) - 1.0) < 1e-8:
            continue
        a_d = [1 + t * a, 1 + t * a, 1 + t * a, 1 + t * a]
        b_d = [1 - t * a, 1 - t * a, 1 - t * a, 1 - t * a]
        assert chk_eq21_separable(a_d, b_d, t * u, t * v) == (t * t * (a * a + (abs(u) + abs(v)) ** 2) <= 1.0)

        # Case 3: 8 rho(t) = I + t(a D + u XXX + v YYY), a >= 0
        a = rng.uniform(0.0, 0.499)
        rem = math.sqrt(max(0.0, 1.0 - 4 * a * a))
        ang = rng.uniform(0, 2 * math.pi)
        u, v = rem * math.cos(ang), rem * math.sin(ang)
        y = 2 * t * a
        H = t * (abs(u) + abs(v))
        if abs(H ** 4 - (1 + y) * (1 - y) ** 3) < 1e-8:
            continue
        # D = ZII+IZI+IIZ-ZZZ: (000:+2, 111:-2), (001:+2, 110:-2)? Wait:
        # 000 (+,+,+): 1+1+1-1 = +2; 111 (-,-,-): -1-1-1-(-1) = -2
        # 001 (+,+,-): 1+1-1-(-1) = +2; 110 (-,-,+): -1-1+1-1 = -2
        # Wait: let's compute exact eigenvalues of ZII + IZI + IIZ - ZZZ on computational basis:
        # 000 (+++): 1+1+1-1 = +2; 111 (---): -1-1-1+1 = -2
        # 001 (++-): 1+1-1+1 = +2; 110 (--+): -1-1+1-1 = -2
        # 010 (+-+): 1-1+1+1 = +2; 101 (-+-): -1+1-1-1 = -2
        # 011 (+--): 1-1-1-1 = -2; 100 (-++): -1+1+1+1 = +2
        # Notice pair (011, 100) is (-2, +2), so a_d = (1+y, 1+y, 1+y, 1-y), b_d = (1-y, 1-y, 1-y, 1+y)!
        # Then (a1 b2 b3 a4)^(1/4) = ((1+y)(1-y)^3)^(1/4)!
        a_d = [1 + y, 1 + y, 1 + y, 1 - y]
        b_d = [1 - y, 1 - y, 1 - y, 1 + y]
        assert chk_eq21_separable(a_d, b_d, t * u, t * v) == (H ** 4 <= (1 + y) * (1 - y) ** 3)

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
        raise AssertionError(f"Tr(M) != 1: {mat_trace(M)}")
    SWAP = mat_zero(16, 16, 1)
    for a1 in range(2):
        for a2 in range(2):
            for bc in range(4):
                SWAP[8 * a2 + 4 * a1 + bc][8 * a1 + 4 * a2 + bc] = QuadC.one(1)
    if not (mat_eq(mat_mul(SWAP, M), M) and mat_eq(mat_mul(M, SWAP), M)):
        raise AssertionError("M fails Bose symmetry SWAP_{A1,A2} M = M")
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
        raise AssertionError("Tr_{A2}(M) != target state T")


def get_k76_extension_objects():
    with open(DATA_DIR / "biased.json", "r", encoding="utf-8") as f:
        biased = json.load(f)
    with open(DATA_DIR / "extension.json", "r", encoding="utf-8") as f:
        ext_blocks = json.load(f)

    d = int(biased["field_d"])
    assert d == 5793313 and 1105**2 + (3024**2) // 2 == d
    rho = parse_matrix(biased["rho"], d)
    t0 = parse_scalar(biased["visibility"], d)
    assert t0 == QuadC(0, Fraction(1, 3697), 0, 0, d)
    t1 = t0 * QuadC(Fraction(1001, 1000), 0, 0, 0, d)
    target_qd = mat_add(
        mat_scale(t1, rho),
        mat_scale((QuadC.one(d) - t1) * QuadC(Fraction(1, 8), 0, 0, 0, d), mat_eye(8, d)),
    )
    T = mat_zero(8, 8, 1)
    for r in range(8):
        for c in range(8):
            v = target_qd[r][c]
            assert v.b == 0 and v.e == 0, f"sqrt(d) did not cancel at ({r},{c})"
            T[r][c] = QuadC(v.a, 0, v.c, 0, 1)

    scale = Fraction(1, 10**9)

    def parse_blk(raw):
        return [[QuadC(Fraction(c[0]) * scale, 0, Fraction(c[1]) * scale, 0, 1) for c in row] for row in raw]

    D0_json = parse_blk(ext_blocks[0])
    U_json = parse_blk(ext_blocks[1])
    V_json = parse_blk(ext_blocks[2])

    # Reconstruct directly from THEOREM_COMPENDIUM.md Section 4 printed formulas:
    #   D0 = 10^-9 diag(70510699, 49413276, 49413276, 38035757)
    #   U  = 10^-9 (29505092) (X otimes X - i Y otimes Y)
    #   V  = 0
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


def run_k76_extension_verification() -> None:
    print("\n=== 3. EXACT 16x16 WHITE-NOISE RAY SYMMETRIC EXTENSION (k = 7/6) ===")
    T, D0_j, U_j, V_j, D0_f, U_f, V_f = get_k76_extension_objects()
    assert mat_eq(D0_j, D0_f), "D0 mismatch between JSON and THEOREM_COMPENDIUM.md formula"
    assert mat_eq(U_j, U_f), "U mismatch between JSON and THEOREM_COMPENDIUM.md formula"
    assert mat_eq(V_j, V_f), "V mismatch between JSON and THEOREM_COMPENDIUM.md formula"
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
            raise AssertionError(f"PT cut {cuts} not PSD: {msg}")
        if cuts in expected_ranks:
            assert rk == expected_ranks[cuts], f"Rank mismatch on {cuts}: {rk} != {expected_ranks[cuts]}"
    print("  PASS all 16/16 partial transposes exact PSD (ranks 12,16,16,12,12,12,16,16)")

    y0, H0 = Fraction(1105, 3697), Fraction(3024, 3697)
    assert H0**4 == (1 + y0) * (1 - y0) ** 3
    y1, H1 = Fraction(1001, 1000) * y0, Fraction(1001, 1000) * H0
    res = H1**4 - (1 + y1) * (1 - y1) ** 3
    assert res == Fraction(114330580074194179233, 50529889873000000000000) and res > 0
    print(f"  PASS strict entanglement of noisy rho(t_1): quartic residual = {res} > 0")


# ---------------------------------------------------------------------------
# 7. High-precision verification of 0.3489741105401390... (50 decimal places)
# ---------------------------------------------------------------------------

def run_50digit_constants_check() -> None:
    print("\n=== 4. HIGH-PRECISION VERIFICATION OF NON-LMM TYPE II MAXIMUM ===")
    with open(DATA_DIR / "exact_constants.json", "r", encoding="utf-8") as f:
        consts = json.load(f)["constants_50dp"]

    def p(y: Fraction) -> Fraction:
        return ((20 * y + 16) * y - 3) * y - 1

    lo, hi = Fraction(29, 100), Fraction(3, 10)
    assert p(lo) < 0 < p(hi)
    for _ in range(300):
        mid = (lo + hi) / 2
        if p(mid) < 0:
            lo = mid
        else:
            hi = mid
    assert p(lo) < 0 < p(hi)

    def eval_at_decimal(y_frac: Fraction, prec: int = 120) -> dict[str, decimal.Decimal]:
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
        target = decimal.Decimal(expected_str)
        err_lo = abs(v_lo[key] - target)
        err_hi = abs(v_hi[key] - target)
        assert err_lo < tol and err_hi < tol, f"50-dp mismatch for {key}: {v_lo[key]}"
        print(f"  PASS 50-dp {key:25s} = {expected_str}")

    # Optional rigorous python-flint Arb interval verification
    try:
        import flint

        flint.ctx.dps = 110
        a_lo = flint.arb(lo.numerator) / flint.arb(lo.denominator)
        a_hi = flint.arb(hi.numerator) / flint.arb(hi.denominator)
        y_ball = a_lo.union(a_hi)
        assert (flint.arb(60) * y_ball**2 + flint.arb(32) * y_ball - flint.arb(3)) > 0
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
            assert abs(arb_map[key] - b_exp) < half_ulp, f"Arb check failed for {key}"
        print("  PASS optional python-flint Arb 110-digit rigorous interval verification")
    except ImportError:
        print("  NOTE python-flint not installed; exact 300-bisection + 120-digit Decimal check passed")


# ---------------------------------------------------------------------------
# 8. Hostile negative controls (12 controls)
# ---------------------------------------------------------------------------

def expect_fail(label: str, fn) -> None:
    try:
        fn()
    except AssertionError as exc:
        print(f"  REJECT (expected) [{label}]: {exc}")
        return
    raise RuntimeError(f"HOSTILE NEGATIVE CONTROL FAILED TO REJECT: {label}")


def run_hostile_negative_controls() -> None:
    print("\n=== 5. HOSTILE NEGATIVE CONTROLS (12/12 MUST REJECT) ===")
    T, D0, U, V, _, _, _ = get_k76_extension_objects()
    M_good = build_extension_from_blocks(T, D0, U, V)

    # Control 1: OLD defective uniform-phase block U_bad = 10^-9 * 29505092 * (1+i) * J_4
    def ctrl_old_defective_U():
        c_u = Fraction(29505092, 10**9)
        U_bad = mat_zero(4, 4, 1)
        for r in range(4):
            U_bad[r][3 - r] = QuadC(c_u, 0, c_u, 0, 1)
        M_bad = build_extension_from_blocks(T, D0, U_bad, V)
        # Verify exact negative 2x2 principal minor on indices (5, 14)
        det5_14 = M_bad[5][5] * M_bad[14][14] - M_bad[5][14] * M_bad[14][5]
        expected_minor = QuadC(Fraction(-4349432609461083458321, 854238062500000000000000), 0, 0, 0, 1)
        assert det5_14 == expected_minor and det5_14.real_sign() < 0
        ok, _, msg = exact_psd_rank(M_bad)
        assert ok, f"defective (1+i)J_4 rejected as indefinite ({msg}); minor(5,14)<0 confirmed"

    expect_fail("01_old_defective_U_block", ctrl_old_defective_U)

    # Control 2: Shift null eigenvalue by -10^-12 along singlet |psi^-> otimes |00>
    def ctrl_singlet_neg_eig():
        M2 = copy.deepcopy(M_good)
        eps = QuadC(Fraction(1, 2 * 10**12), 0, 0, 0, 1)
        M2[4][4] = M2[4][4] - eps
        M2[8][8] = M2[8][8] - eps
        M2[4][8] = M2[4][8] + eps
        M2[8][4] = M2[8][4] + eps
        ok, _, msg = exact_psd_rank(M2)
        assert ok, f"negative singlet perturbation rejected ({msg})"

    expect_fail("02_negative_singlet_perturbation", ctrl_singlet_neg_eig)

    # Control 3: Mix positive singlet mass (breaks Bose support SWAP M = M)
    def ctrl_singlet_pos_mass():
        M3 = copy.deepcopy(M_good)
        eps = QuadC(Fraction(1, 200), 0, 0, 0, 1)
        # Scale M3 by 99/100 and add 1/100 * |psi^-,00><psi^-,00|
        M3 = mat_scale(QuadC(Fraction(99, 100), 0, 0, 0, 1), M3)
        M3[4][4] = M3[4][4] + eps
        M3[8][8] = M3[8][8] + eps
        M3[4][8] = M3[4][8] - eps
        M3[8][4] = M3[8][4] - eps
        check_bose_and_marginal(M3, T)

    expect_fail("03_positive_singlet_breaks_bose", ctrl_singlet_pos_mass)

    # Control 4: Demand marginal at 1002/1000 * t0
    def ctrl_wrong_marginal():
        with open(DATA_DIR / "biased.json", "r", encoding="utf-8") as f:
            b = json.load(f)
        d = int(b["field_d"])
        rho = parse_matrix(b["rho"], d)
        t2 = parse_scalar(b["visibility"], d) * QuadC(Fraction(1002, 1000), 0, 0, 0, d)
        tgt = mat_add(
            mat_scale(t2, rho),
            mat_scale((QuadC.one(d) - t2) * QuadC(Fraction(1, 8), 0, 0, 0, d), mat_eye(8, d)),
        )
        T_wrong = [[QuadC(tgt[r][c].a, 0, tgt[r][c].c, 0, 1) for c in range(8)] for r in range(8)]
        check_bose_and_marginal(M_good, T_wrong)

    expect_fail("04_wrong_marginal_1002", ctrl_wrong_marginal)

    # Control 5: Lower visibility to 999/1000 * t0 (must NOT violate quartic)
    def ctrl_lower_visibility_separable():
        y = Fraction(999, 1000) * Fraction(1105, 3697)
        H = Fraction(999, 1000) * Fraction(3024, 3697)
        assert H**4 - (1 + y) * (1 - y) ** 3 > 0, "quartic violation fails at 999/1000 (state is separable)"

    expect_fail("05_separable_visibility_999", ctrl_lower_visibility_separable)

    # Control 6: Perturb M so PT(A1) breaks PSD while M remains Hermitian
    def ctrl_break_pt_A1():
        M6 = copy.deepcopy(M_good)
        big = QuadC(Fraction(1, 2), 0, 0, 0, 1)
        M6[0][15] = M6[0][15] + big
        M6[15][0] = M6[15][0] + big
        ok, _, msg = exact_psd_rank(partial_transpose(M6, 4, (0,)))
        assert ok, f"PT(A1) broken ({msg})"

    expect_fail("06_break_extension_PT_A1", ctrl_break_pt_A1)

    # Control 7: Rank-4 NPT projector (GHZ + 3 computational basis states)
    def ctrl_npt_rank4_projector():
        rho_npt = mat_zero(8, 8, 1)
        q18 = QuadC(Fraction(1, 8), 0, 0, 0, 1)
        q14 = QuadC(Fraction(1, 4), 0, 0, 0, 1)
        # 1/4 |GHZ><GHZ| + 1/4 (|001><001| + |010><010| + |100><100|)
        rho_npt[0][0] = q18
        rho_npt[0][7] = q18
        rho_npt[7][0] = q18
        rho_npt[7][7] = q18
        rho_npt[1][1] = q14
        rho_npt[2][2] = q14
        rho_npt[4][4] = q14
        ok, _, msg = exact_psd_rank(partial_transpose(rho_npt, 3, (0,)))
        assert ok, f"NPT rank-4 projector rejected by PT(A) ({msg})"

    expect_fail("07_npt_rank4_projector", ctrl_npt_rank4_projector)

    # Control 8: Primal Bloch vector outside unit ball
    with open(DATA_DIR / "endpoint.json", "r", encoding="utf-8") as f:
        ep = json.load(f)

    def ctrl_bloch_outside_ball():
        ep_bad = copy.deepcopy(ep)
        ep_bad["primal"][0]["bloch"][0] = ["2", "0", "0"]
        verify_one_certificate(ep_bad, "endpoint.json")

    expect_fail("08_bloch_outside_unit_ball", ctrl_bloch_outside_ball)

    # Control 9: Negative primal weight
    def ctrl_negative_primal_weight():
        ep_bad = copy.deepcopy(ep)
        ep_bad["primal"][0]["weight"] = "-1/12"
        verify_one_certificate(ep_bad, "endpoint.json")

    expect_fail("09_negative_primal_weight", ctrl_negative_primal_weight)

    # Control 10: Dual Q_cut negative diagonal
    def ctrl_dual_neg_diag():
        ep_bad = copy.deepcopy(ep)
        first_cut = next(iter(ep_bad["witness_cert"]["Q_cuts"]))
        ep_bad["witness_cert"]["Q_cuts"][first_cut][0][0] = [-1, 0, 0, 0]
        verify_one_certificate(ep_bad, "endpoint.json")

    expect_fail("10_dual_negative_diagonal", ctrl_dual_neg_diag)

    # Control 11: Dual Q_cut increased diagonal (remains PSD, breaks Sym^2(A) identity)
    def ctrl_dual_identity_mismatch():
        ep_bad = copy.deepcopy(ep)
        first_cut = next(iter(ep_bad["witness_cert"]["Q_cuts"]))
        cell = ep_bad["witness_cert"]["Q_cuts"][first_cut][0][0]
        if isinstance(cell, list):
            ep_bad["witness_cert"]["Q_cuts"][first_cut][0][0] = [str(Fraction(cell[0]) + 1), cell[1], cell[2], cell[3]]
        else:
            ep_bad["witness_cert"]["Q_cuts"][first_cut][0][0] = str(Fraction(cell) + 1)
        verify_one_certificate(ep_bad, "endpoint.json")

    expect_fail("11_dual_compression_identity_mismatch", ctrl_dual_identity_mismatch)

    # Control 12: Wrong visibility on single.json
    with open(DATA_DIR / "single.json", "r", encoding="utf-8") as f:
        sng = json.load(f)

    def ctrl_wrong_single_visibility():
        sng_bad = copy.deepcopy(sng)
        sng_bad["visibility"] = "sqrt(17)/6"
        verify_one_certificate(sng_bad, "single.json")

    expect_fail("12_wrong_visibility_single", ctrl_wrong_single_visibility)

    print("  PASS all 12/12 hostile negative controls properly rejected")


def main() -> int:
    run_all_9_certificates()
    run_chen_han_kye_checks()
    run_k76_extension_verification()
    run_50digit_constants_check()
    run_hostile_negative_controls()
    print("\nALL VERIFICATION CHECKS PASSED 100%")
    return 0


if __name__ == "__main__":
    sys.exit(main())
