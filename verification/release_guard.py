#!/usr/bin/env python3
"""
Shared pure-stdlib runtime guard, strict I/O, JSON/CSV/PNG/Zenodo/SHA256SUMS/.git
validators, and atomic dir_fd publishing helpers for release verification.
"""

from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import csv
import hashlib
import io
import json
import math
import os
import re
import secrets
import stat
import struct
import unicodedata
import zlib
from pathlib import Path
from typing import Any

EXPECTED_RELEASE_VERSION = "v1.0.1"
EXPECTED_ORCID = "0009-0002-3379-4540"
EXPECTED_CREATOR_NAME = "Lyle, Wayde"
EXPECTED_FIGURE_SIZE = (3216, 1368)
MAX_FIGURE_BYTES = 250 * 1024

IMMUTABLE_RELEASE_SHA256: dict[str, str] = {
    ".gitignore": "af4595b3e35dad4e01b213602b2a510bbe004f23ebee409bdbb2b3793e1b087e",
    "LICENSE": "87139eeaa93ec7b45b301588027b7eac36bbdf2a43389ce15e93724649624c5b",
    "README.md": "2b539a2281f251bfea525951e7a71946b31b852ea7d2873121c354ecc64c6802",
    "data/biased.json": "54a5acb96325ae2b0a883107b094d9f9c17932da4af9711085e9c6392cc44cd7",
    "data/close.json": "21c83ae9ed33614c88d471d21e8ee9173847d234ed3ca586ad243ad8d9f7b20a",
    "data/endpoint.json": "5acbd64429bce35fa02078e5e00e8d3699eef8216b7d5be82c2786221a7b2449",
    "data/exact_constants.json": "a1d99935ce7c3d22584e886337f9f4bb06c69a495410b14216f8a782a8132468",
    "data/extension.json": "9e7903df710bc7bf16119d0e1593cbbc9b240d1cffeeaacf5b5e226ad59654f6",
    "data/extension_curve.csv": "26996fddb07be68318c7e75ff76607c21ce1d0b2f531c4e86e63e21a47783894",
    "data/single.json": "79a319c4c452a55306a64f7b90af8cb59a8e870851673743140340cc8c824144",
    "data/tilted.json": "fa28ae3607eb0371b062065c9ad18d10ca8ca056535d33fb8e75c105300cca27",
    "data/unequal.json": "7d31cc27127cfc4408a4ed6fe7e6a8e05a0bd1200fd5ed8aea7fe5ebda31fed4",
    "figures/fig1_rank4_ppt_landscape.png": "4218f2361c5abe240aaf59838ad3690e080319c98c0cff4664cc5061148d6628",
    "figures/fig2_nonlmm_case3_and_dps_gap.png": "9620895e5e9858efdde86673497252b3854f58f081e98ca629639162e305ba65",
    "lean/Rank4PPT.lean": "be4fd336c9ec4948bc1fb0d23833aa0383a13f50b8e19442488de31fa88bede5",
    "lean/Rank4PPT/AxiomAudit.lean": "548ddac402eb6698187f6848f34cb5964bffe45e48e8cdad92241471e4ee5f1b",
    "lean/Rank4PPT/CertifiedInstances.lean": "5758a563bdf7030c74edc620ad5d39e700d202b04425f4ddba06d7543012ffd5",
    "lean/Rank4PPT/ClassificationLMM.lean": "82ce07d076768474b278e944370806843091af54b4848c05a632463546d05fcd",
    "lean/Rank4PPT/OrderedField.lean": "10f3fd165cf79b0e7252c32da0d35f5782f7337d2cfc970c2b7973a02f2bedb3",
    "lean/Rank4PPT/PauliAlgebra.lean": "32e6e5eac477ec8114468f9f1c56c9124d80d9592e9e4d77bfc0ed7e1fbd2fdb",
    "lean/Rank4PPT/Separability.lean": "a7e846398bd0dffc42d8ca28311182a485bafd857b87a20034438a32dfbb18be",
    "lean/Rank4PPT/SixDimSection.lean": "503e5653579ffd1c293da048de0567a605597b2795e6a169e63875ea87213909",
    "lean/Rank4PPT/UnrestrictedProjectors.lean": "992868bfd7c91e0e2456381ff00a514630b23f57e34221d580aa66b30ead371b",
    "lean/lake-manifest.json": "2dd87f20bb72e1d32abe3d88ec7648865420975d13e19ac4c7cc32ef1b3aefeb",
    "lean/lakefile.toml": "9ddec92334f2d4ba04c75a75ea51bf57f5448112f7a835e2d744e26be0cba5d3",
    "lean/lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "paper/MANUSCRIPT.md": "08a96c3eb5485c24687e9948d6b1fe478d64780cc4d67cf8fe44a478b5047047",
    "paper/THEOREM_COMPENDIUM.md": "1cb7e1045bb9a5ed025f89d3626d7c8b3d9e102aca57cd75d7d5fd609bbe9226",
}

CANONICAL_FIGURE_SHA256: dict[str, str] = {
    "fig1_rank4_ppt_landscape.png": IMMUTABLE_RELEASE_SHA256["figures/fig1_rank4_ppt_landscape.png"],
    "fig2_nonlmm_case3_and_dps_gap.png": IMMUTABLE_RELEASE_SHA256["figures/fig2_nonlmm_case3_and_dps_gap.png"],
}

MUTABLE_TRACKED_FILES: tuple[str, ...] = (
    ".zenodo.json",
    "verification/audit_lean_axioms.py",
    "verification/make_figures.py",
    "verification/release_guard.py",
    "verification/verify_all.py",
)

EXPECTED_SHA256SUMS_PATHS: tuple[str, ...] = tuple(
    sorted(set(IMMUTABLE_RELEASE_SHA256.keys()) | set(MUTABLE_TRACKED_FILES))
)

EXPECTED_REPO_FILES: frozenset[str] = frozenset(EXPECTED_SHA256SUMS_PATHS) | {"SHA256SUMS"}

EXPECTED_REPO_DIRS: frozenset[str] = frozenset(
    {
        "data",
        "figures",
        "lean",
        "lean/Rank4PPT",
        "paper",
        "verification",
    }
)

EXPECTED_LEAN_FILES: tuple[str, ...] = tuple(
    sorted(p for p in IMMUTABLE_RELEASE_SHA256 if p.endswith(".lean"))
)

_UNICODE_LINE_BREAKS = frozenset({"\u0085", "\u2028", "\u2029", "\u000b", "\u000c", "\u001c", "\u001d", "\u001e"})
_FORBIDDEN_DASHES = ("\u2013", "\u2014")

_STRICT_INT_RE = re.compile(r"\A-?(?:0|[1-9][0-9]*)\Z")
_STRICT_FLOAT_RE = re.compile(r"\A-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?\Z")
_ORCID_RE = re.compile(r"\A[0-9]{4}-[0-9]{4}-[0-9]{4}-[0-9]{3}[0-9X]\Z")
_SEMVER_TAG_RE = re.compile(r"\Av[0-9]+\.[0-9]+\.[0-9]+\Z")
_SHA256SUM_LINE_RE = re.compile(r"\A([0-9a-f]{64})  ([^\n]+)\Z")
_HEX40_RE = re.compile(r"\A[0-9a-f]{40}\Z")
_HEX2_RE = re.compile(r"\A[0-9a-f]{2}\Z")
_HEX38_RE = re.compile(r"\A[0-9a-f]{38}\Z")
_PACK_FILE_RE = re.compile(
    r"\A(?:pack-[0-9a-f]{40}\.(?:pack|idx|rev|bitmap|mtimes)|multi-pack-index)\Z"
)
_COMMIT_GRAPH_FILE_RE = re.compile(r"\A(?:commit-graph-chain|graph-[0-9a-f]{40}\.graph)\Z")
_SYMREF_RE = re.compile(r"\Aref: (refs/[^\s]+)\Z")
_PNG_CHUNK_TYPE_RE = re.compile(rb"\A[A-Za-z]{4}\Z")

_PNG_SIGNATURE = b"\x89PNG\r\n\x1a\n"
_PNG_CRITICAL_KNOWN = frozenset({b"IHDR", b"PLTE", b"IDAT", b"IEND"})
_PNG_VALID_BIT_DEPTHS: dict[int, tuple[int, ...]] = {
    0: (1, 2, 4, 8, 16),
    2: (8, 16),
    3: (1, 2, 4, 8),
    4: (8, 16),
    6: (8, 16),
}
_PNG_SAMPLES_PER_PIXEL: dict[int, int] = {
    0: 1,
    2: 3,
    3: 1,
    4: 2,
    6: 4,
}

_GIT_TOP_REQUIRED_FILES = frozenset({"HEAD", "config"})
_GIT_TOP_OPTIONAL_FILES = frozenset(
    {
        "AUTO_MERGE",
        "CHERRY_PICK_HEAD",
        "COMMIT_EDITMSG",
        "FETCH_HEAD",
        "MERGE_HEAD",
        "MERGE_MODE",
        "MERGE_MSG",
        "ORIG_HEAD",
        "description",
        "index",
        "packed-refs",
        "shallow",
    }
)
_GIT_TOP_REQUIRED_DIRS = frozenset({"objects", "refs"})
_GIT_TOP_OPTIONAL_DIRS = frozenset({"branches", "hooks", "info", "logs"})
_GIT_OBJECTS_INFO_FILES = frozenset({"packs", "alternates", "http-alternates", "commit-graph"})
_GIT_OBJECTS_INFO_DIRS = frozenset({"commit-graphs"})
_GIT_INFO_FILES = frozenset({"attributes", "exclude", "grafts", "refs"})


# ---------------------------------------------------------------------------
# Always-on runtime checks & strict type validators
# ---------------------------------------------------------------------------

def require(cond: object, msg: str) -> None:
    """Always-on invariant check (never disabled under -O or -OO)."""
    if type(msg) is not str:
        raise ValueError("require message must be str")
    if not cond:
        raise ValueError(msg)


def require_bool(value: object, name: str) -> bool:
    if type(name) is not str:
        raise ValueError("name must be str")
    if type(value) is not bool:
        raise ValueError(f"{name} must be exact bool, got {type(value).__name__}")
    return value


def require_int(
    value: object,
    name: str,
    *,
    lo: int | None = None,
    hi: int | None = None,
) -> int:
    """Strict exact-int check (rejecting bool and float) including bounds."""
    if type(name) is not str:
        raise ValueError("name must be str")
    if lo is not None and type(lo) is not int:
        raise ValueError(f"{name}: lo bound must be exact int, got {type(lo).__name__}")
    if hi is not None and type(hi) is not int:
        raise ValueError(f"{name}: hi bound must be exact int, got {type(hi).__name__}")
    if lo is not None and hi is not None and lo > hi:
        raise ValueError(f"{name}: invalid bounds lo > hi")
    if type(value) is not int:
        raise ValueError(f"{name} must be exact int, got {type(value).__name__}")
    if lo is not None and value < lo:
        raise ValueError(f"{name} below minimum bound {lo}")
    if hi is not None and value > hi:
        raise ValueError(f"{name} above maximum bound {hi}")
    return value


def require_finite_number(
    value: object,
    name: str,
    *,
    lo: float | int | None = None,
    hi: float | int | None = None,
) -> float:
    if type(name) is not str:
        raise ValueError("name must be str")
    if lo is not None:
        if type(lo) not in (int, float) or not math.isfinite(lo):
            raise ValueError(f"{name}: invalid lo bound")
    if hi is not None:
        if type(hi) not in (int, float) or not math.isfinite(hi):
            raise ValueError(f"{name}: invalid hi bound")
    if lo is not None and hi is not None and lo > hi:
        raise ValueError(f"{name}: invalid bounds lo > hi")
    if type(value) not in (int, float):
        raise ValueError(f"{name} must be int or float (not bool), got {type(value).__name__}")
    fval = float(value)
    if not math.isfinite(fval):
        raise ValueError(f"{name} must be finite")
    if lo is not None and fval < lo:
        raise ValueError(f"{name} below minimum bound")
    if hi is not None and fval > hi:
        raise ValueError(f"{name} above maximum bound")
    return fval


def require_str(value: object, name: str, *, non_empty: bool = False) -> str:
    if type(name) is not str:
        raise ValueError("name must be str")
    require_bool(non_empty, "non_empty")
    if type(value) is not str:
        raise ValueError(f"{name} must be str, got {type(value).__name__}")
    if non_empty and not value:
        raise ValueError(f"{name} must be non-empty")
    return value


def require_bytes(value: object, name: str) -> bytes:
    if type(name) is not str:
        raise ValueError("name must be str")
    if type(value) is not bytes:
        raise ValueError(f"{name} must be bytes, got {type(value).__name__}")
    return value


def python_subprocess_flags() -> list[str]:
    """Propagate -B and -O/-OO flags to child Python invocations."""
    flags = ["-B"]
    if sys.flags.optimize >= 2:
        flags.append("-OO")
    elif sys.flags.optimize == 1:
        flags.append("-O")
    return flags


def check_no_forbidden_dashes(text: str, label: str = "text") -> None:
    require_str(text, "text")
    require_str(label, "label")
    for ch in _FORBIDDEN_DASHES:
        if ch in text:
            raise ValueError(f"{label} contains forbidden dash U+{ord(ch):04X}")


def sha256_hex(data: bytes) -> str:
    require_bytes(data, "data")
    return hashlib.sha256(data).hexdigest()


# ---------------------------------------------------------------------------
# Strict UTF-8 LF-only decoding, line splitting, and CSV parsing
# ---------------------------------------------------------------------------

def validate_clean_text(
    text: str,
    label: str = "text",
    *,
    allow_newlines: bool = True,
    allow_tabs: bool = False,
) -> str:
    require_str(text, "text")
    require_str(label, "label")
    require_bool(allow_newlines, "allow_newlines")
    require_bool(allow_tabs, "allow_tabs")
    for ch in text:
        cp = ord(ch)
        if 0xD800 <= cp <= 0xDFFF:
            raise ValueError(f"{label}: unpaired surrogate U+{cp:04X}")
        if ch == "\r":
            raise ValueError(f"{label}: CR line ending rejected")
        if ch in _UNICODE_LINE_BREAKS:
            raise ValueError(f"{label}: Unicode line/record separator U+{cp:04X} rejected")
        if ch == "\n":
            if not allow_newlines:
                raise ValueError(f"{label}: newline not permitted")
            continue
        if ch == "\t":
            if not allow_tabs:
                raise ValueError(f"{label}: tab character not permitted")
            continue
        if cp < 0x20 or cp == 0x7F or (0x80 <= cp <= 0x9F):
            raise ValueError(f"{label}: control character U+{cp:04X} rejected")
    return text


def decode_utf8_lf_only(raw: bytes, label: str = "file", *, allow_tabs: bool = False) -> str:
    require_bytes(raw, "raw")
    require_str(label, "label")
    require_bool(allow_tabs, "allow_tabs")
    if raw.startswith(b"\xef\xbb\xbf"):
        raise ValueError(f"{label}: UTF-8 BOM rejected")
    if b"\x00" in raw:
        raise ValueError(f"{label}: NUL byte rejected")
    if b"\x0d" in raw:
        raise ValueError(f"{label}: CR byte rejected")
    try:
        text = raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise ValueError(f"{label}: invalid UTF-8: {exc}") from exc
    return validate_clean_text(text, label=label, allow_newlines=True, allow_tabs=allow_tabs)


def split_lf_lines(
    text: str,
    *,
    require_trailing_lf: bool = False,
    allow_tabs: bool = False,
    label: str = "text",
) -> list[str]:
    """Split LF-only text into lines strictly on ASCII LF."""
    require_bool(require_trailing_lf, "require_trailing_lf")
    validate_clean_text(text, label=label, allow_newlines=True, allow_tabs=allow_tabs)
    if text == "":
        if require_trailing_lf:
            raise ValueError(f"{label}: empty text missing trailing LF")
        return []
    if text.endswith("\n"):
        return text[:-1].split("\n")
    if require_trailing_lf:
        raise ValueError(f"{label}: missing required trailing LF")
    return text.split("\n")


def parse_strict_float_token(token: str, label: str = "float", *, max_digits: int = 1000) -> float:
    require_str(token, "token", non_empty=True)
    require_str(label, "label")
    require_int(max_digits, "max_digits", lo=1)
    if len(token) > max_digits:
        raise ValueError(f"{label}: float token exceeds max_digits={max_digits}")
    if _STRICT_FLOAT_RE.fullmatch(token) is None:
        raise ValueError(f"{label}: malformed float token {token!r}")
    mantissa = token.split("e")[0].split("E")[0]
    has_nonzero = any(ch in "123456789" for ch in mantissa)
    if token.startswith("-") and not has_nonzero:
        raise ValueError(f"{label}: negative zero rejected")
    val = float(token)
    if not math.isfinite(val):
        raise ValueError(f"{label}: float overflow or non-finite value")
    if val == 0.0 and has_nonzero:
        raise ValueError(f"{label}: float underflow to zero")
    if val == 0.0 and math.copysign(1.0, val) < 0.0:
        raise ValueError(f"{label}: negative zero rejected")
    return val


def _parse_rfc4180_single_line(line: str, label: str) -> list[str]:
    fields: list[str] = []
    n = len(line)
    i = 0
    while True:
        if i < n and line[i] == '"':
            i += 1
            buf: list[str] = []
            closed = False
            while i < n:
                ch = line[i]
                if ch == '"':
                    if i + 1 < n and line[i + 1] == '"':
                        buf.append('"')
                        i += 2
                    else:
                        i += 1
                        closed = True
                        break
                else:
                    buf.append(ch)
                    i += 1
            if not closed:
                raise ValueError(f"{label}: unclosed or multiline quoted CSV field")
            fields.append("".join(buf))
            if i == n:
                break
            if line[i] != ",":
                raise ValueError(f"{label}: unexpected character after closing CSV quote")
            i += 1
            if i == n:
                fields.append("")
                break
        else:
            start = i
            while i < n and line[i] != ",":
                if line[i] == '"':
                    raise ValueError(f"{label}: bare quote forbidden in unquoted CSV field")
                i += 1
            fields.append(line[start:i])
            if i == n:
                break
            i += 1
            if i == n:
                fields.append("")
                break
    return fields


def parse_strict_csv_bytes(
    raw: bytes,
    expected_headers: tuple[str, ...] | list[str],
    label: str = "csv",
) -> list[list[str]]:
    require_bytes(raw, "raw")
    require_str(label, "label")
    if type(expected_headers) not in (tuple, list) or not expected_headers:
        raise ValueError("expected_headers must be a non-empty tuple or list of str")
    headers = [require_str(h, "header", non_empty=True) for h in expected_headers]

    text = decode_utf8_lf_only(raw, label=label, allow_tabs=False)
    if not text:
        raise ValueError(f"{label}: empty CSV")
    if not text.endswith("\n"):
        raise ValueError(f"{label}: CSV missing trailing LF")
    strict_rows = [_parse_rfc4180_single_line(ln, label) for ln in text[:-1].split("\n")]
    reader = csv.reader(io.StringIO(text, newline=""), strict=True)
    try:
        rows = list(reader)
    except csv.Error as exc:
        raise ValueError(f"{label}: strict CSV parse error: {exc}") from exc
    if rows != strict_rows:
        raise ValueError(f"{label}: CSV failed strict RFC 4180 cross-check")
    if not rows:
        raise ValueError(f"{label}: CSV has no header row")
    for row_idx, row in enumerate(rows):
        for col_idx, cell in enumerate(row):
            if "\n" in cell or "\r" in cell:
                raise ValueError(f"{label}: multiline CSV cell rejected at row {row_idx} col {col_idx}")
            validate_clean_text(
                cell,
                label=f"{label}[{row_idx},{col_idx}]",
                allow_newlines=False,
                allow_tabs=False,
            )
    if rows[0] != headers:
        raise ValueError(f"{label}: header mismatch: got {rows[0]!r}, expected {headers!r}")
    data_rows = rows[1:]
    if not data_rows:
        raise ValueError(f"{label}: CSV has no data rows")
    for row_idx, row in enumerate(data_rows, start=1):
        if len(row) != len(headers):
            raise ValueError(
                f"{label}: row {row_idx} has {len(row)} columns, expected {len(headers)}"
            )
    return data_rows


# ---------------------------------------------------------------------------
# Raw-component POSIX path resolver & non-blocking regular-file I/O
# ---------------------------------------------------------------------------

def _validate_raw_path_str(raw_path: str, label: str = "path") -> str:
    require_str(raw_path, label, non_empty=True)
    validate_clean_text(raw_path, label=label, allow_newlines=False, allow_tabs=False)
    if "\x00" in raw_path:
        raise ValueError(f"{label}: NUL byte rejected")
    return raw_path


def _is_git_component(name: str) -> bool:
    require_str(name, "name")
    return unicodedata.normalize("NFC", name).casefold() == ".git"


def _resolve_base_dir(base_dir: Path | None, *, allow_macos_system_symlinks: bool) -> Path:
    if base_dir is None:
        raw_cwd = os.getcwd()
        return resolve_safe_path(
            raw_cwd,
            base_dir=Path("/"),
            must_exist=True,
            expect_dir=True,
            allow_macos_system_symlinks=allow_macos_system_symlinks,
        )
    if not isinstance(base_dir, Path):
        raise ValueError("base_dir must be a Path or None")
    raw_base = os.fspath(base_dir)
    if not raw_base.startswith("/"):
        raise ValueError("base_dir must be absolute")
    if base_dir == Path("/"):
        return Path("/")
    return resolve_safe_path(
        raw_base,
        base_dir=Path("/"),
        must_exist=True,
        expect_dir=True,
        allow_macos_system_symlinks=allow_macos_system_symlinks,
    )


def resolve_safe_path(
    raw_path: str,
    *,
    base_dir: Path | None = None,
    must_exist: bool = True,
    expect_dir: bool = False,
    expect_file: bool = False,
    allow_macos_system_symlinks: bool = True,
) -> Path:
    """
    Walk raw POSIX path components before Path normalization.
    Rejects symlinks (except leading macOS /tmp, /var, /etc -> /private/*),
    sym/../, file/../, file/., file/, and non-regular files.
    """
    _validate_raw_path_str(raw_path, "raw_path")
    require_bool(must_exist, "must_exist")
    require_bool(expect_dir, "expect_dir")
    require_bool(expect_file, "expect_file")
    require_bool(allow_macos_system_symlinks, "allow_macos_system_symlinks")
    if expect_dir and expect_file:
        raise ValueError("expect_dir and expect_file cannot both be True")

    trailing_slash = raw_path.endswith("/")
    if expect_file and trailing_slash:
        raise ValueError(f"Trailing slash rejected on file path: {raw_path!r}")

    if raw_path.startswith("/"):
        cur = Path("/")
        rest = raw_path[1:]
    else:
        cur = _resolve_base_dir(base_dir, allow_macos_system_symlinks=allow_macos_system_symlinks)
        rest = raw_path

    if rest == "":
        if expect_file:
            raise ValueError(f"Root directory is not a regular file: {raw_path!r}")
        return cur

    raw_parts = rest.split("/")
    if trailing_slash:
        raw_parts = raw_parts[:-1]
    if any(part == "" for part in raw_parts):
        raise ValueError(f"Empty path segment rejected in {raw_path!r}")

    if expect_file and raw_parts[-1] in (".", ".."):
        raise ValueError(f"Dot component rejected as file target: {raw_path!r}")

    nonexistent_tail = False
    for idx, seg in enumerate(raw_parts):
        is_last = idx == len(raw_parts) - 1

        if nonexistent_tail:
            if seg in (".", ".."):
                raise ValueError(f"Relative traversal after non-existent path rejected: {raw_path!r}")
            cur = cur / seg
            continue

        st_cur = os.lstat(os.fspath(cur))
        if stat.S_ISLNK(st_cur.st_mode) or not stat.S_ISDIR(st_cur.st_mode):
            raise ValueError(f"Parent is not a real directory while resolving {raw_path!r}")

        if seg == ".":
            continue
        if seg == "..":
            cur = cur.parent
            continue

        if (
            allow_macos_system_symlinks
            and sys.platform == "darwin"
            and cur == Path("/")
            and seg in ("tmp", "var", "etc")
        ):
            candidate = Path("/") / seg
            try:
                st_top = os.lstat(os.fspath(candidate))
            except OSError as exc:
                raise ValueError(f"Cannot lstat /{seg}: {exc}") from exc
            if stat.S_ISLNK(st_top.st_mode):
                link_target = os.readlink(os.fspath(candidate))
                if link_target == f"private/{seg}":
                    mapped = Path("/private") / seg
                    st_mapped = os.lstat(os.fspath(mapped))
                    if stat.S_ISLNK(st_mapped.st_mode) or not stat.S_ISDIR(st_mapped.st_mode):
                        raise ValueError(f"Mapped macOS system path /private/{seg} is not a real directory")
                    cur = mapped
                    continue
                raise ValueError(f"Unexpected symlink target for /{seg}: {link_target!r}")

        nxt = cur / seg
        try:
            st_nxt = os.lstat(os.fspath(nxt))
        except FileNotFoundError:
            if must_exist:
                raise ValueError(f"Path does not exist: {raw_path!r}")
            if not is_last and not expect_dir:
                raise ValueError(f"Parent directory does not exist for {raw_path!r}")
            nonexistent_tail = True
            cur = nxt
            continue
        except OSError as exc:
            raise ValueError(f"Cannot lstat component while resolving {raw_path!r}: {exc}") from exc

        if stat.S_ISLNK(st_nxt.st_mode):
            raise ValueError(f"Symlink component rejected in {raw_path!r}")

        if not is_last or trailing_slash:
            if not stat.S_ISDIR(st_nxt.st_mode):
                raise ValueError(f"Non-directory ancestor rejected in {raw_path!r}")
        else:
            if expect_dir and not stat.S_ISDIR(st_nxt.st_mode):
                raise ValueError(f"Expected directory, got non-directory: {raw_path!r}")
            if expect_file and not stat.S_ISREG(st_nxt.st_mode):
                raise ValueError(f"Expected regular file, got non-regular path: {raw_path!r}")

        cur = nxt

    if must_exist:
        st_final = os.lstat(os.fspath(cur))
        if stat.S_ISLNK(st_final.st_mode):
            raise ValueError(f"Resolved target is a symlink: {raw_path!r}")
        if expect_dir and not stat.S_ISDIR(st_final.st_mode):
            raise ValueError(f"Resolved target is not a directory: {raw_path!r}")
        if expect_file and not stat.S_ISREG(st_final.st_mode):
            raise ValueError(f"Resolved target is not a regular file: {raw_path!r}")

    return cur


def read_regular_file_bytes(
    path: str | Path,
    *,
    max_bytes: int = 64 * 1024 * 1024,
    bytes_cache: dict[Path, bytes] | None = None,
    base_dir: Path | None = None,
) -> bytes:
    """
    Non-blocking regular-file read with lstat + O_NOFOLLOW|O_NONBLOCK + fstat
    (st_dev, st_ino) verification and optional single-read bytes_cache reuse.
    """
    require_int(max_bytes, "max_bytes", lo=1)
    if bytes_cache is not None and type(bytes_cache) is not dict:
        raise ValueError("bytes_cache must be dict or None")

    if type(path) is str:
        resolved = resolve_safe_path(
            path,
            base_dir=base_dir,
            must_exist=True,
            expect_file=True,
        )
    elif isinstance(path, Path):
        resolved = resolve_safe_path(
            os.fspath(path),
            base_dir=base_dir,
            must_exist=True,
            expect_file=True,
        )
    else:
        raise ValueError(f"path must be str or Path, got {type(path).__name__}")

    if bytes_cache is not None and resolved in bytes_cache:
        cached = bytes_cache[resolved]
        require_bytes(cached, "cached_bytes")
        if len(cached) > max_bytes:
            raise ValueError(f"Cached file exceeds max_bytes={max_bytes}: {resolved}")
        return cached

    path_str = os.fspath(resolved)
    try:
        st_l = os.lstat(path_str)
    except OSError as exc:
        raise ValueError(f"lstat failed for {path_str}: {exc}") from exc

    if stat.S_ISLNK(st_l.st_mode) or not stat.S_ISREG(st_l.st_mode):
        raise ValueError(f"Non-regular file rejected: {path_str}")
    if st_l.st_size > max_bytes:
        raise ValueError(f"File exceeds max_bytes={max_bytes}: {path_str}")

    open_flags = os.O_RDONLY
    if hasattr(os, "O_NOFOLLOW"):
        open_flags |= os.O_NOFOLLOW
    if hasattr(os, "O_NONBLOCK"):
        open_flags |= os.O_NONBLOCK
    if hasattr(os, "O_CLOEXEC"):
        open_flags |= os.O_CLOEXEC

    try:
        fd = os.open(path_str, open_flags)
    except OSError as exc:
        raise ValueError(f"Failed to open regular file {path_str}: {exc}") from exc

    try:
        st_f = os.fstat(fd)
        if not stat.S_ISREG(st_f.st_mode):
            raise ValueError(f"Opened descriptor is not a regular file: {path_str}")
        if (st_f.st_dev, st_f.st_ino) != (st_l.st_dev, st_l.st_ino):
            raise ValueError(f"TOCTOU mismatch on (st_dev, st_ino) for {path_str}")
        if st_f.st_size > max_bytes:
            raise ValueError(f"File size exceeds max_bytes={max_bytes}: {path_str}")

        chunks: list[bytes] = []
        total = 0
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            total += len(chunk)
            if total > max_bytes:
                raise ValueError(f"Read exceeded max_bytes={max_bytes}: {path_str}")
            chunks.append(chunk)
        data = b"".join(chunks)
    finally:
        os.close(fd)

    if bytes_cache is not None:
        bytes_cache[resolved] = data
    return data


# ---------------------------------------------------------------------------
# Single-hooked strict JSON parser
# ---------------------------------------------------------------------------

def _reject_json_constant(token: str) -> Any:
    raise ValueError(f"Non-standard JSON constant rejected: {token!r}")


def _parse_strict_int(token: str, *, max_digits: int = 1000) -> int:
    require_str(token, "token", non_empty=True)
    require_int(max_digits, "max_digits", lo=1)
    if _STRICT_INT_RE.fullmatch(token) is None:
        raise ValueError(f"Malformed JSON integer: {token!r}")
    if token == "-0":
        raise ValueError("Negative zero JSON integer rejected")
    digits = token[1:] if token.startswith("-") else token
    if len(digits) > max_digits:
        raise ValueError(f"JSON integer exceeds max_digits={max_digits}")
    return int(token)


def _parse_strict_float(
    token: str,
    *,
    allow_floats: bool = False,
    max_digits: int = 1000,
) -> float:
    require_bool(allow_floats, "allow_floats")
    require_int(max_digits, "max_digits", lo=1)
    if not allow_floats:
        raise ValueError(f"Floating-point JSON number rejected: {token!r}")
    return parse_strict_float_token(token, label="json_float", max_digits=max_digits)


def _validate_json_string(value: str, label: str = "json_string") -> str:
    return validate_clean_text(value, label=label, allow_newlines=False, allow_tabs=False)


def _validate_json_tree(
    obj: object,
    *,
    allow_floats: bool = False,
    max_depth: int = 64,
    _depth: int = 0,
) -> None:
    require_bool(allow_floats, "allow_floats")
    require_int(max_depth, "max_depth", lo=1)
    require_int(_depth, "_depth", lo=0)
    if _depth > max_depth:
        raise ValueError(f"JSON nesting exceeds max_depth={max_depth}")

    if obj is None or type(obj) is bool:
        return
    if type(obj) is int:
        return
    if type(obj) is float:
        if not allow_floats:
            raise ValueError("Float value rejected in JSON tree")
        if not math.isfinite(obj):
            raise ValueError("Non-finite float value in JSON tree")
        if obj == 0.0 and math.copysign(1.0, obj) < 0.0:
            raise ValueError("Negative zero float in JSON tree")
        return
    if type(obj) is str:
        _validate_json_string(obj)
        return
    if type(obj) is list:
        for item in obj:
            _validate_json_tree(
                item,
                allow_floats=allow_floats,
                max_depth=max_depth,
                _depth=_depth + 1,
            )
        return
    if type(obj) is dict:
        for k, v in obj.items():
            if type(k) is not str:
                raise ValueError("JSON object key must be str")
            _validate_json_string(k, label="json_key")
            _validate_json_tree(
                v,
                allow_floats=allow_floats,
                max_depth=max_depth,
                _depth=_depth + 1,
            )
        return
    raise ValueError(f"Unsupported type in JSON tree: {type(obj).__name__}")


def parse_strict_json_text(
    text: str,
    label: str = "json",
    *,
    allow_floats: bool = False,
    max_depth: int = 64,
    max_digits: int = 1000,
) -> Any:
    require_str(text, "text", non_empty=True)
    require_str(label, "label")
    require_bool(allow_floats, "allow_floats")
    require_int(max_depth, "max_depth", lo=1)
    require_int(max_digits, "max_digits", lo=1)
    validate_clean_text(text, label=label, allow_newlines=True, allow_tabs=False)

    def _object_pairs_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            _validate_json_string(k, label=f"{label}.key")
            if k in out:
                raise ValueError(f"{label}: duplicate JSON key {k!r}")
            out[k] = v
        return out

    try:
        parsed = json.loads(
            text,
            parse_constant=_reject_json_constant,
            parse_int=lambda tok: _parse_strict_int(tok, max_digits=max_digits),
            parse_float=lambda tok: _parse_strict_float(
                tok, allow_floats=allow_floats, max_digits=max_digits
            ),
            object_pairs_hook=_object_pairs_hook,
        )
    except ValueError:
        raise
    except Exception as exc:
        raise ValueError(f"{label}: JSON parse failure: {exc}") from exc

    _validate_json_tree(parsed, allow_floats=allow_floats, max_depth=max_depth)
    return parsed


def parse_strict_json_bytes(
    raw: bytes,
    label: str = "json",
    *,
    allow_floats: bool = False,
    max_depth: int = 64,
    max_digits: int = 1000,
) -> Any:
    text = decode_utf8_lf_only(raw, label=label, allow_tabs=False)
    return parse_strict_json_text(
        text,
        label=label,
        allow_floats=allow_floats,
        max_depth=max_depth,
        max_digits=max_digits,
    )


# ---------------------------------------------------------------------------
# ORCID & closed-schema .zenodo.json validation
# ---------------------------------------------------------------------------

def validate_orcid(orcid: str) -> str:
    require_str(orcid, "orcid", non_empty=True)
    if _ORCID_RE.fullmatch(orcid) is None:
        raise ValueError(f"ORCID does not match ASCII format: {orcid!r}")
    digits = orcid.replace("-", "")
    total = 0
    for ch in digits[:-1]:
        total = (total + int(ch)) * 2
    remainder = total % 11
    result = (12 - remainder) % 11
    expected = "X" if result == 10 else str(result)
    if digits[-1] != expected:
        raise ValueError(f"ORCID ISO 7064 MOD 11-2 checksum mismatch: {orcid!r}")
    return orcid


def validate_zenodo_json(
    repo_root: Path,
    *,
    expected_version: str = EXPECTED_RELEASE_VERSION,
    bytes_cache: dict[Path, bytes] | None = None,
) -> dict[str, Any]:
    if not isinstance(repo_root, Path):
        raise ValueError("repo_root must be Path")
    require_str(expected_version, "expected_version", non_empty=True)
    raw = read_regular_file_bytes(repo_root / ".zenodo.json", bytes_cache=bytes_cache)
    doc = parse_strict_json_bytes(raw, label=".zenodo.json", allow_floats=False)
    if type(doc) is not dict:
        raise ValueError(".zenodo.json root must be a JSON object")

    expected_keys = {
        "title",
        "upload_type",
        "version",
        "license",
        "creators",
        "description",
        "keywords",
        "related_identifiers",
    }
    if set(doc.keys()) != expected_keys:
        raise ValueError(
            f".zenodo.json schema mismatch: keys={sorted(doc.keys())}, expected={sorted(expected_keys)}"
        )

    title = require_str(doc["title"], ".zenodo.json.title", non_empty=True)
    check_no_forbidden_dashes(title, ".zenodo.json.title")

    upload_type = require_str(doc["upload_type"], ".zenodo.json.upload_type", non_empty=True)
    require(upload_type == "dataset", f".zenodo.json upload_type must be 'dataset', got {upload_type!r}")

    version = require_str(doc["version"], ".zenodo.json.version", non_empty=True)
    require(_SEMVER_TAG_RE.fullmatch(version) is not None, f"Invalid version format: {version!r}")
    require(version == expected_version, f".zenodo.json version {version!r} != {expected_version!r}")

    lic = require_str(doc["license"], ".zenodo.json.license", non_empty=True)
    require(lic == "MIT", f".zenodo.json license must be 'MIT', got {lic!r}")

    desc = require_str(doc["description"], ".zenodo.json.description", non_empty=True)
    check_no_forbidden_dashes(desc, ".zenodo.json.description")

    creators = doc["creators"]
    if type(creators) is not list or not creators:
        raise ValueError(".zenodo.json creators must be a non-empty list")
    found_expected_creator = False
    for idx, creator in enumerate(creators):
        if type(creator) is not dict:
            raise ValueError(f".zenodo.json creators[{idx}] must be an object")
        if set(creator.keys()) != {"name", "affiliation", "orcid"}:
            raise ValueError(f".zenodo.json creators[{idx}] keys mismatch: {sorted(creator.keys())}")
        cname = require_str(creator["name"], f"creators[{idx}].name", non_empty=True)
        caff = require_str(creator["affiliation"], f"creators[{idx}].affiliation", non_empty=True)
        corcid = validate_orcid(require_str(creator["orcid"], f"creators[{idx}].orcid", non_empty=True))
        check_no_forbidden_dashes(cname, f"creators[{idx}].name")
        check_no_forbidden_dashes(caff, f"creators[{idx}].affiliation")
        if cname == EXPECTED_CREATOR_NAME and corcid == EXPECTED_ORCID:
            found_expected_creator = True
    require(found_expected_creator, ".zenodo.json missing expected creator and ORCID")

    keywords = doc["keywords"]
    if type(keywords) is not list or not keywords:
        raise ValueError(".zenodo.json keywords must be a non-empty list")
    seen_kw: set[str] = set()
    for idx, kw in enumerate(keywords):
        kws = require_str(kw, f"keywords[{idx}]", non_empty=True)
        check_no_forbidden_dashes(kws, f"keywords[{idx}]")
        if kws in seen_kw:
            raise ValueError(f".zenodo.json duplicate keyword {kws!r}")
        seen_kw.add(kws)

    rel_ids = doc["related_identifiers"]
    if type(rel_ids) is not list or not rel_ids:
        raise ValueError(".zenodo.json related_identifiers must be a non-empty list")
    for idx, item in enumerate(rel_ids):
        if type(item) is not dict:
            raise ValueError(f".zenodo.json related_identifiers[{idx}] must be an object")
        if set(item.keys()) != {"identifier", "relation", "scheme"}:
            raise ValueError(f".zenodo.json related_identifiers[{idx}] keys mismatch")
        ident = require_str(item["identifier"], f"related_identifiers[{idx}].identifier", non_empty=True)
        rel = require_str(item["relation"], f"related_identifiers[{idx}].relation", non_empty=True)
        scheme = require_str(item["scheme"], f"related_identifiers[{idx}].scheme", non_empty=True)
        check_no_forbidden_dashes(ident, f"related_identifiers[{idx}].identifier")
        require(
            rel in {"cites", "isSupplementTo", "isDocumentedBy"},
            f"Unsupported related_identifiers relation: {rel!r}",
        )
        require(
            scheme in {"doi", "arxiv", "url"},
            f"Unsupported related_identifiers scheme: {scheme!r}",
        )

    return doc


# ---------------------------------------------------------------------------
# Full PNG structural + CRC + tRNS + zlib + scanline + palette + Pillow checks
# ---------------------------------------------------------------------------

def _paeth_predictor(a: int, b: int, c: int) -> int:
    require_int(a, "a", lo=0, hi=255)
    require_int(b, "b", lo=0, hi=255)
    require_int(c, "c", lo=0, hi=255)
    p = a + b - c
    pa = abs(p - a)
    pb = abs(p - b)
    pc = abs(p - c)
    if pa <= pb and pa <= pc:
        return a
    if pb <= pc:
        return b
    return c


def _unfilter_scanlines(raw: bytes, width: int, height: int, bits_per_pixel: int) -> bytes:
    require_bytes(raw, "raw")
    require_int(width, "width", lo=1)
    require_int(height, "height", lo=1)
    require_int(bits_per_pixel, "bits_per_pixel", lo=1, hi=64)

    row_bytes = (width * bits_per_pixel + 7) // 8
    stride = row_bytes + 1
    expected_len = height * stride
    if len(raw) != expected_len:
        raise ValueError(f"Uncompressed scanline length {len(raw)} != expected {expected_len}")

    bpp = max(1, (bits_per_pixel + 7) // 8)
    out = bytearray(height * row_bytes)
    prev = bytearray(row_bytes)

    for y in range(height):
        src_off = y * stride
        flt = raw[src_off]
        dst_off = y * row_bytes
        if flt == 0:
            row = bytearray(raw[src_off + 1 : src_off + stride])
        elif flt == 1:
            row = bytearray(row_bytes)
            for i in range(row_bytes):
                left = row[i - bpp] if i >= bpp else 0
                row[i] = (raw[src_off + 1 + i] + left) & 0xFF
        elif flt == 2:
            row = bytearray(row_bytes)
            for i in range(row_bytes):
                row[i] = (raw[src_off + 1 + i] + prev[i]) & 0xFF
        elif flt == 3:
            row = bytearray(row_bytes)
            for i in range(row_bytes):
                left = row[i - bpp] if i >= bpp else 0
                up = prev[i]
                row[i] = (raw[src_off + 1 + i] + ((left + up) >> 1)) & 0xFF
        elif flt == 4:
            row = bytearray(row_bytes)
            for i in range(row_bytes):
                left = row[i - bpp] if i >= bpp else 0
                up = prev[i]
                up_left = prev[i - bpp] if i >= bpp else 0
                row[i] = (raw[src_off + 1 + i] + _paeth_predictor(left, up, up_left)) & 0xFF
        else:
            raise ValueError(f"Invalid PNG scanline filter type {flt} at row {y}")
        out[dst_off : dst_off + row_bytes] = row
        prev = row

    return bytes(out)


def _check_palette_indices(
    unfiltered: bytes,
    width: int,
    height: int,
    bit_depth: int,
    palette_entries: int,
) -> None:
    require_bytes(unfiltered, "unfiltered")
    require_int(width, "width", lo=1)
    require_int(height, "height", lo=1)
    require_int(bit_depth, "bit_depth", lo=1, hi=8)
    require_int(palette_entries, "palette_entries", lo=1, hi=256)
    require(bit_depth in (1, 2, 4, 8), f"Invalid indexed PNG bit_depth: {bit_depth}")

    row_bytes = (width * bit_depth + 7) // 8
    require(len(unfiltered) == height * row_bytes, "Palette scanline buffer size mismatch")

    if bit_depth == 8:
        if palette_entries < 256:
            max_idx = max(unfiltered)
            if max_idx >= palette_entries:
                raise ValueError(f"Palette index {max_idx} >= palette_entries {palette_entries}")
        return

    mask = (1 << bit_depth) - 1
    pixels_per_byte = 8 // bit_depth
    for y in range(height):
        row_start = y * row_bytes
        px = 0
        for b_idx in range(row_bytes):
            byte_val = unfiltered[row_start + b_idx]
            for shift_idx in range(pixels_per_byte - 1, -1, -1):
                if px >= width:
                    break
                idx_val = (byte_val >> (shift_idx * bit_depth)) & mask
                if idx_val >= palette_entries:
                    raise ValueError(
                        f"Palette index {idx_val} >= palette_entries {palette_entries} at ({px},{y})"
                    )
                px += 1


def _adam7_pass_dims(width: int, height: int) -> list[tuple[int, int]]:
    require_int(width, "width", lo=1, hi=65535)
    require_int(height, "height", lo=1, hi=65535)
    params = (
        (0, 0, 8, 8),
        (4, 0, 8, 8),
        (0, 4, 4, 8),
        (2, 0, 4, 4),
        (0, 2, 2, 4),
        (1, 0, 2, 2),
        (0, 1, 1, 2),
    )
    dims: list[tuple[int, int]] = []
    for x0, y0, dx, dy in params:
        pw = (width - x0 + dx - 1) // dx if width > x0 else 0
        ph = (height - y0 + dy - 1) // dy if height > y0 else 0
        if pw > 0 and ph > 0:
            dims.append((pw, ph))
    return dims


def validate_png_bytes(
    data: bytes,
    label: str = "png",
    *,
    expected_size: tuple[int, int] | None = None,
    max_bytes: int | None = None,
    max_pixels: int = 32_000_000,
) -> dict[str, Any]:
    """Full pure-stdlib PNG structural, CRC, critical chunk, tRNS, zlib, scanline, and palette check."""
    require_bytes(data, "data")
    require_str(label, "label")
    require_int(max_pixels, "max_pixels", lo=1)
    if max_bytes is not None:
        require_int(max_bytes, "max_bytes", lo=1)
        if len(data) > max_bytes:
            raise ValueError(f"{label}: size {len(data)} exceeds max_bytes={max_bytes}")
    if expected_size is not None:
        if type(expected_size) is not tuple or len(expected_size) != 2:
            raise ValueError(f"{label}: expected_size must be a 2-tuple of exact ints")
        require_int(expected_size[0], "expected_size[0]", lo=1)
        require_int(expected_size[1], "expected_size[1]", lo=1)

    if len(data) < 33 or not data.startswith(_PNG_SIGNATURE):
        raise ValueError(f"{label}: invalid PNG signature or truncated header")

    pos = 8
    n = len(data)
    chunk_idx = 0
    seen_ihdr = False
    seen_plte = False
    seen_trns = False
    seen_idat = False
    ended_idat = False
    seen_iend = False

    width = 0
    height = 0
    bit_depth = 0
    color_type = 0
    interlace = 0
    palette_entries = 0
    idat_parts: list[bytes] = []

    while pos < n:
        if seen_iend:
            raise ValueError(f"{label}: trailing bytes after IEND chunk")
        if pos + 12 > n:
            raise ValueError(f"{label}: truncated PNG chunk header at offset {pos}")
        length = struct.unpack(">I", data[pos : pos + 4])[0]
        ctype = data[pos + 4 : pos + 8]
        if _PNG_CHUNK_TYPE_RE.fullmatch(ctype) is None:
            raise ValueError(f"{label}: invalid PNG chunk type {ctype!r}")
        if length > 0x7FFFFFFF:
            raise ValueError(f"{label}: chunk length exceeds PNG 31-bit limit")
        payload_start = pos + 8
        payload_end = payload_start + length
        crc_end = payload_end + 4
        if crc_end > n:
            raise ValueError(f"{label}: truncated PNG chunk payload for {ctype!r}")

        payload = data[payload_start:payload_end]
        expected_crc = struct.unpack(">I", data[payload_end:crc_end])[0]
        actual_crc = zlib.crc32(ctype)
        actual_crc = zlib.crc32(payload, actual_crc) & 0xFFFFFFFF
        if actual_crc != expected_crc:
            raise ValueError(f"{label}: CRC mismatch in chunk {ctype!r}")

        is_critical = (ctype[0] & 0x20) == 0
        if is_critical and ctype not in _PNG_CRITICAL_KNOWN:
            raise ValueError(f"{label}: unknown critical PNG chunk {ctype!r}")

        if chunk_idx == 0:
            if ctype != b"IHDR":
                raise ValueError(f"{label}: first PNG chunk must be IHDR, got {ctype!r}")
        elif ctype == b"IHDR":
            raise ValueError(f"{label}: duplicate IHDR chunk")

        if ctype == b"IHDR":
            if length != 13:
                raise ValueError(f"{label}: IHDR length must be 13, got {length}")
            width, height, bit_depth, color_type, comp, flt, interlace = struct.unpack(">IIBBBBB", payload)
            if width == 0 or height == 0 or width > 0x7FFFFFFF or height > 0x7FFFFFFF:
                raise ValueError(f"{label}: invalid IHDR dimensions ({width}, {height})")
            if width * height > max_pixels:
                raise ValueError(f"{label}: image pixel count exceeds max_pixels={max_pixels}")
            if color_type not in _PNG_VALID_BIT_DEPTHS:
                raise ValueError(f"{label}: invalid PNG color_type {color_type}")
            if bit_depth not in _PNG_VALID_BIT_DEPTHS[color_type]:
                raise ValueError(f"{label}: invalid bit_depth {bit_depth} for color_type {color_type}")
            if comp != 0 or flt != 0 or interlace not in (0, 1):
                raise ValueError(f"{label}: invalid IHDR compression/filter/interlace")
            if expected_size is not None and (width, height) != expected_size:
                raise ValueError(
                    f"{label}: PNG dimensions {(width, height)} != expected {expected_size}"
                )
            seen_ihdr = True

        elif ctype == b"PLTE":
            if seen_plte:
                raise ValueError(f"{label}: duplicate PLTE chunk")
            if seen_idat:
                raise ValueError(f"{label}: PLTE must precede IDAT")
            if seen_trns:
                raise ValueError(f"{label}: tRNS must follow PLTE whenever PLTE is present")
            if color_type in (0, 4):
                raise ValueError(f"{label}: PLTE forbidden for color_type {color_type}")
            if length == 0 or length % 3 != 0 or length > 768:
                raise ValueError(f"{label}: invalid PLTE length {length}")
            palette_entries = length // 3
            if color_type == 3 and palette_entries > (1 << bit_depth):
                raise ValueError(
                    f"{label}: PLTE has {palette_entries} entries exceeding 2^{bit_depth}"
                )
            seen_plte = True

        elif ctype == b"tRNS":
            if seen_trns:
                raise ValueError(f"{label}: duplicate tRNS chunk")
            if seen_idat:
                raise ValueError(f"{label}: tRNS must precede IDAT")
            if color_type in (4, 6):
                raise ValueError(f"{label}: tRNS forbidden for color_type {color_type}")
            if color_type == 0:
                if length != 2:
                    raise ValueError(f"{label}: tRNS for color_type 0 must have length 2, got {length}")
                gray_val = struct.unpack(">H", payload)[0]
                if gray_val >= (1 << bit_depth):
                    raise ValueError(
                        f"{label}: tRNS gray sample {gray_val} >= 2^{bit_depth}"
                    )
            elif color_type == 2:
                if length != 6:
                    raise ValueError(f"{label}: tRNS for color_type 2 must have length 6, got {length}")
                r_s, g_s, b_s = struct.unpack(">HHH", payload)
                limit = 1 << bit_depth
                if r_s >= limit or g_s >= limit or b_s >= limit:
                    raise ValueError(
                        f"{label}: tRNS RGB sample ({r_s}, {g_s}, {b_s}) >= 2^{bit_depth}"
                    )
            elif color_type == 3:
                if not seen_plte:
                    raise ValueError(f"{label}: tRNS for color_type 3 must follow PLTE")
                if length == 0 or length > palette_entries:
                    raise ValueError(
                        f"{label}: tRNS length {length} outside 1..{palette_entries}"
                    )
            seen_trns = True

        elif ctype == b"IDAT":
            if ended_idat:
                raise ValueError(f"{label}: non-contiguous IDAT chunks rejected")
            seen_idat = True
            idat_parts.append(payload)

        elif ctype == b"IEND":
            if length != 0:
                raise ValueError(f"{label}: IEND must have length 0, got {length}")
            seen_iend = True

        else:
            if seen_idat:
                ended_idat = True

        if seen_idat and ctype not in (b"IDAT", b"IEND"):
            ended_idat = True

        pos = crc_end
        chunk_idx += 1

    if not seen_ihdr or not seen_idat or not seen_iend:
        raise ValueError(f"{label}: missing required IHDR/IDAT/IEND chunk")
    if color_type == 3 and not seen_plte:
        raise ValueError(f"{label}: indexed PNG missing required PLTE chunk")

    bits_per_pixel = _PNG_SAMPLES_PER_PIXEL[color_type] * bit_depth
    if interlace == 0:
        pass_dims = [(width, height)]
    else:
        pass_dims = _adam7_pass_dims(width, height)
    expected_raw_len = sum(ph * (((pw * bits_per_pixel + 7) // 8) + 1) for pw, ph in pass_dims)

    zstream = b"".join(idat_parts)
    decomp = zlib.decompressobj()
    try:
        raw_scanlines = decomp.decompress(zstream, expected_raw_len + 1)
        tail = decomp.flush()
    except zlib.error as exc:
        raise ValueError(f"{label}: zlib decompression failed: {exc}") from exc
    if decomp.unconsumed_tail:
        raise ValueError(f"{label}: zlib stream exceeds expected uncompressed size")
    if decomp.unused_data:
        raise ValueError(f"{label}: trailing unused data after zlib stream")
    if not decomp.eof:
        raise ValueError(f"{label}: truncated zlib stream (EOF not reached)")
    raw_scanlines += tail
    if len(raw_scanlines) != expected_raw_len:
        raise ValueError(
            f"{label}: decompressed scanlines length {len(raw_scanlines)} != expected {expected_raw_len}"
        )

    offset = 0
    for pw, ph in pass_dims:
        plen = ph * (((pw * bits_per_pixel + 7) // 8) + 1)
        unfiltered = _unfilter_scanlines(raw_scanlines[offset : offset + plen], pw, ph, bits_per_pixel)
        if color_type == 3:
            _check_palette_indices(unfiltered, pw, ph, bit_depth, palette_entries)
        offset += plen

    return {
        "width": width,
        "height": height,
        "bit_depth": bit_depth,
        "color_type": color_type,
        "interlace": interlace,
        "palette_entries": palette_entries,
        "size_bytes": len(data),
    }


def validate_png_pillow(
    data: bytes,
    label: str = "png",
    *,
    expected_size: tuple[int, int] | None = None,
    require_pillow: bool = True,
) -> dict[str, Any] | None:
    """Validate PNG bytes via Pillow verify() + load() + palette bounds."""
    require_bytes(data, "data")
    require_str(label, "label")
    require_bool(require_pillow, "require_pillow")
    if expected_size is not None:
        if type(expected_size) is not tuple or len(expected_size) != 2:
            raise ValueError(f"{label}: expected_size must be a 2-tuple of exact ints")
        require_int(expected_size[0], "expected_size[0]", lo=1)
        require_int(expected_size[1], "expected_size[1]", lo=1)

    try:
        from PIL import Image
    except ImportError as exc:
        if not require_pillow:
            return None
        raise ValueError(f"{label}: Pillow is required for PNG verification: {exc}") from exc

    try:
        with Image.open(io.BytesIO(data)) as im_verify:
            require(im_verify.format == "PNG", f"{label}: Pillow format {im_verify.format!r} != 'PNG'")
            im_verify.verify()
        with Image.open(io.BytesIO(data)) as im_load:
            require(im_load.format == "PNG", f"{label}: Pillow load format != 'PNG'")
            im_load.load()
            size = im_load.size
            mode = im_load.mode
            if expected_size is not None and size != expected_size:
                raise ValueError(f"{label}: Pillow size {size} != expected {expected_size}")
            if mode == "P":
                pal = im_load.getpalette()
                if pal is None or len(pal) == 0 or len(pal) % 3 != 0:
                    raise ValueError(f"{label}: Pillow palette missing or invalid")
                entries = len(pal) // 3
                lo_px, hi_px = im_load.getextrema()
                if hi_px >= entries:
                    raise ValueError(f"{label}: Pillow pixel index {hi_px} >= palette entries {entries}")
    except ValueError:
        raise
    except Exception as exc:
        raise ValueError(f"{label}: Pillow PNG validation failed: {exc}") from exc

    return {"size": size, "mode": mode}


def validate_png_full(
    data: bytes,
    label: str = "png",
    *,
    expected_size: tuple[int, int] | None = None,
    max_bytes: int | None = None,
    max_pixels: int = 32_000_000,
    require_pillow: bool | None = None,
) -> dict[str, Any]:
    if require_pillow is None:
        use_req = not bool(sys.flags.no_site)
    else:
        require_bool(require_pillow, "require_pillow")
        use_req = require_pillow
    info = validate_png_bytes(
        data,
        label=label,
        expected_size=expected_size,
        max_bytes=max_bytes,
        max_pixels=max_pixels,
    )
    pil_info = validate_png_pillow(
        data, label=label, expected_size=expected_size, require_pillow=use_req
    )
    if pil_info is not None:
        if pil_info["size"] != (info["width"], info["height"]):
            raise ValueError(f"{label}: Pillow size mismatch against IHDR")
        info["pillow_mode"] = pil_info["mode"]
    else:
        info["pillow_mode"] = None
    return info


# ---------------------------------------------------------------------------
# Strict .git validation
# ---------------------------------------------------------------------------

def _validate_git_ref_name(ref: str) -> str:
    require_str(ref, "ref", non_empty=True)
    validate_clean_text(ref, label="git_ref", allow_newlines=False, allow_tabs=False)
    if not ref.startswith("refs/"):
        raise ValueError(f"Git ref must start with 'refs/': {ref!r}")
    if ref.endswith("/") or ref.endswith(".") or ref.endswith(".lock"):
        raise ValueError(f"Invalid Git ref ending: {ref!r}")
    if "//" in ref or ".." in ref or "@{" in ref or "\\" in ref:
        raise ValueError(f"Forbidden Git ref sequence in {ref!r}")
    for bad in (" ", "~", "^", ":", "?", "*", "["):
        if bad in ref:
            raise ValueError(f"Forbidden character {bad!r} in Git ref {ref!r}")
    parts = ref.split("/")
    if len(parts) < 3:
        raise ValueError(f"Git ref too shallow: {ref!r}")
    for comp in parts:
        if not comp or comp.startswith(".") or comp.endswith(".") or comp.endswith(".lock"):
            raise ValueError(f"Invalid Git ref component {comp!r} in {ref!r}")
    return ref


def _check_not_code_file(name: str, context: str) -> None:
    low = name.lower()
    if low.endswith(".py") or low.endswith(".lean"):
        raise ValueError(f"Forbidden source file inside .git ({context}): {name!r}")


def _scan_dir_entries(dir_path: Path, context: str) -> list[os.DirEntry[str]]:
    try:
        entries = list(os.scandir(os.fspath(dir_path)))
    except OSError as exc:
        raise ValueError(f"Unreadable directory {context}: {exc}") from exc
    entries.sort(key=lambda e: e.name)
    return entries


def _validate_git_loose_ref_file(ref_path: Path, ref_name: str) -> None:
    _validate_git_ref_name(ref_name)
    raw = read_regular_file_bytes(ref_path, max_bytes=4096)
    lines = split_lf_lines(
        decode_utf8_lf_only(raw, label=ref_name, allow_tabs=False),
        require_trailing_lf=True,
        label=ref_name,
    )
    if len(lines) != 1:
        raise ValueError(f"Git ref {ref_name} must be a single line")
    val = lines[0]
    if _HEX40_RE.fullmatch(val) is not None:
        return
    m_sym = _SYMREF_RE.fullmatch(val)
    if m_sym is not None:
        _validate_git_ref_name(m_sym.group(1))
        return
    raise ValueError(f"Invalid Git ref target in {ref_name}: {val!r}")


def _walk_git_refs(refs_dir: Path, prefix: str) -> int:
    count = 0
    for entry in _scan_dir_entries(refs_dir, prefix):
        name = entry.name
        _check_not_code_file(name, prefix)
        rel = f"{prefix}/{name}"
        st = os.lstat(entry.path)
        if stat.S_ISLNK(st.st_mode):
            raise ValueError(f"Symlink rejected in .git: {rel}")
        if stat.S_ISDIR(st.st_mode):
            if name.startswith(".") or name.endswith(".") or name.endswith(".lock"):
                raise ValueError(f"Invalid .git/refs subdirectory name: {rel}")
            count += _walk_git_refs(Path(entry.path), rel)
        elif stat.S_ISREG(st.st_mode):
            _validate_git_loose_ref_file(Path(entry.path), rel)
            count += 1
        else:
            raise ValueError(f"Non-regular file rejected in .git/refs: {rel}")
    return count


def _walk_git_logs_dir(logs_dir: Path, prefix: str) -> int:
    count = 0
    for entry in _scan_dir_entries(logs_dir, prefix):
        name = entry.name
        _check_not_code_file(name, prefix)
        rel = f"{prefix}/{name}"
        st = os.lstat(entry.path)
        if stat.S_ISLNK(st.st_mode):
            raise ValueError(f"Symlink rejected in .git/logs: {rel}")
        if stat.S_ISDIR(st.st_mode):
            count += _walk_git_logs_dir(Path(entry.path), rel)
        elif stat.S_ISREG(st.st_mode):
            if rel.startswith("logs/refs/"):
                _validate_git_ref_name(rel[len("logs/") :])
            elif rel != "logs/HEAD":
                raise ValueError(f"Unexpected file in .git/logs: {rel}")
            count += 1
        else:
            raise ValueError(f"Non-regular file rejected in .git/logs: {rel}")
    return count


def validate_git_dir(git_dir: Path) -> dict[str, int]:
    """Fail-closed validation of .git metadata, objects, refs, and top-level allowlist."""
    if not isinstance(git_dir, Path):
        raise ValueError("git_dir must be Path")
    try:
        st_git = os.lstat(os.fspath(git_dir))
    except OSError as exc:
        raise ValueError(f"Cannot lstat .git: {exc}") from exc
    if stat.S_ISLNK(st_git.st_mode) or not stat.S_ISDIR(st_git.st_mode):
        raise ValueError(".git must be a real directory (not symlink or file)")

    top_entries = _scan_dir_entries(git_dir, ".git")
    top_names: set[str] = set()
    for entry in top_entries:
        name = entry.name
        _check_not_code_file(name, ".git")
        st = os.lstat(entry.path)
        if stat.S_ISLNK(st.st_mode):
            raise ValueError(f"Symlink rejected in .git: {name}")
        if name in _GIT_TOP_REQUIRED_FILES or name in _GIT_TOP_OPTIONAL_FILES:
            if not stat.S_ISREG(st.st_mode):
                raise ValueError(f".git/{name} must be a regular file")
        elif name in _GIT_TOP_REQUIRED_DIRS or name in _GIT_TOP_OPTIONAL_DIRS:
            if not stat.S_ISDIR(st.st_mode):
                raise ValueError(f".git/{name} must be a directory")
        else:
            raise ValueError(f"Disallowed top-level .git entry: {name!r}")
        top_names.add(name)

    for req in _GIT_TOP_REQUIRED_FILES | _GIT_TOP_REQUIRED_DIRS:
        if req not in top_names:
            raise ValueError(f"Missing required .git entry: {req}")

    # Validate .git/HEAD
    head_raw = read_regular_file_bytes(git_dir / "HEAD", max_bytes=4096)
    head_lines = split_lf_lines(
        decode_utf8_lf_only(head_raw, label=".git/HEAD", allow_tabs=False),
        require_trailing_lf=True,
        label=".git/HEAD",
    )
    if len(head_lines) != 1:
        raise ValueError(".git/HEAD must contain exactly one line")
    head_val = head_lines[0]
    if _HEX40_RE.fullmatch(head_val) is None:
        m_head = _SYMREF_RE.fullmatch(head_val)
        if m_head is None:
            raise ValueError(f"Invalid .git/HEAD content: {head_val!r}")
        _validate_git_ref_name(m_head.group(1))

    # Validate .git/config has [core]
    cfg_raw = read_regular_file_bytes(git_dir / "config", max_bytes=1024 * 1024)
    cfg_lines = split_lf_lines(
        decode_utf8_lf_only(cfg_raw, label=".git/config", allow_tabs=True),
        require_trailing_lf=False,
        allow_tabs=True,
        label=".git/config",
    )
    has_core = any(line.strip() == "[core]" for line in cfg_lines)
    require(has_core, ".git/config missing [core] section")

    # Validate .git/objects
    objects_dir = git_dir / "objects"
    loose_objects = 0
    pack_files = 0
    for entry in _scan_dir_entries(objects_dir, ".git/objects"):
        name = entry.name
        _check_not_code_file(name, ".git/objects")
        st = os.lstat(entry.path)
        if stat.S_ISLNK(st.st_mode) or not stat.S_ISDIR(st.st_mode):
            raise ValueError(f"Unexpected non-directory in .git/objects: {name!r}")
        if name == "info":
            for info_e in _scan_dir_entries(Path(entry.path), ".git/objects/info"):
                iname = info_e.name
                _check_not_code_file(iname, ".git/objects/info")
                ist = os.lstat(info_e.path)
                if stat.S_ISLNK(ist.st_mode):
                    raise ValueError(f"Symlink rejected in .git/objects/info: {iname}")
                if iname in _GIT_OBJECTS_INFO_FILES:
                    if not stat.S_ISREG(ist.st_mode):
                        raise ValueError(f".git/objects/info/{iname} must be a regular file")
                elif iname in _GIT_OBJECTS_INFO_DIRS:
                    if not stat.S_ISDIR(ist.st_mode):
                        raise ValueError(f".git/objects/info/{iname} must be a directory")
                    for cg_e in _scan_dir_entries(Path(info_e.path), ".git/objects/info/commit-graphs"):
                        _check_not_code_file(cg_e.name, ".git/objects/info/commit-graphs")
                        cg_st = os.lstat(cg_e.path)
                        if stat.S_ISLNK(cg_st.st_mode) or not stat.S_ISREG(cg_st.st_mode):
                            raise ValueError(f"Invalid entry in commit-graphs: {cg_e.name}")
                        if _COMMIT_GRAPH_FILE_RE.fullmatch(cg_e.name) is None:
                            raise ValueError(f"Disallowed file in commit-graphs: {cg_e.name}")
                else:
                    raise ValueError(f"Disallowed entry in .git/objects/info: {iname!r}")
        elif name == "pack":
            for pack_e in _scan_dir_entries(Path(entry.path), ".git/objects/pack"):
                pname = pack_e.name
                _check_not_code_file(pname, ".git/objects/pack")
                pst = os.lstat(pack_e.path)
                if stat.S_ISLNK(pst.st_mode) or not stat.S_ISREG(pst.st_mode):
                    raise ValueError(f"Invalid entry in .git/objects/pack: {pname}")
                if _PACK_FILE_RE.fullmatch(pname) is None:
                    raise ValueError(f"Disallowed file in .git/objects/pack: {pname!r}")
                pack_files += 1
        elif _HEX2_RE.fullmatch(name) is not None:
            for obj_e in _scan_dir_entries(Path(entry.path), f".git/objects/{name}"):
                oname = obj_e.name
                _check_not_code_file(oname, f".git/objects/{name}")
                ost = os.lstat(obj_e.path)
                if stat.S_ISLNK(ost.st_mode) or not stat.S_ISREG(ost.st_mode):
                    raise ValueError(f"Invalid entry in .git/objects/{name}: {oname}")
                if _HEX38_RE.fullmatch(oname) is None:
                    raise ValueError(f"Invalid loose object name .git/objects/{name}/{oname}")
                loose_objects += 1
        else:
            raise ValueError(f"Disallowed entry in .git/objects: {name!r}")

    # Validate .git/refs
    loose_refs = _walk_git_refs(git_dir / "refs", "refs")

    # Validate optional .git subdirs (hooks, info, logs, branches)
    if "info" in top_names:
        for e in _scan_dir_entries(git_dir / "info", ".git/info"):
            _check_not_code_file(e.name, ".git/info")
            st = os.lstat(e.path)
            if stat.S_ISLNK(st.st_mode) or not stat.S_ISREG(st.st_mode):
                raise ValueError(f"Invalid entry in .git/info: {e.name}")
            if e.name not in _GIT_INFO_FILES:
                raise ValueError(f"Disallowed file in .git/info: {e.name!r}")

    if "hooks" in top_names:
        for e in _scan_dir_entries(git_dir / "hooks", ".git/hooks"):
            _check_not_code_file(e.name, ".git/hooks")
            st = os.lstat(e.path)
            if stat.S_ISLNK(st.st_mode) or not stat.S_ISREG(st.st_mode):
                raise ValueError(f"Invalid entry in .git/hooks: {e.name}")

    if "branches" in top_names:
        for e in _scan_dir_entries(git_dir / "branches", ".git/branches"):
            _check_not_code_file(e.name, ".git/branches")
            st = os.lstat(e.path)
            if stat.S_ISLNK(st.st_mode) or not stat.S_ISREG(st.st_mode):
                raise ValueError(f"Invalid entry in .git/branches: {e.name}")

    if "logs" in top_names:
        _walk_git_logs_dir(git_dir / "logs", "logs")

    return {
        "loose_refs": loose_refs,
        "loose_objects": loose_objects,
        "pack_files": pack_files,
    }


# ---------------------------------------------------------------------------
# Release integrity: immutable pins, SHA256SUMS, and zero-exclusion repo walk
# ---------------------------------------------------------------------------

def validate_immutable_pins(
    repo_root: Path,
    *,
    bytes_cache: dict[Path, bytes] | None = None,
) -> int:
    if not isinstance(repo_root, Path):
        raise ValueError("repo_root must be Path")
    for rel, expected_digest in sorted(IMMUTABLE_RELEASE_SHA256.items()):
        data = read_regular_file_bytes(repo_root / rel, bytes_cache=bytes_cache)
        actual_digest = sha256_hex(data)
        if actual_digest != expected_digest:
            raise ValueError(
                f"Immutable release file digest mismatch for {rel}: "
                f"got {actual_digest}, expected {expected_digest}"
            )
    return len(IMMUTABLE_RELEASE_SHA256)


def validate_sha256sums(
    repo_root: Path,
    *,
    bytes_cache: dict[Path, bytes] | None = None,
) -> int:
    if not isinstance(repo_root, Path):
        raise ValueError("repo_root must be Path")
    raw = read_regular_file_bytes(repo_root / "SHA256SUMS", bytes_cache=bytes_cache)
    text = decode_utf8_lf_only(raw, label="SHA256SUMS", allow_tabs=False)
    lines = split_lf_lines(text, require_trailing_lf=True, label="SHA256SUMS")
    require(len(lines) > 0, "SHA256SUMS must not be empty")

    entries: list[tuple[str, str]] = []
    seen_paths: set[str] = set()
    for idx, line in enumerate(lines, start=1):
        m = _SHA256SUM_LINE_RE.fullmatch(line)
        if m is None:
            raise ValueError(f"SHA256SUMS line {idx} malformed: {line!r}")
        digest, rel = m.group(1), m.group(2)
        if rel.startswith("/") or rel.startswith("./") or "\\" in rel or ".." in rel.split("/"):
            raise ValueError(f"SHA256SUMS line {idx} invalid relative path: {rel!r}")
        if rel == "SHA256SUMS":
            raise ValueError("SHA256SUMS must not list itself")
        if rel in seen_paths:
            raise ValueError(f"SHA256SUMS duplicate path: {rel!r}")
        seen_paths.add(rel)
        entries.append((rel, digest))

    paths_in_order = [rel for rel, _ in entries]
    if paths_in_order != sorted(paths_in_order):
        raise ValueError("SHA256SUMS entries are not strictly sorted by path")

    if tuple(paths_in_order) != EXPECTED_SHA256SUMS_PATHS:
        missing = sorted(set(EXPECTED_SHA256SUMS_PATHS) - seen_paths)
        extra = sorted(seen_paths - set(EXPECTED_SHA256SUMS_PATHS))
        raise ValueError(f"SHA256SUMS path set mismatch: missing={missing}, extra={extra}")

    for rel, expected_digest in entries:
        data = read_regular_file_bytes(repo_root / rel, bytes_cache=bytes_cache)
        actual_digest = sha256_hex(data)
        if actual_digest != expected_digest:
            raise ValueError(
                f"SHA256SUMS digest mismatch for {rel}: got {actual_digest}, expected {expected_digest}"
            )
    return len(entries)


def validate_repo_inventory(repo_root: Path, *, require_git: bool = False) -> dict[str, Any]:
    """
    Fail-closed zero-exclusion recursive repository inventory scan.
    Walks everything beneath repo_root with followlinks=False and onerror raising ValueError.
    """
    if not isinstance(repo_root, Path):
        raise ValueError("repo_root must be Path")
    require_bool(require_git, "require_git")
    resolved_root = resolve_safe_path(os.fspath(repo_root), must_exist=True, expect_dir=True)

    found_files: set[str] = set()
    found_dirs: set[str] = set()
    has_git = False

    def _on_walk_error(exc: OSError) -> None:
        raise ValueError(f"Unreadable repository path during inventory scan: {exc}") from exc

    for dirpath, dirnames, filenames in os.walk(
        os.fspath(resolved_root), topdown=True, onerror=_on_walk_error, followlinks=False
    ):
        cur_dir = Path(dirpath)
        rel_dir = cur_dir.relative_to(resolved_root)
        rel_dir_posix = "" if rel_dir == Path(".") else rel_dir.as_posix()

        # Check every directory entry via lstat (no symlink directories allowed)
        kept_dirs: list[str] = []
        for dname in sorted(dirnames):
            dpath = cur_dir / dname
            st = os.lstat(os.fspath(dpath))
            if stat.S_ISLNK(st.st_mode):
                raise ValueError(f"Symlink directory rejected in repo: {(rel_dir / dname).as_posix()}")
            if not stat.S_ISDIR(st.st_mode):
                raise ValueError(f"Non-directory entry in dirnames: {(rel_dir / dname).as_posix()}")
            rel_sub = dname if rel_dir_posix == "" else f"{rel_dir_posix}/{dname}"
            if rel_sub == ".git":
                has_git = True
                # Handled by strict validate_git_dir; do not add to tracked repo dirs
                continue
            found_dirs.add(rel_sub)
            kept_dirs.append(dname)
        dirnames[:] = kept_dirs

        for fname in sorted(filenames):
            fpath = cur_dir / fname
            st = os.lstat(os.fspath(fpath))
            rel_file = fname if rel_dir_posix == "" else f"{rel_dir_posix}/{fname}"
            if stat.S_ISLNK(st.st_mode):
                raise ValueError(f"Symlink file rejected in repo: {rel_file}")
            if rel_file == ".git":
                raise ValueError(".git must be a real directory, not a file")
            if not stat.S_ISREG(st.st_mode):
                raise ValueError(f"Non-regular file rejected in repo: {rel_file}")
            found_files.add(rel_file)

    if found_dirs != EXPECTED_REPO_DIRS:
        missing_d = sorted(EXPECTED_REPO_DIRS - found_dirs)
        extra_d = sorted(found_dirs - EXPECTED_REPO_DIRS)
        raise ValueError(f"Repository directory inventory mismatch: missing={missing_d}, extra={extra_d}")

    if found_files != EXPECTED_REPO_FILES:
        missing_f = sorted(EXPECTED_REPO_FILES - found_files)
        extra_f = sorted(found_files - EXPECTED_REPO_FILES)
        raise ValueError(f"Repository file inventory mismatch: missing={missing_f}, extra={extra_f}")

    git_stats: dict[str, int] | None = None
    if has_git:
        git_stats = validate_git_dir(resolved_root / ".git")
    elif require_git:
        raise ValueError("Missing required .git directory")

    return {
        "files": len(found_files),
        "dirs": len(found_dirs),
        "has_git": has_git,
        "git_stats": git_stats,
    }


def run_release_integrity_checks(
    repo_root: Path,
    *,
    bytes_cache: dict[Path, bytes] | None = None,
) -> dict[str, Any]:
    """Run all release integrity checks reusing bytes_cache."""
    if not isinstance(repo_root, Path):
        raise ValueError("repo_root must be Path")
    cache = bytes_cache if bytes_cache is not None else {}

    zenodo = validate_zenodo_json(repo_root, expected_version=EXPECTED_RELEASE_VERSION, bytes_cache=cache)

    png_results: dict[str, dict[str, Any]] = {}
    for fig_name in sorted(CANONICAL_FIGURE_SHA256):
        rel = f"figures/{fig_name}"
        raw = read_regular_file_bytes(repo_root / rel, bytes_cache=cache)
        png_results[rel] = validate_png_full(
            raw,
            label=rel,
            expected_size=EXPECTED_FIGURE_SIZE,
            max_bytes=MAX_FIGURE_BYTES,
        )

    pinned_count = validate_immutable_pins(repo_root, bytes_cache=cache)
    sums_count = validate_sha256sums(repo_root, bytes_cache=cache)
    inv = validate_repo_inventory(repo_root, require_git=False)

    return {
        "zenodo_version": zenodo["version"],
        "pngs": png_results,
        "pinned_count": pinned_count,
        "sha256sums_count": sums_count,
        "inventory": inv,
    }


# ---------------------------------------------------------------------------
# Pre-preflight dir_fd ancestor binding & atomic publishing for figures
# ---------------------------------------------------------------------------

def collect_protected_inodes(repo_root: Path) -> set[tuple[int, int]]:
    """Collect (st_dev, st_ino) for repo_root and all files/dirs beneath it (including .git)."""
    resolved = resolve_safe_path(os.fspath(repo_root), must_exist=True, expect_dir=True)
    inodes: set[tuple[int, int]] = set()
    st_root = os.lstat(os.fspath(resolved))
    inodes.add((st_root.st_dev, st_root.st_ino))

    def _on_err(exc: OSError) -> None:
        raise ValueError(f"Unreadable path while collecting protected inodes: {exc}") from exc

    for dirpath, dirnames, filenames in os.walk(
        os.fspath(resolved), topdown=True, onerror=_on_err, followlinks=False
    ):
        for name in dirnames:
            st = os.lstat(os.path.join(dirpath, name))
            inodes.add((st.st_dev, st.st_ino))
        for name in filenames:
            st = os.lstat(os.path.join(dirpath, name))
            inodes.add((st.st_dev, st.st_ino))
    return inodes


def _open_dir_fd_nofollow(dir_path: Path) -> tuple[int, tuple[int, int]]:
    flags = os.O_RDONLY | getattr(os, "O_DIRECTORY", 0)
    if hasattr(os, "O_NOFOLLOW"):
        flags |= os.O_NOFOLLOW
    if hasattr(os, "O_CLOEXEC"):
        flags |= os.O_CLOEXEC
    fd = os.open(os.fspath(dir_path), flags)
    try:
        st = os.fstat(fd)
        if not stat.S_ISDIR(st.st_mode):
            raise ValueError(f"Bound descriptor is not a directory: {dir_path}")
        return fd, (st.st_dev, st.st_ino)
    except Exception:
        os.close(fd)
        raise


def _check_no_git_components(path: Path, raw_input: str) -> None:
    for comp in path.parts:
        if comp in ("/", ""):
            continue
        if _is_git_component(comp):
            raise ValueError(f"Writing into or targeting .git path is forbidden: {raw_input!r}")
    # Also scan raw input components before any normalization
    for comp in raw_input.split("/"):
        if comp and _is_git_component(comp):
            raise ValueError(f"Writing into or targeting .git path is forbidden: {raw_input!r}")


def _is_path_inside_dir(candidate: Path, container: Path) -> bool:
    """Check containment via both NFC+casefold lexical prefix and ancestor (st_dev, st_ino) samefile."""
    cand_norm = tuple(unicodedata.normalize("NFC", p).casefold() for p in candidate.parts)
    cont_norm = tuple(unicodedata.normalize("NFC", p).casefold() for p in container.parts)
    if len(cand_norm) >= len(cont_norm) and cand_norm[: len(cont_norm)] == cont_norm:
        return True

    st_cont = os.lstat(os.fspath(container))
    cont_id = (st_cont.st_dev, st_cont.st_ino)
    probe = candidate
    while True:
        try:
            st_p = os.lstat(os.fspath(probe))
            if (st_p.st_dev, st_p.st_ino) == cont_id:
                return True
        except FileNotFoundError:
            pass
        if probe == probe.parent:
            break
        probe = probe.parent
    return False


def _match_canonical_figure(
    parent_dir: Path,
    tail_name: str,
    repo_root: Path,
) -> str | None:
    """
    If (parent_dir / tail_name) targets a canonical figure inside repo_root/figures/
    (including mixed-case or NFD Unicode aliases), return the exact canonical filename.
    """
    figures_dir = repo_root / "figures"
    st_fig = os.lstat(os.fspath(figures_dir))
    st_par = os.lstat(os.fspath(parent_dir))
    if (st_par.st_dev, st_par.st_ino) != (st_fig.st_dev, st_fig.st_ino):
        return None
    tail_key = unicodedata.normalize("NFC", tail_name).casefold()
    for canon_name in CANONICAL_FIGURE_SHA256:
        if tail_key == unicodedata.normalize("NFC", canon_name).casefold():
            return canon_name
    return None


def bind_output_dir_fd(
    raw_dir_path: str,
    *,
    base_dir: Path | None = None,
    allow_create: bool = False,
    repo_root: Path | None = None,
) -> tuple[int, Path, tuple[int, int]]:
    """
    Validate and bind an output directory via O_RDONLY | O_DIRECTORY | O_NOFOLLOW.
    Rejects symlinks, .git/.GIT components, non-directories, and creating new
    directories inside repo_root.
    """
    _validate_raw_path_str(raw_dir_path, "output_dir")
    require_bool(allow_create, "allow_create")
    for seg in raw_dir_path.split("/"):
        if seg and _is_git_component(seg):
            raise ValueError(f"Output directory inside or targeting .git is forbidden: {raw_dir_path!r}")

    resolved = resolve_safe_path(
        raw_dir_path,
        base_dir=base_dir,
        must_exist=not allow_create,
        expect_dir=True,
    )
    _check_no_git_components(resolved, raw_dir_path)

    if repo_root is not None:
        resolved_root = resolve_safe_path(os.fspath(repo_root), must_exist=True, expect_dir=True)
        if _is_path_inside_dir(resolved, resolved_root):
            figures_dir = resolved_root / "figures"
            if not os.path.lexists(os.fspath(resolved)):
                raise ValueError(
                    f"Refusing to create directory inside repository: {raw_dir_path!r}. "
                    "Use --output-dir outside the repository."
                )
            st_res = os.lstat(os.fspath(resolved))
            st_fig = os.lstat(os.fspath(figures_dir))
            if (st_res.st_dev, st_res.st_ino) != (st_fig.st_dev, st_fig.st_ino):
                raise ValueError(
                    f"Refusing to target non-figures directory inside repository: {raw_dir_path!r}. "
                    "Use --output-dir outside the repository."
                )

    if not os.path.lexists(os.fspath(resolved)):
        if not allow_create:
            raise ValueError(f"Output directory does not exist: {raw_dir_path!r}")
        # Create missing tail directories one component at a time while checking .git
        missing: list[str] = []
        cur = resolved
        while not os.path.lexists(os.fspath(cur)):
            if _is_git_component(cur.name):
                raise ValueError(f"Refusing to create .git directory: {raw_dir_path!r}")
            missing.append(cur.name)
            cur = cur.parent
        st_anchor = os.lstat(os.fspath(cur))
        if stat.S_ISLNK(st_anchor.st_mode) or not stat.S_ISDIR(st_anchor.st_mode):
            raise ValueError(f"Anchor is not a real directory: {cur}")
        for seg in reversed(missing):
            cur = cur / seg
            os.mkdir(os.fspath(cur), 0o755)

    fd, dev_ino = _open_dir_fd_nofollow(resolved)
    return fd, resolved, dev_ino


def _prepare_publish_slot(
    raw_target_path: str,
    payload: bytes,
    *,
    resolved_root: Path,
    prot_inodes: set[tuple[int, int]],
    base_dir: Path | None = None,
) -> dict[str, Any]:
    _validate_raw_path_str(raw_target_path, "target_path")
    require_bytes(payload, "payload")

    if raw_target_path.endswith("/"):
        raise ValueError(f"Trailing slash rejected on output file path: {raw_target_path!r}")
    raw_segments = raw_target_path.split("/")
    if not raw_segments or raw_segments[-1] in ("", ".", ".."):
        raise ValueError(f"Invalid output file target: {raw_target_path!r}")
    for seg in raw_segments:
        if seg and _is_git_component(seg):
            raise ValueError(f"Output path inside or targeting .git is forbidden: {raw_target_path!r}")

    resolved_target = resolve_safe_path(
        raw_target_path,
        base_dir=base_dir,
        must_exist=False,
        expect_file=True,
    )
    _check_no_git_components(resolved_target, raw_target_path)

    parent_dir = resolved_target.parent
    tail_name = resolved_target.name
    if not tail_name or tail_name in (".", "..") or _is_git_component(tail_name):
        raise ValueError(f"Forbidden output filename: {tail_name!r}")

    dir_fd, parent_id = _open_dir_fd_nofollow(parent_dir)
    try:
        inside_repo = _is_path_inside_dir(resolved_target, resolved_root) or _is_path_inside_dir(
            parent_dir, resolved_root
        )
        final_name = tail_name
        alias_entries: list[str] = []

        if inside_repo:
            canon_name = _match_canonical_figure(parent_dir, tail_name, resolved_root)
            if canon_name is None:
                raise ValueError(
                    f"Refusing to write non-canonical path inside repository: {raw_target_path!r}. "
                    "Use --output-dir or -o outside the repository."
                )
            pinned_sha = CANONICAL_FIGURE_SHA256[canon_name]
            rendered_sha = sha256_hex(payload)
            if rendered_sha != pinned_sha:
                raise ValueError(
                    f"Refusing to overwrite immutable canonical figure figures/{canon_name}: "
                    f"rendered SHA-256 {rendered_sha} != pinned {pinned_sha}. "
                    "Use --output-dir or -o outside the repository to write modified figures."
                )
            final_name = canon_name
            canon_key = unicodedata.normalize("NFC", final_name).casefold()
            for entry in os.listdir(dir_fd):
                if entry == final_name:
                    continue
                if unicodedata.normalize("NFC", entry).casefold() == canon_key:
                    st_al = os.lstat(entry, dir_fd=dir_fd)
                    if stat.S_ISLNK(st_al.st_mode) or not stat.S_ISREG(st_al.st_mode):
                        raise ValueError(f"Non-regular alias entry in figures/: {entry!r}")
                    alias_entries.append(entry)
        else:
            if parent_id in prot_inodes:
                raise ValueError(
                    f"Refusing to write inside protected repository directory: {raw_target_path!r}"
                )
            try:
                st_existing = os.lstat(final_name, dir_fd=dir_fd)
            except FileNotFoundError:
                st_existing = None
            if st_existing is not None:
                if stat.S_ISLNK(st_existing.st_mode) or not stat.S_ISREG(st_existing.st_mode):
                    raise ValueError(f"Refusing to overwrite non-regular target: {raw_target_path!r}")
                if (st_existing.st_dev, st_existing.st_ino) in prot_inodes:
                    raise ValueError(f"Refusing to overwrite protected file inode: {raw_target_path!r}")

        st_parent_now = os.lstat(os.fspath(parent_dir))
        if (st_parent_now.st_dev, st_parent_now.st_ino) != parent_id:
            raise ValueError(f"Parent directory changed during preflight for {raw_target_path!r}")

        try:
            st_check = os.lstat(final_name, dir_fd=dir_fd)
        except FileNotFoundError:
            st_check = None
        if st_check is not None:
            if stat.S_ISLNK(st_check.st_mode) or not stat.S_ISREG(st_check.st_mode):
                raise ValueError(f"Target is not a regular file: {raw_target_path!r}")

        return {
            "raw_target_path": raw_target_path,
            "payload": payload,
            "parent_dir": parent_dir,
            "parent_id": parent_id,
            "dir_fd": dir_fd,
            "final_name": final_name,
            "inside_repo": inside_repo,
            "alias_entries": alias_entries,
        }
    except Exception:
        os.close(dir_fd)
        raise


def publish_batch_safely(
    items: list[tuple[str, bytes]],
    *,
    repo_root: Path,
    protected_inodes: set[tuple[int, int]] | None = None,
    base_dir: Path | None = None,
) -> list[Path]:
    """
    Validate and bind ALL targets in a batch before creating or modifying ANY file.
    Stages every temp file, normalizes APFS/Unicode canonical aliases, commits atomically,
    and rolls back prior entries on any failure.
    """
    if type(items) not in (list, tuple) or not items:
        raise ValueError("items must be a non-empty list of (target_path, payload) pairs")
    if not isinstance(repo_root, Path):
        raise ValueError("repo_root must be Path")

    resolved_root = resolve_safe_path(os.fspath(repo_root), must_exist=True, expect_dir=True)
    prot_inodes = (
        protected_inodes if protected_inodes is not None else collect_protected_inodes(resolved_root)
    )

    slots: list[dict[str, Any]] = []
    seen_targets: set[tuple[tuple[int, int], str]] = set()
    try:
        # Phase 1: Preflight & bind ALL targets before writing a single byte
        for raw_target_path, payload in items:
            slot = _prepare_publish_slot(
                raw_target_path,
                payload,
                resolved_root=resolved_root,
                prot_inodes=prot_inodes,
                base_dir=base_dir,
            )
            key = (slot["parent_id"], unicodedata.normalize("NFC", slot["final_name"]).casefold())
            if key in seen_targets:
                os.close(slot["dir_fd"])
                raise ValueError(f"Duplicate target in batch publication: {raw_target_path!r}")
            seen_targets.add(key)
            slots.append(slot)

        # Phase 2: Stage ALL temp files in bound dir_fds
        tmp_flags = os.O_CREAT | os.O_EXCL | os.O_WRONLY
        if hasattr(os, "O_NOFOLLOW"):
            tmp_flags |= os.O_NOFOLLOW
        if hasattr(os, "O_CLOEXEC"):
            tmp_flags |= os.O_CLOEXEC

        for slot in slots:
            dir_fd = slot["dir_fd"]
            payload = slot["payload"]
            tmp_name = f".tmp_{os.getpid()}_{secrets.token_hex(8)}.png"
            tmp_fd = os.open(tmp_name, tmp_flags, 0o644, dir_fd=dir_fd)
            slot["tmp_name"] = tmp_name
            try:
                view = memoryview(payload)
                written = 0
                while written < len(payload):
                    n_w = os.write(tmp_fd, view[written:])
                    if n_w <= 0:
                        raise ValueError("Short write during atomic publication")
                    written += n_w
                os.fsync(tmp_fd)
            except Exception:
                os.close(tmp_fd)
                raise
            os.close(tmp_fd)

        # Phase 3: Commit swaps with backup-and-rollback + exact APFS/Unicode alias cleanup
        committed: list[dict[str, Any]] = []
        try:
            for slot in slots:
                dir_fd = slot["dir_fd"]
                final_name = slot["final_name"]
                tmp_name = slot["tmp_name"]
                backups: list[tuple[str, str]] = []
                slot["backups"] = backups

                # Move away mismatched-case / Unicode alias entries first so APFS stores exact canonical spelling
                for alias_entry in slot["alias_entries"]:
                    bak_alias = f".bak_{os.getpid()}_{secrets.token_hex(8)}.png"
                    os.replace(alias_entry, bak_alias, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
                    backups.append((alias_entry, bak_alias))

                # If an exact-name regular file already exists, move it to backup for rollback safety
                if final_name in os.listdir(dir_fd):
                    bak_orig = f".bak_{os.getpid()}_{secrets.token_hex(8)}.png"
                    os.replace(final_name, bak_orig, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
                    backups.append((final_name, bak_orig))

                os.replace(tmp_name, final_name, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
                slot["tmp_name"] = None
                slot["committed_new"] = True
                committed.append(slot)

                # Verify exact canonical filename stored on disk with zero remaining aliases
                dir_entries = os.listdir(dir_fd)
                if final_name not in dir_entries:
                    raise ValueError(f"Stored filename mismatch after publish: {final_name!r}")
                if slot["inside_repo"]:
                    canon_key = unicodedata.normalize("NFC", final_name).casefold()
                    leftover = [
                        e
                        for e in dir_entries
                        if e != final_name
                        and unicodedata.normalize("NFC", e).casefold() == canon_key
                    ]
                    if leftover:
                        raise ValueError(f"Residual alias entries in figures/: {leftover!r}")
        except Exception:
            # Roll back any committed slots in reverse order
            for slot in reversed(slots):
                dir_fd = slot["dir_fd"]
                if slot.get("committed_new"):
                    try:
                        os.unlink(slot["final_name"], dir_fd=dir_fd)
                    except OSError:
                        pass
                for orig_name, bak_name in reversed(slot.get("backups", [])):
                    try:
                        os.replace(bak_name, orig_name, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
                    except OSError:
                        pass
            raise

        # Success: remove backup files
        for slot in slots:
            dir_fd = slot["dir_fd"]
            for _, bak_name in slot.get("backups", []):
                try:
                    os.unlink(bak_name, dir_fd=dir_fd)
                except OSError:
                    pass

        return [slot["parent_dir"] / slot["final_name"] for slot in slots]
    finally:
        for slot in slots:
            dir_fd = slot["dir_fd"]
            tmp_name = slot.get("tmp_name")
            if tmp_name is not None:
                try:
                    os.unlink(tmp_name, dir_fd=dir_fd)
                except OSError:
                    pass
            os.close(dir_fd)


def publish_bytes_safely(
    raw_target_path: str,
    payload: bytes,
    *,
    repo_root: Path,
    protected_inodes: set[tuple[int, int]] | None = None,
    base_dir: Path | None = None,
) -> Path:
    """Atomic single-file wrapper around publish_batch_safely."""
    return publish_batch_safely(
        [(raw_target_path, payload)],
        repo_root=repo_root,
        protected_inodes=protected_inodes,
        base_dir=base_dir,
    )[0]
