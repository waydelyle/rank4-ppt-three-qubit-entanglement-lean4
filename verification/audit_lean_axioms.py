#!/usr/bin/env python3
"""
Standalone Lean 4.36.0 Source & Axiom Checker for Rank4PPT.

Performs:
  1. Zero-exclusion recursive .lean file inventory across the entire repository
     (including hidden directories and .git), enforcing exact match to the 9 shipped files.
  2. Comment-, string-, interpolated-string-, raw-string-, and char-literal-aware
     lexical scan for forbidden tokens across all .lean files:
     sorry, sorryAx, admit, axiom, unsafe, extern, implemented_by, native_decide,
     partial, opaque, set_option.
  3. Complete enumeration of all explicit theorem/lemma declarations (547 total:
     440 public + 107 private) and all explicit top-level declarations (748 total:
     547 theorems + 201 defs/abbrevs/structures/class/inductive/instance) across
     the 7 core modules of lean/Rank4PPT/, plus exact 130 directives in AxiomAudit.lean.
  4. Fresh zero-olean kernel verification via `lean -j1 --stdin` concatenating all
     7 core modules in topological order and running `#print axioms` on every
     single theorem and named declaration (verifying only standard Lean axioms:
     propext, Classical.choice, Quot.sound).
  5. Direct check of `lake env lean Rank4PPT/AxiomAudit.lean` when `.lake/build` exists.
"""

from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import os
import re
import stat
import subprocess
import tempfile
from collections import Counter
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
if os.fspath(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, os.fspath(SCRIPT_DIR))

from release_guard import (
    EXPECTED_LEAN_FILES,
    decode_utf8_lf_only,
    read_regular_file_bytes,
    require,
    require_int,
    require_str,
    resolve_safe_path,
    split_lf_lines,
    validate_clean_text,
)

ROOT = SCRIPT_DIR.parent
LEAN_DIR = ROOT / "lean"

MODULES: tuple[str, ...] = (
    "OrderedField",
    "PauliAlgebra",
    "SixDimSection",
    "Separability",
    "ClassificationLMM",
    "UnrestrictedProjectors",
    "CertifiedInstances",
)

EXPECTED_TOTAL_THEOREMS = 547
EXPECTED_PUBLIC_THEOREMS = 440
EXPECTED_PRIVATE_THEOREMS = 107
EXPECTED_TOTAL_DECLS = 748
EXPECTED_AXIOM_AUDIT_DIRECTIVES = 130

ALLOWED_AXIOMS: frozenset[str] = frozenset({"propext", "Classical.choice", "Quot.sound"})

FORBIDDEN_KEYWORDS: frozenset[str] = frozenset(
    {
        "sorry",
        "sorryAx",
        "admit",
        "axiom",
        "unsafe",
        "extern",
        "implemented_by",
        "native_decide",
        "partial",
        "opaque",
        "set_option",
    }
)

_IDENT_TOKEN_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
_GUILLEMET_RE = re.compile(r"«([^»\n]+)»")
_HEX_CHARS = frozenset("0123456789abcdefABCDEF")

_DECL_LINE_RE = re.compile(
    r"\A[ ]*(?:@\[[^\]]*\][ ]*)*(private[ ]+)?(?:noncomputable[ ]+)?"
    r"(theorem|lemma|def|abbrev|structure|class|inductive)[ ]+([A-Za-z_][A-Za-z0-9_']*)(?:\b.*)?\Z"
)
_INST_LINE_RE = re.compile(r"\A[ ]*(?:@\[[^\]]*\][ ]*)*(private[ ]+)?instance(?:\b.*)?\Z")
_IMPORT_LOCAL_RE = re.compile(r"\A[ ]*import[ ]+Rank4PPT(?:\b.*)?\Z")
_AXIOM_DIRECTIVE_RE = re.compile(r"\A#print axioms Rank4PPT\.[A-Za-z_][A-Za-z0-9_']*\Z")
_LEAN_DEP_RE = re.compile(r"\A'([^']+)' depends on axioms:[ ]*\[([^\]]*)\]\Z")
_LEAN_NONE_RE = re.compile(r"\A'([^']+)' does not depend on any axioms\Z")


def _is_lean_ident_part(ch: str) -> bool:
    if not ch:
        return False
    if ch.isalnum() or ch in ("_", "'", "!"):
        return True
    cp = ord(ch)
    return 0x2070 <= cp <= 0x209F or 0x0370 <= cp <= 0x03FF


def _match_char_literal_end(text: str, start: int) -> int | None:
    """Return index right after closing quote if text[start:] is a Lean char literal."""
    require_str(text, "text")
    require_int(start, "start", lo=0)
    n = len(text)
    if start >= n or text[start] != "'":
        return None
    i = start + 1
    if i >= n or text[i] == "\n" or text[i] == "'":
        return None
    if text[i] == "\\":
        i += 1
        if i >= n or text[i] == "\n":
            return None
        esc = text[i]
        if esc == "x":
            if i + 3 < n and text[i + 1] in _HEX_CHARS and text[i + 2] in _HEX_CHARS and text[i + 3] == "'":
                return i + 4
            return None
        if esc == "u":
            if (
                i + 5 < n
                and all(text[k] in _HEX_CHARS for k in range(i + 1, i + 5))
                and text[i + 5] == "'"
            ):
                return i + 6
            return None
        if i + 1 < n and text[i + 1] == "'":
            return i + 2
        return None
    if i + 1 < n and text[i + 1] == "'":
        return i + 2
    return None


def _match_raw_string_hashes(text: str, start: int) -> int | None:
    """If text[start:] starts Lean raw string r#...#\"..., return number of '#' chars."""
    require_str(text, "text")
    require_int(start, "start", lo=0)
    n = len(text)
    if start >= n or text[start] != "r":
        return None
    j = start + 1
    while j < n and text[j] == "#":
        j += 1
    num_hashes = j - (start + 1)
    if num_hashes >= 1 and j < n and text[j] == '"':
        return num_hashes
    return None


def strip_lean_comments_and_strings(text: str) -> str:
    """
    Strip nested /- ... -/ block comments, -- line comments, string literals,
    raw string literals r#\"...\"#, and character literals while preserving line
    count and exposing code inside interpolated string `{...}` blocks.
    """
    require_str(text, "text")
    validate_clean_text(text, label="lean_source", allow_newlines=True, allow_tabs=False)

    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_line_comment = False
    # Stack of active string contexts: ("plain",) or ("interp", brace_depth)
    string_stack: list[list[Any]] = []
    raw_hashes: int | None = None

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue

        if raw_hashes is not None:
            close_seq = '"' + ("#" * raw_hashes)
            if text.startswith(close_seq, i):
                out.append(" " * len(close_seq))
                i += len(close_seq)
                raw_hashes = None
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue

        if string_stack and string_stack[-1][1] == 0:
            # Inside literal body of a plain or interpolated string
            kind = string_stack[-1][0]
            if ch == "\\" and i + 1 < n:
                out.append(" " + ("\n" if nxt == "\n" else " "))
                i += 2
                continue
            if ch == '"':
                string_stack.pop()
                out.append(" ")
                i += 1
                continue
            if kind == "interp" and ch == "{":
                string_stack[-1][1] = 1
                out.append("{")
                i += 1
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        # Normal Lean code (including inside `{...}` of an interpolated string)
        if string_stack and string_stack[-1][1] > 0:
            if ch == "{":
                string_stack[-1][1] += 1
                out.append("{")
                i += 1
                continue
            if ch == "}":
                string_stack[-1][1] -= 1
                out.append("}")
                i += 1
                continue

        if ch == "-" and nxt == "-":
            in_line_comment = True
            out.append("  ")
            i += 2
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue

        prev_ch = text[i - 1] if i > 0 else ""

        # Raw string literal r#"..."#
        if ch == "r" and not _is_lean_ident_part(prev_ch):
            rh = _match_raw_string_hashes(text, i)
            if rh is not None:
                raw_hashes = rh
                prefix_len = 2 + rh
                out.append(" " * prefix_len)
                i += prefix_len
                continue

        # Interpolated string literal s!"..." or m!"..."
        if ch in ("s", "m") and not _is_lean_ident_part(prev_ch) and i + 2 < n and text[i + 1 : i + 3] == '!"':
            string_stack.append(["interp", 0])
            out.append("   ")
            i += 3
            continue

        # Character literal 'a', '\n', '"', '\'' (not identifier prime)
        if ch == "'" and not _is_lean_ident_part(prev_ch):
            char_end = _match_char_literal_end(text, i)
            if char_end is not None:
                out.append(" " * (char_end - i))
                i = char_end
                continue

        if ch == '"':
            string_stack.append(["plain", 0])
            out.append(" ")
            i += 1
            continue

        out.append(ch)
        i += 1

    if block_depth != 0:
        raise ValueError(f"Unclosed Lean block comment (depth={block_depth})")
    if raw_hashes is not None:
        raise ValueError("Unclosed Lean raw string literal")
    if string_stack:
        raise ValueError("Unclosed Lean string literal")
    return "".join(out)


def find_forbidden_tokens_in_source(source: str, rel_label: str) -> list[tuple[str, int, str, str]]:
    require_str(source, "source")
    require_str(rel_label, "rel_label", non_empty=True)
    cleaned = strip_lean_comments_and_strings(source)
    hits: list[tuple[str, int, str, str]] = []
    for lineno, line in enumerate(split_lf_lines(cleaned, label=rel_label), start=1):
        for m in _IDENT_TOKEN_RE.finditer(line):
            tok = m.group(0)
            if tok in FORBIDDEN_KEYWORDS:
                hits.append((rel_label, lineno, tok, line.strip()))
        for gm in _GUILLEMET_RE.finditer(line):
            inner = gm.group(1).strip()
            if inner in FORBIDDEN_KEYWORDS:
                hits.append((rel_label, lineno, inner, line.strip()))
    return hits


def discover_all_lean_files(repo_root: Path) -> tuple[str, ...]:
    """
    Zero-exclusion recursive walk over the ENTIRE repository (including hidden dirs
    and .git) returning all files ending in '.lean' (case-insensitive) and enforcing
    an exact match to EXPECTED_LEAN_FILES.
    """
    if not isinstance(repo_root, Path):
        raise ValueError("repo_root must be Path")
    resolved_root = resolve_safe_path(os.fspath(repo_root), must_exist=True, expect_dir=True)

    found: list[str] = []

    def _on_err(exc: OSError) -> None:
        raise ValueError(f"Unreadable path during .lean inventory walk: {exc}") from exc

    for dirpath, dirnames, filenames in os.walk(
        os.fspath(resolved_root), topdown=True, onerror=_on_err, followlinks=False
    ):
        cur_dir = Path(dirpath)
        rel_dir = cur_dir.relative_to(resolved_root)
        rel_dir_posix = "" if rel_dir == Path(".") else rel_dir.as_posix()

        for dname in sorted(dirnames):
            dpath = cur_dir / dname
            st = os.lstat(os.fspath(dpath))
            if stat.S_ISLNK(st.st_mode):
                rel_d = dname if rel_dir_posix == "" else f"{rel_dir_posix}/{dname}"
                raise ValueError(f"Symlink directory rejected during .lean walk: {rel_d}")

        for fname in sorted(filenames):
            fpath = cur_dir / fname
            rel_f = fname if rel_dir_posix == "" else f"{rel_dir_posix}/{fname}"
            st = os.lstat(os.fspath(fpath))
            if fname.lower().endswith(".lean"):
                if stat.S_ISLNK(st.st_mode) or not stat.S_ISREG(st.st_mode):
                    raise ValueError(f"Non-regular .lean entry rejected: {rel_f}")
                found.append(rel_f)

    found_tuple = tuple(sorted(found))
    if found_tuple != EXPECTED_LEAN_FILES:
        missing = sorted(set(EXPECTED_LEAN_FILES) - set(found_tuple))
        extra = sorted(set(found_tuple) - set(EXPECTED_LEAN_FILES))
        raise ValueError(f"Lean file inventory mismatch: missing={missing}, extra={extra}")
    return found_tuple


def extract_module_info(
    mod: str,
    *,
    repo_root: Path = ROOT,
    bytes_cache: dict[Path, bytes] | None = None,
) -> tuple[str, list[tuple[str, str, bool]]]:
    """
    Return (stripped_import_source, [(kind, name, is_private), ...]) for all explicit
    top-level declarations in `mod`.
    """
    require_str(mod, "mod", non_empty=True)
    require(mod in MODULES, f"Unknown Rank4PPT module: {mod!r}")
    rel = f"lean/Rank4PPT/{mod}.lean"
    raw_bytes = read_regular_file_bytes(repo_root / rel, bytes_cache=bytes_cache)
    raw = decode_utf8_lf_only(raw_bytes, label=rel, allow_tabs=False)
    cleaned = strip_lean_comments_and_strings(raw)

    decls: list[tuple[str, str, bool]] = []
    inst_idx = 0
    for line in split_lf_lines(cleaned, label=rel):
        m = _DECL_LINE_RE.fullmatch(line)
        if m is not None:
            is_priv = bool(m.group(1))
            kind = m.group(2)
            name = m.group(3)
            decls.append((kind, name, is_priv))
            continue
        m_i = _INST_LINE_RE.fullmatch(line)
        if m_i is not None:
            inst_idx += 1
            decls.append(("instance", f"<instance_{mod}_{inst_idx}>", bool(m_i.group(1))))

    lines_out = [
        line for line in split_lf_lines(raw, label=rel) if _IMPORT_LOCAL_RE.fullmatch(line) is None
    ]
    return "\n".join(lines_out), decls


def run_static_lean_audit(
    repo_root: Path = ROOT,
    *,
    bytes_cache: dict[Path, bytes] | None = None,
) -> dict[str, Any]:
    """
    Run full static Lean 4 audit:
      - Zero-exclusion recursive .lean inventory across repo_root.
      - Single-read bytes_cache loading of all 9 .lean files.
      - Comment/string/char-literal-aware forbidden token scan.
      - Exact declaration counts (547 theorems: 440 pub + 107 priv; 748 total decls).
      - Exact 130 directives in lean/Rank4PPT/AxiomAudit.lean.
    """
    if not isinstance(repo_root, Path):
        raise ValueError("repo_root must be Path")
    cache = bytes_cache if bytes_cache is not None else {}

    lean_files = discover_all_lean_files(repo_root)

    all_hits: list[tuple[str, int, str, str]] = []
    for rel in lean_files:
        raw_bytes = read_regular_file_bytes(repo_root / rel, bytes_cache=cache)
        source = decode_utf8_lf_only(raw_bytes, label=rel, allow_tabs=False)
        hits = find_forbidden_tokens_in_source(source, rel)
        all_hits.extend(hits)
    if all_hits:
        first = all_hits[0]
        raise ValueError(
            f"Forbidden Lean token {first[2]!r} at {first[0]}:{first[1]}: {first[3]!r} "
            f"(total hits: {len(all_hits)})"
        )

    by_mod: dict[str, dict[str, int]] = {}
    total_theorems = 0
    total_public = 0
    total_private = 0
    total_explicit = 0

    for mod in MODULES:
        _, decls = extract_module_info(mod, repo_root=repo_root, bytes_cache=cache)
        thms = [(k, n, p) for k, n, p in decls if k in ("theorem", "lemma")]
        other = [(k, n, p) for k, n, p in decls if k not in ("theorem", "lemma")]
        pub_t = sum(1 for _, _, p in thms if not p)
        priv_t = sum(1 for _, _, p in thms if p)
        by_mod[mod] = {
            "theorems": len(thms),
            "public_theorems": pub_t,
            "private_theorems": priv_t,
            "other_decls": len(other),
            "total_decls": len(decls),
        }
        total_theorems += len(thms)
        total_public += pub_t
        total_private += priv_t
        total_explicit += len(decls)

    require(
        total_theorems == EXPECTED_TOTAL_THEOREMS,
        f"Theorem count mismatch: {total_theorems} != {EXPECTED_TOTAL_THEOREMS}",
    )
    require(
        total_public == EXPECTED_PUBLIC_THEOREMS and total_private == EXPECTED_PRIVATE_THEOREMS,
        f"Public/private theorem split mismatch: ({total_public}, {total_private})",
    )
    require(
        total_explicit == EXPECTED_TOTAL_DECLS,
        f"Total declaration count mismatch: {total_explicit} != {EXPECTED_TOTAL_DECLS}",
    )

    audit_rel = "lean/Rank4PPT/AxiomAudit.lean"
    audit_src = decode_utf8_lf_only(
        read_regular_file_bytes(repo_root / audit_rel, bytes_cache=cache),
        label=audit_rel,
        allow_tabs=False,
    )
    audit_cleaned = strip_lean_comments_and_strings(audit_src)
    directives = [
        line.strip()
        for line in split_lf_lines(audit_cleaned, label=audit_rel)
        if _AXIOM_DIRECTIVE_RE.fullmatch(line.strip()) is not None
    ]
    require(
        len(directives) == EXPECTED_AXIOM_AUDIT_DIRECTIVES,
        f"AxiomAudit.lean directive count {len(directives)} != {EXPECTED_AXIOM_AUDIT_DIRECTIVES}",
    )

    return {
        "lean_files": len(lean_files),
        "forbidden_hits": 0,
        "total_theorems": total_theorems,
        "public_theorems": total_public,
        "private_theorems": total_private,
        "total_explicit_decls": total_explicit,
        "axiom_audit_directives": len(directives),
        "by_module": by_mod,
    }


def run_fresh_zero_olean_axiom_audit(
    repo_root: Path = ROOT,
    *,
    bytes_cache: dict[Path, bytes] | None = None,
) -> dict[str, Any]:
    if not isinstance(repo_root, Path):
        raise ValueError("repo_root must be Path")
    lean_dir = repo_root / "lean"
    cache = bytes_cache if bytes_cache is not None else {}

    combined_parts: list[str] = []
    all_theorems: list[tuple[str, str, bool]] = []
    all_named_decls: list[tuple[str, str, str, bool]] = []
    by_mod: dict[str, dict[str, int]] = {}
    total_explicit = 0

    for mod in MODULES:
        src, decls = extract_module_info(mod, repo_root=repo_root, bytes_cache=cache)
        combined_parts.append(f"-- === BEGIN MODULE {mod} ===")
        combined_parts.append("section")
        combined_parts.append(src)
        combined_parts.append("end")
        combined_parts.append(f"-- === END MODULE {mod} ===")

        thms = [(k, n, p) for k, n, p in decls if k in ("theorem", "lemma")]
        other = [(k, n, p) for k, n, p in decls if k not in ("theorem", "lemma")]
        pub_t = sum(1 for _, _, p in thms if not p)
        priv_t = sum(1 for _, _, p in thms if p)
        by_mod[mod] = {
            "theorems": len(thms),
            "public_theorems": pub_t,
            "private_theorems": priv_t,
            "other_decls": len(other),
            "total_decls": len(decls),
        }
        total_explicit += len(decls)
        for _, n, p in thms:
            all_theorems.append((mod, n, p))
        for k, n, p in decls:
            if k != "instance":
                all_named_decls.append((mod, k, n, p))

    combined_parts.append("\nnamespace Rank4PPT")
    for _, _, n, _ in all_named_decls:
        combined_parts.append(f"#print axioms {n}")
    combined_parts.append("end Rank4PPT\n")

    stdin_src = "\n".join(combined_parts)
    env = os.environ.copy()
    env["LAKE_JOBS"] = "1"
    env["OMP_NUM_THREADS"] = "1"
    proc = subprocess.run(
        ["lean", "-j1", "--stdin"],
        input=stdin_src,
        text=True,
        capture_output=True,
        cwd=os.fspath(lean_dir),
        env=env,
    )
    if proc.returncode != 0:
        raise ValueError(
            f"Fresh lean -j1 --stdin failed with code {proc.returncode}: {proc.stderr[:1000]}"
        )
    if proc.stderr.strip():
        raise ValueError(f"Fresh lean -j1 --stdin emitted stderr: {proc.stderr[:1000]}")

    stdout_clean = proc.stdout.replace("\r\n", "\n")
    parsed: dict[str, tuple[str, ...]] = {}
    for line in split_lf_lines(stdout_clean, label="lean_stdout"):
        s = line.strip()
        if not s:
            continue
        m1 = _LEAN_DEP_RE.fullmatch(s)
        if m1 is not None:
            fqn = m1.group(1)
            axs = tuple(sorted(a.strip() for a in m1.group(2).split(",") if a.strip()))
            parsed[fqn] = axs
            continue
        m2 = _LEAN_NONE_RE.fullmatch(s)
        if m2 is not None:
            parsed[m2.group(1)] = ()

    missing = []
    nonstandard = []
    thm_breakdown: Counter[str] = Counter()
    all_breakdown: Counter[str] = Counter()
    for mod, k, name, is_priv in all_named_decls:
        fqn = f"Rank4PPT.{name}"
        matched_key = fqn if fqn in parsed else None
        if matched_key is None:
            matches = [key for key in parsed if key.endswith(f".{fqn}")]
            if len(matches) == 1:
                matched_key = matches[0]
        if matched_key is None:
            missing.append((mod, k, name, is_priv))
            continue
        axs = parsed[matched_key]
        bad = [a for a in axs if a not in ALLOWED_AXIOMS]
        if bad:
            nonstandard.append((mod, k, name, bad))
        label = ", ".join(axs) if axs else "none"
        all_breakdown[label] += 1
        if k in ("theorem", "lemma"):
            thm_breakdown[label] += 1

    require(len(all_theorems) == EXPECTED_TOTAL_THEOREMS, "Kernel theorem count mismatch")
    require(total_explicit == EXPECTED_TOTAL_DECLS, "Kernel total decl count mismatch")
    require(len(missing) == 0, f"Missing declarations in kernel audit: {missing[:5]}")
    require(len(nonstandard) == 0, f"Nonstandard axioms detected: {nonstandard[:5]}")

    return {
        "lean_exit_code": proc.returncode,
        "stderr": proc.stderr.strip(),
        "total_theorems": len(all_theorems),
        "total_explicit_decls": total_explicit,
        "named_decls_audited": len(all_named_decls) - len(missing),
        "missing": missing,
        "nonstandard": nonstandard,
        "by_module": by_mod,
        "theorem_axiom_breakdown": dict(thm_breakdown),
        "all_axiom_breakdown": dict(all_breakdown),
    }


def run_axiom_audit_file_check(repo_root: Path = ROOT) -> dict[str, Any]:
    lean_dir = repo_root / "lean"
    proc = subprocess.run(
        ["lake", "env", "lean", "Rank4PPT/AxiomAudit.lean"],
        text=True,
        capture_output=True,
        cwd=os.fspath(lean_dir),
    )
    count = 0
    bad = []
    stdout_clean = proc.stdout.replace("\r\n", "\n")
    for line in split_lf_lines(stdout_clean, label="axiom_audit_stdout"):
        s = line.strip()
        if not s:
            continue
        m1 = _LEAN_DEP_RE.fullmatch(s)
        if m1 is not None:
            count += 1
            axs = [a.strip() for a in m1.group(2).split(",") if a.strip()]
            nb = [a for a in axs if a not in ALLOWED_AXIOMS]
            if nb:
                bad.append((m1.group(1), nb))
        elif _LEAN_NONE_RE.fullmatch(s) is not None:
            count += 1
    require(proc.returncode == 0, f"AxiomAudit.lean failed with code {proc.returncode}")
    require(not proc.stderr.strip(), f"AxiomAudit.lean stderr non-empty: {proc.stderr[:500]}")
    require(
        count == EXPECTED_AXIOM_AUDIT_DIRECTIVES,
        f"AxiomAudit.lean verified {count} != {EXPECTED_AXIOM_AUDIT_DIRECTIVES}",
    )
    require(len(bad) == 0, f"AxiomAudit.lean nonstandard axioms: {bad}")
    return {
        "exit_code": proc.returncode,
        "directives_verified": count,
        "nonstandard": bad,
        "stderr": proc.stderr.strip(),
    }


def _expect_value_error(label: str, fn: Any) -> None:
    try:
        fn()
    except ValueError:
        return
    raise ValueError(f"Selftest failed to reject: {label}")


def run_selftest() -> None:
    print("=== LEAN AUDIT SELFTEST ===")
    # 1. Nested comments, line comments, strings, char literals, primes
    benign = (
        "-- sorry admit axiom opaque\n"
        "/- outer /- nested sorry -/ still comment opaque -/\n"
        'def msg : String := "sorry axiom unsafe"\n'
        "def rawMsg : String := r#\"admit native_decide\"#\n"
        "def ch : Char := '\"'\n"
        "def x' : Nat := 1\n"
        "theorem ok_thm : x' = 1 := rfl\n"
    )
    require(len(find_forbidden_tokens_in_source(benign, "benign.lean")) == 0, "Benign Lean rejected")

    # 2. Char literal '"' must NOT open a double-quoted string and hide sorry
    sneaky_char = "def c : Char := '\"'\ntheorem bad : False := by sorry\n"
    hits_char = find_forbidden_tokens_in_source(sneaky_char, "sneaky_char.lean")
    require(len(hits_char) == 1 and hits_char[0][2] == "sorry", "Failed to catch sorry after char '\"'")

    # 3. Interpolated string must NOT hide sorry inside {...}
    sneaky_interp = 'def s : String := s!"val {by sorry}"\n'
    hits_interp = find_forbidden_tokens_in_source(sneaky_interp, "sneaky_interp.lean")
    require(len(hits_interp) == 1 and hits_interp[0][2] == "sorry", "Failed to catch sorry in s!\"{...}\"")

    # 4. Every forbidden keyword caught
    for kw in sorted(FORBIDDEN_KEYWORDS):
        sample = f"theorem t : True := {kw}\n"
        hits_kw = find_forbidden_tokens_in_source(sample, f"{kw}.lean")
        require(any(h[2] == kw for h in hits_kw), f"Failed to catch forbidden keyword {kw}")

    # 5. Unclosed block comment and unclosed string rejected
    _expect_value_error("unclosed_block_comment", lambda: strip_lean_comments_and_strings("/- /- unclosed -/"))
    _expect_value_error("unclosed_string", lambda: strip_lean_comments_and_strings('def x := "unclosed'))
    _expect_value_error("unclosed_raw_string", lambda: strip_lean_comments_and_strings('def x := r#"unclosed"'))
    _expect_value_error("cr_line_ending", lambda: strip_lean_comments_and_strings("def x := 1\r\n"))

    # 6. Zero-exclusion .lean inventory rejects extra .lean in .git and hidden dirs
    with tempfile.TemporaryDirectory() as td:
        base = resolve_safe_path(td, must_exist=True, expect_dir=True)
        for rel in EXPECTED_LEAN_FILES:
            p = base / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text("-- ok\n", encoding="utf-8")
        require(discover_all_lean_files(base) == EXPECTED_LEAN_FILES, "Clean 9-file inventory failed")

        git_evil = base / ".git" / "evil.lean"
        git_evil.parent.mkdir(parents=True, exist_ok=True)
        git_evil.write_text("axiom bad : False\n", encoding="utf-8")
        _expect_value_error("extra_lean_in_git", lambda: discover_all_lean_files(base))
        git_evil.unlink()

        hid_evil = base / ".hidden" / "Sneaky.LEAN"
        hid_evil.parent.mkdir(parents=True, exist_ok=True)
        hid_evil.write_text("sorry\n", encoding="utf-8")
        _expect_value_error("extra_lean_in_hidden", lambda: discover_all_lean_files(base))
        hid_evil.unlink()

    # 7. Real repository static audit
    static_res = run_static_lean_audit(ROOT)
    require(static_res["total_theorems"] == EXPECTED_TOTAL_THEOREMS, "Repo static theorem count mismatch")
    print(
        f"  PASS selftest: lexer, forbidden keywords ({len(FORBIDDEN_KEYWORDS)}), "
        f"zero-exclusion .lean inventory, and repo static audit "
        f"({static_res['total_theorems']} theorems / {static_res['total_explicit_decls']} decls)"
    )


def main(argv: list[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if args == ["--selftest"]:
        run_selftest()
        return 0
    static_only = False
    if args == ["--static-only"]:
        static_only = True
    elif args:
        raise ValueError(f"Unsupported arguments: {args!r}. Supported: --selftest, --static-only")

    print("=== LEAN 4.36.0 PURE INIT-ONLY AXIOM & DECLARATION AUDIT ===")
    bytes_cache: dict[Path, bytes] = {}
    static_res = run_static_lean_audit(ROOT, bytes_cache=bytes_cache)
    print(
        f"Static audit PASS: {static_res['lean_files']} .lean files, "
        f"0 forbidden hits, {static_res['total_theorems']} theorems "
        f"({static_res['public_theorems']} pub + {static_res['private_theorems']} priv), "
        f"{static_res['total_explicit_decls']} explicit decls, "
        f"{static_res['axiom_audit_directives']} AxiomAudit directives"
    )
    if static_only:
        return 0

    print("Running fresh zero-olean kernel check via `lean -j1 --stdin`...")
    res = run_fresh_zero_olean_axiom_audit(ROOT, bytes_cache=bytes_cache)
    print(
        f"  total_theorems={res['total_theorems']} (expected {EXPECTED_TOTAL_THEOREMS}), "
        f"total_explicit_decls={res['total_explicit_decls']} (expected {EXPECTED_TOTAL_DECLS})"
    )
    print(
        f"  named_decls_audited={res['named_decls_audited']}, "
        f"missing={len(res['missing'])}, nonstandard={len(res['nonstandard'])}"
    )
    for mod, info in res["by_module"].items():
        print(
            f"    {mod:24s}: theorems={info['theorems']:3d} "
            f"(pub={info['public_theorems']:3d}, priv={info['private_theorems']:2d}), "
            f"other={info['other_decls']:3d}, total={info['total_decls']:3d}"
        )
    print("  Theorem axiom breakdown:")
    for k, v in sorted(res["theorem_axiom_breakdown"].items(), key=lambda kv: -kv[1]):
        print(f"    [{k}]: {v}")

    if os.path.lexists(os.fspath(LEAN_DIR / ".lake" / "build")):
        print("Running `lake env lean Rank4PPT/AxiomAudit.lean`...")
        aa = run_axiom_audit_file_check(ROOT)
        print(
            f"  exit_code={aa['exit_code']}, directives={aa['directives_verified']} "
            f"(expected {EXPECTED_AXIOM_AUDIT_DIRECTIVES}), nonstandard={len(aa['nonstandard'])}"
        )

    print("PASS: ALL 547 THEOREMS / 748 EXPLICIT DECLARATIONS VERIFIED STANDARD-AXIOM-ONLY")
    return 0


if __name__ == "__main__":
    sys.exit(main())
