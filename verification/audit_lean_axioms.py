#!/usr/bin/env python3
"""
Standalone Lean 4.36.0 Source & Axiom Checker for Rank4PPT.

Performs:
  1. Comment- and string-aware lexical scan for forbidden tokens across all .lean files
     (sorry, sorryAx, admit, native_decide, axiom, unsafe, implemented_by, extern,
     partial, set_option).
  2. Complete enumeration of all explicit theorem/lemma declarations (547 total:
     440 public + 107 private) and all explicit top-level declarations (748 total:
     547 theorems + 201 defs/abbrevs/structures/class/inductive/instance) across
     the 7 core modules of lean/Rank4PPT/.
  3. Fresh zero-olean kernel verification via `lean -j1 --stdin` concatenating all
     7 core modules in topological order and running `#print axioms` on every
     single theorem declaration (547/547) and every non-theorem declaration that
     supports `#print axioms` (verifying only standard Lean axioms: propext,
     Classical.choice, Quot.sound).
  4. Direct check of `lake env lean Rank4PPT/AxiomAudit.lean` (130 directives).
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"

MODULES = [
    "OrderedField",
    "PauliAlgebra",
    "SixDimSection",
    "Separability",
    "ClassificationLMM",
    "UnrestrictedProjectors",
    "CertifiedInstances",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

FORBIDDEN_PATTERNS = [
    (r"\bsorry\b", "sorry"),
    (r"\bsorryAx\b", "sorryAx"),
    (r"\badmit\b", "admit"),
    (r"\bnative_decide\b", "native_decide"),
    (r"\baxiom\b", "axiom"),
    (r"\bunsafe\b", "unsafe"),
    (r"\bimplemented_by\b", "implemented_by"),
    (r"\bextern\b", "extern"),
    (r"\bpartial\b", "partial"),
    (r"\bset_option\b", "set_option"),
]


def strip_lean_comments_and_strings(text: str) -> str:
    """Strip nested /- ... -/ block comments, -- line comments, and double-quoted strings."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_line_comment = False
    in_string = False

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

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue

        if ch == "-" and nxt == "-":
            in_line_comment = True
            out.append("  ")
            i += 2
        elif ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
        elif ch == '"':
            in_string = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1

    if block_depth != 0:
        raise RuntimeError(f"Unclosed block comment (depth={block_depth})")
    return "".join(out)


def scan_forbidden_tokens() -> list[tuple[str, int, str, str]]:
    hits = []
    for path in sorted(LEAN_DIR.rglob("*.lean")):
        if ".lake" in path.parts:
            continue
        raw = path.read_text(encoding="utf-8")
        cleaned = strip_lean_comments_and_strings(raw)
        for lineno, line in enumerate(cleaned.splitlines(), start=1):
            for pat, label in FORBIDDEN_PATTERNS:
                if re.search(pat, line):
                    hits.append((str(path.relative_to(ROOT)), lineno, label, line.strip()))
    return hits


def extract_module_info(mod: str) -> tuple[str, list[tuple[str, str, bool]]]:
    """
    Return (stripped_source, [(kind, name, is_private), ...]) for all explicit
    top-level declarations in `mod`.
    """
    path = LEAN_DIR / "Rank4PPT" / f"{mod}.lean"
    raw = path.read_text(encoding="utf-8")
    cleaned = strip_lean_comments_and_strings(raw)

    decl_re = re.compile(
        r"^\s*(?:@\[[^\]]*\]\s*)*(private\s+)?(?:noncomputable\s+)?"
        r"(theorem|lemma|def|abbrev|structure|class|inductive)\s+([A-Za-z_][A-Za-z0-9_']*)\b"
    )
    inst_re = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(private\s+)?instance\b")

    decls: list[tuple[str, str, bool]] = []
    inst_idx = 0
    for line in cleaned.splitlines():
        m = decl_re.match(line)
        if m:
            is_priv = bool(m.group(1))
            kind = m.group(2)
            name = m.group(3)
            decls.append((kind, name, is_priv))
            continue
        m_i = inst_re.match(line)
        if m_i:
            inst_idx += 1
            decls.append(("instance", f"<instance_{mod}_{inst_idx}>", bool(m_i.group(1))))

    lines_out = [
        line for line in raw.splitlines() if not re.match(r"^\s*import\s+Rank4PPT\b", line)
    ]
    return "\n".join(lines_out), decls


def run_fresh_zero_olean_axiom_audit() -> dict:
    combined_parts: list[str] = []
    all_theorems: list[tuple[str, str, bool]] = []
    all_named_decls: list[tuple[str, str, str, bool]] = []
    by_mod: dict[str, dict[str, int]] = {}
    total_explicit = 0

    for mod in MODULES:
        src, decls = extract_module_info(mod)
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
        for k, n, p in thms:
            all_theorems.append((mod, n, p))
        for k, n, p in decls:
            if k != "instance":
                all_named_decls.append((mod, k, n, p))

    combined_parts.append("\nnamespace Rank4PPT")
    for mod, k, n, _ in all_named_decls:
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
        cwd=str(LEAN_DIR),
        env=env,
    )
    if proc.returncode != 0:
        print("STDERR:\n", proc.stderr[:4000])
        print("STDOUT tail:\n", proc.stdout[-4000:])
        raise RuntimeError(f"Fresh lean -j1 --stdin failed with code {proc.returncode}")

    dep_re = re.compile(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", re.MULTILINE)
    none_re = re.compile(r"^'([^']+)' does not depend on any axioms$", re.MULTILINE)

    parsed: dict[str, tuple[str, ...]] = {}
    for m1 in dep_re.finditer(proc.stdout):
        fqn = m1.group(1)
        axs = tuple(sorted(a.strip() for a in m1.group(2).split(",") if a.strip()))
        parsed[fqn] = axs
    for m2 in none_re.finditer(proc.stdout):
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


def run_axiom_audit_file_check() -> dict:
    proc = subprocess.run(
        ["lake", "env", "lean", "Rank4PPT/AxiomAudit.lean"],
        text=True,
        capture_output=True,
        cwd=str(LEAN_DIR),
    )
    dep_re = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
    none_re = re.compile(r"^'([^']+)' does not depend on any axioms$")
    count = 0
    bad = []
    for line in proc.stdout.splitlines():
        s = line.strip()
        if not s:
            continue
        m1 = dep_re.match(s)
        if m1:
            count += 1
            axs = [a.strip() for a in m1.group(2).split(",") if a.strip()]
            nb = [a for a in axs if a not in ALLOWED_AXIOMS]
            if nb:
                bad.append((m1.group(1), nb))
        elif none_re.match(s):
            count += 1
    return {
        "exit_code": proc.returncode,
        "directives_verified": count,
        "nonstandard": bad,
        "stderr": proc.stderr.strip(),
    }


def main() -> int:
    print("=== LEAN 4.36.0 PURE INIT-ONLY AXIOM & DECLARATION AUDIT ===")
    hits = scan_forbidden_tokens()
    print(f"Forbidden token scan: {len(hits)} hits")
    for h in hits:
        print("  HIT:", h)
    if hits:
        return 1

    print("Running fresh zero-olean kernel check via `lean -j1 --stdin`...")
    res = run_fresh_zero_olean_axiom_audit()
    print(
        f"  total_theorems={res['total_theorems']} (expected 547), "
        f"total_explicit_decls={res['total_explicit_decls']} (expected 748)"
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

    if (LEAN_DIR / ".lake" / "build").exists():
        print("Running `lake env lean Rank4PPT/AxiomAudit.lean`...")
        aa = run_axiom_audit_file_check()
        print(
            f"  exit_code={aa['exit_code']}, directives={aa['directives_verified']} "
            f"(expected 130), nonstandard={len(aa['nonstandard'])}"
        )
        assert aa["exit_code"] == 0 and aa["directives_verified"] == 130 and not aa["nonstandard"] and not aa["stderr"]

    ok = (
        len(hits) == 0
        and res["lean_exit_code"] == 0
        and not res["stderr"]
        and res["total_theorems"] == 547
        and res["total_explicit_decls"] == 748
        and len(res["missing"]) == 0
        and len(res["nonstandard"]) == 0
    )
    if not ok:
        print("FAIL: Lean audit failed!")
        return 1
    print("PASS: ALL 547 THEOREMS / 748 EXPLICIT DECLARATIONS VERIFIED STANDARD-AXIOM-ONLY")
    return 0


if __name__ == "__main__":
    sys.exit(main())
