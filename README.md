# Rank-4 Three-Qubit PPT States: Type I Projectors Below `1 - 1/sqrt(2)`, Type II Filter Bounds, White-Noise Symmetric-Extension Gap, and Lean 4.36.0 Formalization

**Author:** Wayde Lyle, Independent (Isle of Man), ORCID [0009-0002-3379-4540](https://orcid.org/0009-0002-3379-4540)

Analytic classification of white-noise full-separability thresholds for three-qubit rank-4 positive-partial-transpose (PPT) projectors, two unequal-spectrum Type II filter bounds, exact algebraic certificates over `Q(sqrt(d))[i]` and `Q[i]`, and a self-contained pure `Init`-only Lean 4.36.0 formalization (**547 explicit theorems**, **748 total explicit source declarations**, zero Mathlib dependencies, zero `sorry`, zero `native_decide`).

---

## Summary of Main Results

For a three-qubit rank-4 PPT state `rho`, let `lambda_*(rho)` be the least white-noise fraction `lambda in [0, 1]` such that `rho(1 - lambda) = (1 - lambda) rho + lambda I_8 / 8` is fully separable (`t_* = 1 - lambda_*`).

1. **Unrestricted Type I Projectors (`Q > 0`, no LMM assumption):** Every entangled Type I rank-4 PPT projector satisfies `lambda_*(rho) < 1 - 1/sqrt(2) = 0.292893...` strictly, and `1 - 1/sqrt(2)` is the unattained supremum even within the strictly non-LMM Type I projector subclass (witnessed by the tilted family `8 rho = I + a IYI + b IXZ + u XXX + v ZZZ`).
2. **Type II Projectors (`Q = 0`, no LMM assumption) and X-State Credit:** Exhausting all local invertible filters that preserve the rank-4 projector condition yields **three exhaustive normal-form families up to local unitaries and qubit permutations** (containing infinitely many local-unitary orbits):
   - **Case 1 (LMM three-axis):** `8 rho = I + c_1 XXX + c_2 YYY + c_3 ZZZ`, maximum `1 - 1/sqrt(3) = 0.422650...` (known from Cianciaruso, Bromley, and Adesso 2015, `arXiv:1507.01600`; accompanied by an exact `Q(sqrt(3))[i]` `Sym^2(A)` dual certificate in `data/endpoint.json`, alongside the simpler known witness `I - XXX - YYY - ZZZ`).
   - **Case 2 (Single-site boost on an absent axis):** `8 rho = I + a YII + u XXX + v ZZZ` (`a != 0`), exact criterion `t^2 [a^2 + (|u| + |v|)^2] <= 1`, strictly `< 1 - 1/sqrt(2)` for every nonzero boost.
   - **Case 3 (Symmetric three-site boost along an occupied axis):** `8 rho = I + a(ZII + IZI + IIZ - ZZZ) + u XXX + v YYY` (`a >= 0` after alignment), exact quartic criterion `H^4 <= (1 + y)(1 - y)^3` (`y = 2 t a`, `H = t(|u| + |v|)`).
   - **Explicit Prior-Art Credit:** After axis relabelling, every state in Cases 1, 2, and 3 (and every common-axis boost below) is a three-qubit X-state with equal anti-diagonal magnitudes; their separability criteria are specializations of **Han and Kye (2016, `arXiv:1610.06645`, Theorem 4.1)** and **Chen, Han, and Kye (2017, `doi:10.1088/1751-8121/aa7f9a`, Theorem 3.2, eq. 21)**. The new Type II results here are the exhaustion of projector-preserving filters and the exact optimization over the non-LMM families, giving the attained non-LMM Type II projector maximum:
     - `y* = 0.29320295729974034089948858969619754161089685061575` (unique positive root of `20 y^3 + 16 y^2 - 3 y - 1 = 0`),
     - `lambda_max^{II, non-LMM} = 0.34897411054013900669432628960942317744318487907599` (rounded to 50 decimal places, verified error `< 5e-51`).
   - Thus the **maximum** over non-LMM Type II projectors strictly exceeds the Type I projector supremum `1 - 1/sqrt(2)` while remaining strictly below the Case 1 LMM optimum `1 - 1/sqrt(3)`.
3. **Exact Rational Symmetric-Extension Gap on the White-Noise Ray (`k = 7/6`):** For the permutation-symmetric Case 3 projector at `k = 7/6` (`t_0 = sqrt(5793313) / 3697`), the **full-rank noisy mixture `rho(t_1)` on the white-noise ray of the rank-4 projector** at `t_1 = (1001/1000) t_0` (NOT the bare rank-4 projector itself) is strictly entangled (`H_1^4 - (1 + y_1)(1 - y_1)^3 = 114330580074194179233 / 50529889873000000000000 > 0`), yet admits an exact `16 x 16` rational `Q[i]` PPT symmetric extension on `Sym^2(A) x B x C` (and by symmetry separately on `Sym^2(B)` and `Sym^2(C)`), verified PSD across all `16 / 16` partial transposes (`data/extension.json`, with `U = 10^{-9}(29505092)(X otimes X - i Y otimes Y)`).
4. **Two Unequal-Spectrum Type II Filter Subclasses:** For Type II normal forms filtered by (a) arbitrary independent boosts along one common principal axis, or (b) one arbitrary invertible complex Hermitian filter on a single site, the white-noise threshold never exceeds `1 - 1/sqrt(3)`. General unequal-spectrum Type I states and multi-site non-collinearly filtered Type II states remain open.
5. **6D Real PT-Invariant Section and Sharp LMM Fixed-Invariant Bound:** Exact LMI separability characterization for a 6-parameter rank-2-pair section and the sharp LMM Type I threshold `(2 - s) t^2 + 2(s / 3)^{3/2} t^3 = 1` at fixed `s = 4Q in (0, 1]`.

---

## Visual Overview

![Type I fixed-invariant envelopes and projector thresholds](figures/fig1_rank4_ppt_landscape.png)

![Non-LMM Case 3 threshold curve and exact k = 7/6 symmetric-extension gap](figures/fig2_nonlmm_case3_and_dps_gap.png)

---

## Honest Scope of the Lean 4.36.0 Formalization

This repository pairs **analytic proofs** ([paper/THEOREM_COMPENDIUM.md](paper/THEOREM_COMPENDIUM.md)) and **exact algebraic certificate verification** ([verification/verify_all.py](verification/verify_all.py)) with a pure `Init`-only Lean 4.36.0 library ([lean/Rank4PPT/](lean/Rank4PPT/)) containing:

- **547 explicit theorems** (`440` public + `107` private)
- **748 total explicit source declarations** (`547` theorems + `201` definitions, abbreviations, structures, class, inductive, instance)
- **130** major public theorems explicitly audited in `lean/Rank4PPT/AxiomAudit.lean`
- **0 external dependencies**, **0 `sorry`**, **0 `native_decide`**, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`)

**What Lean proves vs. what remains analytic / external:**
- **Formalized in Lean 4.36.0:** Semantic definitions (`BlochBall`, `ProdState`, `ConvexMixture`, `IsSeparable`, `IsHermitian`, `IsPSD`, `IsPPT`, `IsLMM`), witness separation, 6D section exact Pauli/witness identities and conditional 8-product reconstruction, LMM algebraic backbone including the two-sided signed `octahedron_separable_iff`, Lemma 1 polynomial gap and `J`-operator bounds, **necessity only** for tilted Type I and Type II Case 2, Case 3 quartic necessity (`0 <= y <= 1`) and 16-term sufficiency (for `y < 1` given a fourth root), conditional calculus-free cubic global minimizer, exact `k = 7/6` quartic entanglement, unequal-spectrum algebraic cores, and concrete kernel-checked certificates (Shifts UPB, Type I crossing `(4, 0, 1, 1)`, Type II `(2, 2, 1)/3`).
- **Analytic / externally exact-verified outside Lean:** Sufficiency for tilted Type I and Type II Case 2, the unrestricted classification inputs (Garberg-Irgens-Myrheim, Cheng-Chen, Qian-Zhang, McBee, two-qubit PPT criterion), Kempf-Ness LMM uniqueness, Hahn-Banach separation in Lemma 1, compactness strictness in Lemma 2, Bell-basis Hermitian-logarithm exhaustion for Type II, real root existence, and the exact `16 x 16` `Q[i]` matrix PSD check for the `k = 7/6` symmetric extension.

---

## Prior-Art Comparison

To our knowledge in searched venues, the unrestricted Type I projector bound, the projector-preserving Type II filter exhaustion and non-LMM maximum `0.348974...`, the exact `k = 7/6` white-noise-ray symmetric-extension gap, and the single-site unequal-spectrum bound are new. Note that Hexagon's search API returned HTTP 403 during literature verification, so manual inspection of recent Hexagon preprints is recommended.

| Source | Prior Result | Relation Here |
|---|---|---|
| Garberg, Irgens, & Myrheim (`arXiv:1212.5036`) | Introduced the Type I / Type II split and invariant | Foundational split credited throughout |
| Cheng & Chen (`arXiv:2605.19530`, *Phys. Rev. A* 114, 052454) | Type I UPB-equivalence test; exhaustive Type II Bell-basis normal form (Thm 20) | Classification input |
| Qian & Zhang (`arXiv:2611.24473`) | Real four-column form (Thm 16), Bell-block form (Prop 17), UPB exact max `3 - 2 sqrt(2)`, Section 6 Q1 | Classification input; Q1 resolved here for all projectors |
| Han & Kye (`arXiv:1610.06645`, Thm 4.1) & Chen, Han, & Kye (`doi:10.1088/1751-8121/aa7f9a`, Thm 3.2, eq. 21) | Full separability criterion for all three-qubit X-states | Type II Cases 1, 2, 3 and common-axis criteria are direct specializations after axis relabelling |
| McBee (`hexagonmath.org/abs/2612.01728v1`, `doi:10.5281/zenodo.25157991`) | Five-parameter criterion and Type I LMM supremum `1 - 1/sqrt(2)` | Credited; extended here to 6D section, fixed-`Q` LMM curve, and all non-LMM Type I projectors |
| Busch (1986), Heinosaari et al. (2008), Wolf et al. (2009), Yu et al. (2010), Quintino et al. (2014), Uola et al. (2015) | Standard two-setting qubit joint measurability at `1/sqrt(2)` | Contextualizes Lemma 1; biased-sum slack `x(1-x)^2` gives uniform strictness |
| Cianciaruso, Bromley, & Adesso (`arXiv:1507.01600`) | Three-axis octahedron giving `1 - 1/sqrt(3)` on equal-axis Type II LMM | Credited; proved to remain maximum over all Type II projectors, with `Q(sqrt(3))[i]` `Sym^2(A)` dual |
| Left-to-Solve PRs [`#218909`](https://github.com/lefttosolve2/open-math-agents/pull/218909), [`#220627`](https://github.com/lefttosolve2/open-math-agents/pull/220627), [`#226884`](https://github.com/lefttosolve2/open-math-agents/pull/226884), [`#344082`](https://github.com/lefttosolve2/open-math-agents/pull/344082), [`#373837`](https://github.com/lefttosolve2/open-math-agents/pull/373837) | Disproofs of universal `1 - 1/sqrt(2)` via `(2, 2, 1)/3` (`lambda_* = 2/5`); `#226884` includes a Lean proof of `2/5`; `#373837` gives a further `(2, 2, 1)/3` disproof | Credited; `(2, 2, 1)/3` included as an `Init`-only Lean benchmark |

---

## Repository Structure

```text
.
├── README.md
├── LICENSE
├── .gitignore
├── .zenodo.json
├── SHA256SUMS
├── paper/
│   ├── MANUSCRIPT.md               # Concise overview and main results
│   └── THEOREM_COMPENDIUM.md       # Complete proofs, citations, and verification scope
├── lean/
│   ├── lean-toolchain              # leanprover/lean4:v4.36.0
│   ├── lakefile.toml               # Zero external packages
│   ├── lake-manifest.json
│   ├── Rank4PPT.lean
│   └── Rank4PPT/                   # 7 core modules (547 theorems / 748 decls) + AxiomAudit.lean
├── data/
│   ├── endpoint.json               # Type II equal-axis Q(sqrt(3))[i] primal + Sym^2(A) dual
│   ├── close.json                  # Type I near-planar exact certificate
│   ├── single.json                 # Type II Case 2 boosted projector certificate
│   ├── tilted.json                 # Type I non-LMM tilted projector certificate
│   ├── biased.json                 # Type II Case 3 k = 7/6 projector + primal certificate
│   ├── unequal.json                # 4 unequal-spectrum noise bracket certificates
│   ├── extension.json              # Exact Q[i] blocks (D_0, U, V) for 16x16 symmetric extension
│   ├── extension_curve.csv         # Numerical SDP scan for Figure 2 dashed illustration only
│   └── exact_constants.json        # 50-decimal-place verified constants
├── verification/
│   ├── verify_all.py               # Self-contained exact verifier (9 cases, 16x16 ext, 12 neg controls)
│   ├── audit_lean_axioms.py        # Exhaustive Lean 4.36.0 declaration & axiom checker
│   └── make_figures.py             # Reproducible figure generator
└── figures/
    ├── fig1_rank4_ppt_landscape.png
    └── fig2_nonlmm_case3_and_dps_gap.png
```

---

## Quick Reproduction

```sh
# 1. Verify all 9 exact algebraic certificates, 16x16 symmetric extension,
#    50-digit optimization constants, Chen-Han-Kye checks, and 12 negative controls
python3 verification/verify_all.py

# 2. Rebuild pure Init-only Lean 4.36.0 library and verify axioms
cd lean && lake build && lake env lean Rank4PPT/AxiomAudit.lean && cd ..
python3 verification/audit_lean_axioms.py

# 3. Verify SHA-256 checksums of all repository files
shasum -a 256 -c SHA256SUMS
```

---

## License

MIT License. Copyright (c) 2026 Wayde Lyle. See [LICENSE](LICENSE).
