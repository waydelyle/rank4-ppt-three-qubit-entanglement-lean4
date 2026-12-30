# Rank-4 Three-Qubit PPT States: Type I Projectors Below `1 - 1/sqrt(2)`, Type II Filter Bounds, White-Noise Symmetric-Extension Gap, and Lean 4.36.0 Formalization

**Author:** Wayde Lyle
**Affiliation:** Independent (Isle of Man)
**ORCID:** `0009-0002-3379-4540`
**Date:** December 2026

---

## 1. Overview and Main Results

For a three-qubit (`2 x 2 x 2`) rank-4 positive-partial-transpose (PPT) density matrix `rho`, let `lambda_*(rho)` be the least white-noise fraction `lambda in [0, 1]` such that `(1 - lambda) rho + lambda I_8 / 8` is fully separable (equivalently, visibility `t_* = 1 - lambda_*`). Qian and Zhang (`arXiv:2611.24473`, Section 6, Question 1) asked which three-qubit rank-4 PPT entangled state tolerates the most white noise. Building on the Type I / Type II split of Garberg, Irgens, and Myrheim (`arXiv:1212.5036`), the SLOCC classification of Cheng and Chen (`arXiv:2605.19530`, *Phys. Rev. A* 114, 052454 (2026)), the normal forms of Qian and Zhang (`arXiv:2611.24473`), the three-qubit X-state separability theorem of Han and Kye (`arXiv:1610.06645`, Theorem 4.1) and Chen, Han, and Kye (`doi:10.1088/1751-8121/aa7f9a`, Theorem 3.2, eq. 21), and the five-parameter correlation criterion of McBee (`hexagonmath.org/abs/2612.01728v1`), we establish five main results. Complete proofs are given in [THEOREM_COMPENDIUM.md](THEOREM_COMPENDIUM.md).

### Result 1: Strict Bound `< 1 - 1/sqrt(2)` for All Type I Rank-4 PPT Projectors (No LMM Assumption)

Without any assumption on single-qubit marginals, every entangled Type I (`Q > 0`) rank-4 PPT projector `rho = P/4` satisfies

`lambda_*(rho) < 1 - 1/sqrt(2) = 0.2928932188134525...`

strictly, and `1 - 1/sqrt(2)` is the unattained supremum even within the strictly non-LMM Type I projector subclass.

- **Method:** We combine a biased-sum two-setting qubit joint-measurability bound at visibility `1/sqrt(2)` (Lemma 1, contextualized against Busch 1986, Heinosaari-Reitzner-Stano 2008, Wolf-Perez-Garcia-Fernandez 2009, Yu-Liu-Li-Oh 2010, Quintino-Vertesi-Brunner 2014, and Uola et al. 2015, with an explicit positive polynomial slack `x(1-x)^2` yielding uniform strict compatibility on compact subintervals of `(0, 1)`), an orthogonal real-BC column refinement with strict non-LMM improvement (Lemma 2), and the real-BC column reduction from Qian and Zhang Theorem 16(b).
- **Non-LMM sharpness witness:** The solvable non-LMM Type I projector family `8 rho = I + a IYI + b IXZ + u XXX + v ZZZ` (`a^2 + b^2 + u^2 + v^2 = 1`, `Q = b^2/4`) has exact full-separability criterion `t^2 [a^2 + b^2 + (|u| + |v|)^2] <= 1` (entangled whenever `u v != 0`), approaching `1 - 1/sqrt(2)` as `a, b -> 0` with `u = v`.

### Result 2: Exhaustive Normal-Form Families and Exact Non-LMM Maximum for Type II Rank-4 PPT Projectors

Without any LMM assumption, exhausting all local invertible filters that preserve the rank-4 projector condition shows that every entangled Type II (`Q = 0`) rank-4 PPT projector falls into **three exhaustive normal-form families up to local unitaries and qubit permutations** (containing infinitely many local-unitary orbits, since each family carries continuous local-unitary invariants):

1. **Case 1 (LMM three-axis family):** `8 rho = I + c_1 XXX + c_2 YYY + c_3 ZZZ` (`|c| = 1`, zero boost counted here only), with exact criterion `t(|c_1| + |c_2| + |c_3|) <= 1` and sharp maximum `lambda_* = 1 - 1/sqrt(3) = 0.4226497308103742...` (known from Cianciaruso, Bromley, and Adesso 2015, `arXiv:1507.01600`; we also include an exact `Q(sqrt(3))[i]` `Sym^2(A)` dual certificate in `data/endpoint.json`, noting that `I - XXX - YYY - ZZZ` already gives a simpler exact witness on product states).
2. **Case 2 (Single-site boost on an absent axis):** `8 rho = I + a YII + u XXX + v ZZZ` (`a^2 + u^2 + v^2 = 1`, `a != 0`, up to site permutation), with exact criterion `t^2 [a^2 + (|u| + |v|)^2] <= 1`, strictly `< 1 - 1/sqrt(2)` for every nonzero boost `a != 0`.
3. **Case 3 (Symmetric three-site boost along an occupied axis):** After local alignment to `a >= 0` (or using `y = 2 t |a|` for signed `a`), `8 rho = I + a(ZII + IZI + IIZ - ZZZ) + u XXX + v YYY` (`4 a^2 + u^2 + v^2 = 1`), with exact quartic separability criterion `H^4 <= (1 + y)(1 - y)^3`, where `y = 2 t a`, `H = t(|u| + |v|)`.

**Credit to Han-Kye (2016) and Chen-Han-Kye (2017):** After axis relabelling, every state in Cases 1, 2, and 3 (and every common-axis boost in Result 4) is a three-qubit X-state with equal anti-diagonal magnitudes. Their separability criteria are direct specializations of Han and Kye (`arXiv:1610.06645`, Theorem 4.1) and Chen, Han, and Kye (`doi:10.1088/1751-8121/aa7f9a`, Theorem 3.2, eq. 21), where anti-diagonals `(u + iv, u - iv, u - iv, u + iv)` yield `r sqrt(1 + |sin(phi/2)|) = |u| + |v|`. Our new Type II projector contributions are the exhaustion of projector-preserving local filters and the exact optimization over the resulting non-LMM families.

**Exact non-LMM Type II projector maximum (50 decimal places, error `< 5e-51`):**

- Unique positive root of `20 y^3 + 16 y^2 - 3 y - 1 = 0`:
  `y* = 0.29320295729974034089948858969619754161089685061575`
- Exact non-LMM Type II projector maximum:
  `lambda_max^{II, non-LMM} = 1 - t_min = 0.34897411054013900669432628960942317744318487907599`
- Maximizing parameters:
  `a* = 0.22518532830007966349830586228139457155761123263803`,
  `|u*| = |v*| = 0.63133440888072200972155045328440705697127029811241`.

Thus the **maximum** over non-LMM Type II projectors (`0.348974...`) strictly exceeds the entire Type I projector supremum (`1 - 1/sqrt(2) = 0.292893...`), while staying strictly below the overall Type II LMM optimum (`1 - 1/sqrt(3) = 0.422650...`). (Pointwise, individual biased Type II states such as Case 2 examples can have noise thresholds below `1 - 1/sqrt(2)`.)

### Result 3: Exact Rational `Q[i]` Symmetric-Extension Gap on the White-Noise Ray (`k = 7/6`)

For the permutation-symmetric Case 3 rank-4 PPT projector at `k = 7/6`,

`8 rho = I + [1105 (ZII + IZI + IIZ - ZZZ) + 3024 (XXX + YYY)] / (2 sqrt(5793313))`,

the exact contact visibility is `t_0 = sqrt(5793313) / 3697` (`lambda_* = 0.34895044561511222624821416469020004041976176441852`). Consider the **full-rank noisy mixture** `rho(t_1) = t_1 rho + (1 - t_1) I_8 / 8` on the white-noise ray of `rho` at `t_1 = (1001/1000) t_0` (this gap holds for the full-rank noisy state `rho(t_1)`, not for the bare rank-4 projector `rho` itself):

- Exact rational arithmetic proves strict entanglement: `H_1^4 - (1 + y_1)(1 - y_1)^3 = 114330580074194179233 / 50529889873000000000000 > 0` (also kernel-proved in Lean 4).
- Simultaneously, `data/extension.json` and Section 4 of `THEOREM_COMPENDIUM.md` supply an exact `16 x 16` matrix `M` over `Q[i]` on `Sym^2(A) x B x C` with off-diagonal block `U = 10^{-9} (29505092) (X otimes X - i Y otimes Y)` (antidiagonal phases `(1+i, 1-i, 1-i, 1+i)`), exact Bose symmetry `SWAP_{A1,A2} M = M`, exact marginal `Tr_{A2}(M) = rho(t_1)`, and exact PSD across all `16 / 16` partial transposes (ranks `12, 16, 16, 12, 12, 12, 16, 16` on the 8 inequivalent cuts).
- By permutation symmetry of `rho(t_1)`, relabelling yields three separate single-site two-copy PPT extensions (`Sym^2(A)`, `Sym^2(B)`, `Sym^2(C)`), so their intersection misses entanglement on the white-noise ray by at least `t_0 / 1000`.

### Result 4: Unequal-Spectrum Type II Bounds for Two Filter Subclasses

Dropping both the projector condition and maximally mixed marginals:

- **Common-axis three-site boosts:** Filtering any Type II normal form `rho_0` by arbitrary independent boosts along one common principal axis never increases white-noise tolerance (`lambda_*(S rho_0 S^dagger) <= lambda_*(rho_0) <= 1 - 1/sqrt(3)`, strictly smaller for any nonidentity boost tuple on an entangled source), proved via a finite AM-GM parity-pool construction (exact thresholds are also computable from Chen-Han-Kye eq. 21 since the output remains an X-state).
- **Single arbitrary complex Hermitian filter:** Filtering `rho_0` on one site by any invertible `H_A propto I + x n . sigma` (`x in [0, 1)`, arbitrary unit `n`) obeys `lambda_* <= 1 - 1/sqrt(3)` via the Bloch witness bound `D_j^2 + |w|^2 - w_j^2 <= 1` and `|D|^2 <= 3 - 2 m^2`.

### Result 5: Self-Contained Pure `Init`-Only Lean 4.36.0 Formalization

The library in `lean/Rank4PPT/` (Lean 4.36.0, zero external packages, zero Mathlib, zero `sorry`, zero `native_decide`) provides **547 explicit theorems** (`440` public + `107` private) and **748 total explicit source declarations** across 7 modules, all audited to depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

| Module | Public Theorems | Private Theorems | Other Explicit Decls | Total Explicit Decls |
|---|---:|---:|---:|---:|
| `Rank4PPT.OrderedField` | 46 | 0 | 3 | 49 |
| `Rank4PPT.PauliAlgebra` | 196 | 12 | 127 | 335 |
| `Rank4PPT.SixDimSection` | 30 | 11 | 14 | 55 |
| `Rank4PPT.Separability` | 68 | 0 | 20 | 88 |
| `Rank4PPT.ClassificationLMM` | 23 | 31 | 3 | 57 |
| `Rank4PPT.UnrestrictedProjectors` | 52 | 53 | 16 | 121 |
| `Rank4PPT.CertifiedInstances` | 25 | 0 | 18 | 43 |
| **Total** | **440** | **107** | **201** | **748** |

---

## 2. Figures

![Type I fixed-invariant envelopes and projector thresholds by class](../figures/fig1_rank4_ppt_landscape.png)

![Case 3 non-LMM curve and exact rational symmetric-extension gap](../figures/fig2_nonlmm_case3_and_dps_gap.png)

---

## 3. Honest Scope Boundaries and Open Problems

1. **Formalization vs. analytic proofs:** The Lean 4.36.0 library proves semantic quantum-state predicates, the 6D section witness SOS and conditional 8-product reconstruction, the LMM algebraic backbone including the two-sided signed `octahedron_separable_iff`, Lemma 1 polynomial gap and `J`-operator bounds, **necessity only** for tilted Type I and Type II Case 2, both directions of the Case 3 quartic criterion (sufficiency for `y < 1` given a fourth root), the conditional calculus-free cubic global minimizer, exact `k = 7/6` entanglement, the unequal-spectrum algebraic cores, and concrete certificates (Shifts UPB, Type I crossing `(4, 0, 1, 1)`, Type II `(2, 2, 1)/3`). Sufficiency for tilted Type I and Case 2, the unrestricted classification (Qian-Zhang / Cheng-Chen / McBee inputs, Kempf-Ness uniqueness, Hahn-Banach separation, compactness strictness, Bell-basis Hermitian-logarithm exhaustion, real root existence), and the `16 x 16` rational matrix PSD check remain analytic or externally exact-verified outside Lean.
2. **Open unequal-spectrum problems:** The white-noise maximum for general unequal-spectrum Type I rank-4 PPT states and for multi-site non-collinearly filtered Type II rank-4 PPT states remains open.
3. **Priority qualification and Hexagon API note:** Priority statements are qualified as "to our knowledge in searched venues". During literature verification, Hexagon's search API returned HTTP 403, so manual inspection of recent Hexagon preprints is recommended.
