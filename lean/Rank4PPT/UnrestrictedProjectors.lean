/-
  UnrestrictedProjectors.lean
  Pure Init-only formalization of algebraic theorems for non-LMM and
  unequal-spectrum three-qubit rank-4 PPT projectors over any OrderedField F:
  1. Lemma 1 exact polynomial gap & J-operator norm bounds
  2. Non-LMM Type I tilted family: Hermitian, trace 1, IsPPT, Q = b^2/4,
     non-LMM trAC, and full IsSeparable necessity
  3. Type II Case 2 non-LMM 1-boost projector: Hermitian, trace 1, IsPPT, Q = 0,
     non-LMM trBC, and full IsSeparable necessity
  4. Type II Case 3 non-LMM 3-boost projector: Hermitian, trace 1, IsPPT, Q = 0,
     non-LMM marginals, root-free exact quartic necessity, exact quartic sufficiency,
     calculus-free cubic global minimizer, and exact k = 7/6 DPS-gap entanglement
  5. Unequal-spectrum Type II algebraic cores: one-site arbitrary Hermitian filter
     Bloch bound & witness lower bound, plus common-axis boost capacity bounds
-/

import Rank4PPT.ClassificationLMM

namespace Rank4PPT

section UnrestrictedProjectors

variable {F : Type u} [OrderedField F]

/-! ### Shared Algebraic Helpers (Powers, Cancellation, AM-GM 4, 3D Cauchy-Schwarz, Pauli 2x2 Algebra) -/

theorem cube_pos_of_pos {a : F} (ha : (0 : F) < a) : (0 : F) < a ^ 3 := by
  have h : a ^ 3 = a * (a * a) := by grind
  rw [h]; exact mul_pos_of_pos ha (mul_pos_of_pos ha ha)

theorem cube_nonneg_of_nonneg {a : F} (ha : (0 : F) ≤ a) : (0 : F) ≤ a ^ 3 := by
  have h : a ^ 3 = a * (a * a) := by grind
  rw [h]; exact mul_nonneg_of_nonneg ha (mul_nonneg_of_nonneg ha ha)

theorem pow4_pos_of_pos {a : F} (ha : (0 : F) < a) : (0 : F) < a ^ 4 := by
  have h : a ^ 4 = a * a ^ 3 := by grind
  rw [h]; exact mul_pos_of_pos ha (cube_pos_of_pos ha)

theorem pow4_nonneg_of_nonneg (a : F) : (0 : F) ≤ a ^ 4 := by
  have h : a ^ 4 = (a ^ 2) ^ 2 := by grind
  rw [h]; exact sq_nonneg (a ^ 2)

theorem le_of_mul_le_mul_pos_right {a b c : F} (hc : (0 : F) < c) (h : a * c ≤ b * c) : a ≤ b := by
  have hinv := inv_pos_of_pos hc
  have hm := mul_le_mul_of_nonneg_right h (by grind : (0 : F) ≤ c⁻¹)
  have hne : c ≠ 0 := by grind
  have h1 : a * c * c⁻¹ = a := by
    rw [Lean.Grind.Semiring.mul_assoc, Lean.Grind.Field.mul_inv_cancel hne, of_mul_one]
  have h2 : b * c * c⁻¹ = b := by
    rw [Lean.Grind.Semiring.mul_assoc, Lean.Grind.Field.mul_inv_cancel hne, of_mul_one]
  rw [h1, h2] at hm
  exact hm

theorem le_of_mul_le_mul_pos_left {a b c : F} (hc : (0 : F) < c) (h : c * a ≤ c * b) : a ≤ b := by
  apply le_of_mul_le_mul_pos_right hc
  rw [Lean.Grind.CommRing.mul_comm a c, Lean.Grind.CommRing.mul_comm b c]
  exact h

theorem lt_of_lt_of_le_of {a b c : F} (h1 : a < b) (h2 : b ≤ c) : a < c := by grind

theorem sq_lt_sq_of_pos {a b : F} (ha : (0 : F) < a) (hab : a < b) : a ^ 2 < b ^ 2 := by
  have hb : (0 : F) < b := by grind
  have h1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hab ha
  have h2 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hab hb
  have e1 : a ^ 2 = a * a := by grind
  have e2 : b ^ 2 = b * b := by grind
  rw [e1, e2]
  exact lt_of_lt_of_le_of h1 ((Std.LawfulOrderLT.lt_iff _ _).mp h2).1

theorem pos_of_mul_pos_left {a b : F} (ha : (0 : F) < a) (hab : (0 : F) < a * b) : (0 : F) < b := by
  by_cases h : (0 : F) < b
  · exact h
  · have hnb : (0 : F) ≤ -b := by grind
    have hmul := mul_nonneg_of_nonneg ((Std.LawfulOrderLT.lt_iff _ _).mp ha).1 hnb
    have : a * (-b) = -(a * b) := by grind
    rw [this] at hmul; grind

theorem neg_of_mul_neg_left {a b : F} (ha : (0 : F) < a) (hab : a * b < 0) : b < 0 := by
  by_cases h : b < 0
  · exact h
  · have hnb : (0 : F) ≤ b := by grind
    have hmul := mul_nonneg_of_nonneg ((Std.LawfulOrderLT.lt_iff _ _).mp ha).1 hnb
    grind

private theorem div_four_prod_id (d0 d1 d2 d3 D0 D1 : F) (h0 : D0 ≠ 0) (h1 : D1 ≠ 0) :
    (0 : F) < 1 →
    256 * (d0 / D0) * (d1 / D1) * (d2 / D1) * (d3 / D1) * (256 : F)⁻¹ =
      d0 * d1 * d2 * d3 / (D0 * D1 ^ 3) := by
  intro _; grind

private theorem div_sub_cancel_id (a b c : F) (hc : c ≠ 0) (_h01 : (0 : F) < 1) :
    (2 * a - b * c) / (2 * c) = a / c - b / 2 := by
  have _ : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  grind

private theorem inv_r0_cube_id (k : F) (hk : k ≠ 0) (hk2 : k ^ 2 + 1 ≠ 0) (_h01 : (0 : F) < 1) :
    (1 : F) / ((2 * k) / (k ^ 2 + 1)) ^ 3 = (k ^ 3 + 3 * k + 3 / k + 1 / k ^ 3) / 8 := by
  have _ : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  grind

theorem amgm4_fourth {a b c d : F}
    (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) (hc : (0 : F) ≤ c) (hd : (0 : F) ≤ d) :
    256 * a * b * c * d ≤ (a + b + c + d) ^ 4 := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have h1 : 4 * (a * b) ≤ (a + b) ^ 2 := by
    have := sq_nonneg (a - b); grind
  have h2 : 4 * (c * d) ≤ (c + d) ^ 2 := by
    have := sq_nonneg (c - d); grind
  have hab_nn : (0 : F) ≤ 4 * (a * b) :=
    mul_nonneg_of_nonneg (by grind : (0 : F) ≤ 4) (mul_nonneg_of_nonneg ha hb)
  have hcd_nn : (0 : F) ≤ 4 * (c * d) :=
    mul_nonneg_of_nonneg (by grind : (0 : F) ≤ 4) (mul_nonneg_of_nonneg hc hd)
  have h12 : 16 * a * b * c * d ≤ ((a + b) * (c + d)) ^ 2 := by
    have hm := mul_le_mul_nonneg hab_nn h1 hcd_nn h2
    grind
  have h3 : 4 * ((a + b) * (c + d)) ≤ (a + b + c + d) ^ 2 := by
    have := sq_nonneg ((a + b) - (c + d)); grind
  have h3_nn : (0 : F) ≤ 4 * ((a + b) * (c + d)) :=
    mul_nonneg_of_nonneg (by grind : (0 : F) ≤ 4) (mul_nonneg_of_nonneg (by grind) (by grind))
  have h3sq : (4 * ((a + b) * (c + d))) ^ 2 ≤ ((a + b + c + d) ^ 2) ^ 2 :=
    sq_le_sq_of_nonneg h3_nn h3
  have h12_16 : 256 * a * b * c * d ≤ (4 * ((a + b) * (c + d))) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left h12 (by grind : (0 : F) ≤ 16)
    grind
  grind

theorem le_of_pow4_le_pow4 {a b : F} (hb : (0 : F) ≤ b) (h4 : a ^ 4 ≤ b ^ 4) : a ≤ b := by
  have hsq : a ^ 2 ≤ b ^ 2 := by
    apply le_of_sq_le_sq (sq_nonneg b)
    have h1 : (a ^ 2) ^ 2 = a ^ 4 := by grind
    have h2 : (b ^ 2) ^ 2 = b ^ 4 := by grind
    rw [h1, h2]; exact h4
  exact le_of_sq_le_sq hb hsq

theorem lt_of_pow4_lt_pow4 {a b : F} (hb : (0 : F) ≤ b) (h4 : a ^ 4 < b ^ 4) : a < b := by
  by_cases h : a < b
  · exact h
  · have hle : b ≤ a := by grind
    have h2 : b ^ 2 ≤ a ^ 2 := sq_le_sq_of_nonneg hb hle
    have h4' : (b ^ 2) ^ 2 ≤ (a ^ 2) ^ 2 := sq_le_sq_of_nonneg (sq_nonneg b) h2
    have e1 : (b ^ 2) ^ 2 = b ^ 4 := by grind
    have e2 : (a ^ 2) ^ 2 = a ^ 4 := by grind
    rw [e1, e2] at h4'
    grind

theorem cauchy_schwarz_3d (x1 x2 x3 y1 y2 y3 : F) :
    (x1 * y1 + x2 * y2 + x3 * y3) ^ 2 ≤ (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) := by
  have h1 := sq_nonneg (x1 * y2 - x2 * y1)
  have h2 := sq_nonneg (x2 * y3 - x3 * y2)
  have h3 := sq_nonneg (x3 * y1 - x1 * y3)
  have hid : (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) -
      (x1 * y1 + x2 * y2 + x3 * y3) ^ 2 =
      (x1 * y2 - x2 * y1) ^ 2 + (x2 * y3 - x3 * y2) ^ 2 + (x3 * y1 - x1 * y3) ^ 2 := by grind
  grind

private theorem cmMul2_cpI_u (A : CMat 2 F) : cmMul2 cpI A = A := by
  funext i j; revert i; refine fin2_all ?_ ?_ <;> simp
private theorem cmMul2_u_cpI (A : CMat 2 F) : cmMul2 A cpI = A := by
  funext i j; revert j; refine fin2_all ?_ ?_ <;> simp
private theorem cmMul2_cpX_sq_u : cmMul2 (cpX (F := F)) cpX = cpI := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
private theorem cmMul2_cpY_sq_u : cmMul2 (cpY (F := F)) cpY = cpI := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
private theorem cmMul2_cpZ_sq_u : cmMul2 (cpZ (F := F)) cpZ = cpI := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
private theorem cmMul2_cpX_cpY_u : cmMul2 (cpX (F := F)) cpY = fun i j => cMul cI (cpZ i j) := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
private theorem cmMul2_cpY_cpX_u : cmMul2 (cpY (F := F)) cpX = fun i j => cNeg (cMul cI (cpZ i j)) := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
private theorem cmMul2_cpY_cpZ_u : cmMul2 (cpY (F := F)) cpZ = fun i j => cMul cI (cpX i j) := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
private theorem cmMul2_cpZ_cpY_u : cmMul2 (cpZ (F := F)) cpY = fun i j => cNeg (cMul cI (cpX i j)) := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
private theorem cmMul2_cpZ_cpX_u : cmMul2 (cpZ (F := F)) cpX = fun i j => cMul cI (cpY i j) := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
private theorem cmMul2_cpX_cpZ_u : cmMul2 (cpX (F := F)) cpZ = fun i j => cNeg (cMul cI (cpY i j)) := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp

private theorem cmAdd8_assoc_u (A B C : CMat 8 F) :
    cmAdd8 (cmAdd8 A B) C = cmAdd8 A (cmAdd8 B C) := by
  funext i j; apply cpx_ext_eq <;> (simp <;> grind)

private theorem cmAdd8_zero_right_u (A : CMat 8 F) :
    cmAdd8 A (fun _ _ => cZero) = A := by
  funext i j; apply cpx_ext_eq <;> (simp <;> grind)

private theorem cmMul8_sub_right (A B C : CMat 8 F) :
    cmMul8 A (cmSub8 B C) = cmSub8 (cmMul8 A B) (cmMul8 A C) := by
  funext i j; apply cpx_ext_eq <;> (simp <;> grind)

private theorem cmPtMask_sub (m : Fin 8) (A B : CMat 8 F) :
    cmPtMask m (cmSub8 A B) = cmSub8 (cmPtMask m A) (cmPtMask m B) := rfl

private theorem cSpinBilin_sub_left (A1 A2 B : CMat 8 F) :
    cSpinBilin (cmSub8 A1 A2) B = cSub (cSpinBilin A1 B) (cSpinBilin A2 B) := by
  have ht : cmTrans8 (cmSub8 A1 A2) = cmSub8 (cmTrans8 A1) (cmTrans8 A2) := rfl
  simp only [cSpinBilin, ht, cmMul8_sub_left, cmTr8_sub]

private theorem cSpinBilin_sub_right (A B1 B2 : CMat 8 F) :
    cSpinBilin A (cmSub8 B1 B2) = cSub (cSpinBilin A B1) (cSpinBilin A B2) := by
  simp only [cSpinBilin, cmMul8_sub_left, cmMul8_sub_right, cmTr8_sub]

private theorem trBC_sub (A B : CMat 8 F) :
    trBC (cmSub8 A B) = fun i j => cSub (trBC A i j) (trBC B i j) := by
  funext i j; apply cpx_ext_eq <;> (simp <;> grind)

private theorem trAC_sub (A B : CMat 8 F) :
    trAC (cmSub8 A B) = fun i j => cSub (trAC A i j) (trAC B i j) := by
  funext i j; apply cpx_ext_eq <;> (simp <;> grind)

private theorem trAB_sub (A B : CMat 8 F) :
    trAB (cmSub8 A B) = fun i j => cSub (trAB A i j) (trAB B i j) := by
  funext i j; apply cpx_ext_eq <;> (simp <;> grind)

private theorem cmTr8_cmId8_u : cmTr8 (cmId8 (F := F)) = cOfReal 8 := by
  rw [cmId8_eq_cKron3, cmTr8_cKron3, cmTr2_cpI_pub]; simp; grind

private theorem parity4_cKron3_signed_u (I P : CMat 2 F) (s : F) :
    let plus := fun i j => cAdd (I i j) (P i j)
    let minus := fun i j => cSub (I i j) (P i j)
    let sPlus := fun i j => cAdd (I i j) (cScale s (P i j))
    let sMinus := fun i j => cSub (I i j) (cScale s (P i j))
    cmScale8 ((1 : F) / 4)
      (cmAdd8 (cmAdd8 (cKron3 plus plus sPlus) (cKron3 plus minus sMinus))
              (cmAdd8 (cKron3 minus plus sMinus) (cKron3 minus minus sPlus))) =
      cmAdd8 (cKron3 I I I) (cmScale8 s (cKron3 P P P)) := by
  funext i j
  apply cpx_ext_eq <;> (simp only [cmScale8, cmAdd8, cKron3, cKron2, cAdd, cSub, cMul, cScale] <;> grind)

private theorem eval4_parity_signed_u (p s : F) (I P : CMat 2 F)
    (a b c d : ProdState F)
    (ha : a.toMat = cmScale8 ((1 : F) / 8) (cKron3 (fun i j => cAdd (I i j) (P i j))
                                                    (fun i j => cAdd (I i j) (P i j))
                                                    (fun i j => cAdd (I i j) (cScale s (P i j)))))
    (hb : b.toMat = cmScale8 ((1 : F) / 8) (cKron3 (fun i j => cAdd (I i j) (P i j))
                                                    (fun i j => cSub (I i j) (P i j))
                                                    (fun i j => cSub (I i j) (cScale s (P i j)))))
    (hc : c.toMat = cmScale8 ((1 : F) / 8) (cKron3 (fun i j => cSub (I i j) (P i j))
                                                    (fun i j => cAdd (I i j) (P i j))
                                                    (fun i j => cSub (I i j) (cScale s (P i j)))))
    (hd : d.toMat = cmScale8 ((1 : F) / 8) (cKron3 (fun i j => cSub (I i j) (P i j))
                                                    (fun i j => cSub (I i j) (P i j))
                                                    (fun i j => cAdd (I i j) (cScale s (P i j))))) :
    cmAdd8 (cmScale8 (p / 4) a.toMat)
      (cmAdd8 (cmScale8 (p / 4) b.toMat)
        (cmAdd8 (cmScale8 (p / 4) c.toMat) (cmScale8 (p / 4) d.toMat))) =
      cmScale8 (p / 8) (cmAdd8 (cKron3 I I I) (cmScale8 s (cKron3 P P P))) := by
  rw [ha, hb, hc, hd]
  have hp := parity4_cKron3_signed_u I P s
  funext i j
  have hpi := congrFun (congrFun hp i) j
  simp only [cmScale8, cmAdd8, cScale, cAdd, Complex.mk.injEq] at hpi ⊢
  constructor <;> grind

/-! ### Section 1: Lemma 1 Exact Polynomial Core & J-Operator Norm Bounds -/

/-- Exact polynomial gap identity and positivity for Lemma 1 (common refinement of two noisy
    binary qubit ensembles), eliminating differentiation completely. -/
theorem lemma1_poly_gap (x m : F)
    (hx0 : (0 : F) ≤ x) (hx1 : x < 1) (_hm0 : (0 : F) ≤ m) (hm1 : m ≤ 1) :
    let p := (1 - x) / 2
    let d2 := x * (1 + x) / 2
    let q := p + x ^ 2 * m
    4 * ((1 - q) ^ 2 - 4 * (d2 * p * m + p ^ 2 / 4) * (1 - x * m)) - x * (1 - x) ^ 2 =
      x * (1 - m) * ((1 - x) * (x + 3) + 4 * x * (1 - m)) ∧
    (0 : F) ≤ x * (1 - m) * ((1 - x) * (x + 3) + 4 * x * (1 - m)) ∧
    (0 : F) < 1 - q := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  refine ⟨by grind, ?_, ?_⟩
  · have h1m : (0 : F) ≤ 1 - m := by grind
    have h1x : (0 : F) ≤ 1 - x := by grind
    have hx3 : (0 : F) ≤ x + 3 := by grind
    have ht1 : (0 : F) ≤ (1 - x) * (x + 3) := mul_nonneg_of_nonneg h1x hx3
    have ht2 : (0 : F) ≤ 4 * x * (1 - m) :=
      mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (by grind : (0 : F) ≤ 4) hx0) h1m
    exact mul_nonneg_of_nonneg (mul_nonneg_of_nonneg hx0 h1m) (by grind)
  · have h1x : (0 : F) < 1 - x := by grind
    have h12x : (0 : F) < 1 + 2 * x := by grind
    have hprod : (0 : F) < (1 - x) * (1 + 2 * x) := mul_pos_of_pos h1x h12x
    have hhalf : (0 : F) < (1 - x) * (1 + 2 * x) / 2 := div_pos_of_pos hprod (by grind)
    have hrem : (0 : F) ≤ x ^ 2 * (1 - m) := mul_nonneg_of_nonneg (sq_nonneg x) (by grind)
    have hid : 1 - ((1 - x) / 2 + x ^ 2 * m) = (1 - x) * (1 + 2 * x) / 2 + x ^ 2 * (1 - m) := by grind
    rw [hid]
    grind

/-- Exact squared-norm bounds for J P e_z and J u x J v in Lemma 1 (root-free polynomial form):
    |J P e_z|^2 <= p * m * (1 - x * m), |J u x J v|^2 <= p^2 * (1 - x * m), and 4*c^2*s^2 <= 1. -/
theorem lemma1_J_bounds (x c s ux uy uz vx vy vz : F)
    (hx0 : (0 : F) ≤ x) (hx1 : x ≤ 1)
    (hcs : c ^ 2 + s ^ 2 = 1)
    (hu : ux ^ 2 + uy ^ 2 + uz ^ 2 = 1)
    (hv : vx ^ 2 + vy ^ 2 + vz ^ 2 = 1) :
    let p := (1 - x) / 2
    let m := c ^ 2 * uz ^ 2 + s ^ 2 * vz ^ 2
    let px := c ^ 2 * uz * ux + s ^ 2 * vz * vx
    let py := c ^ 2 * uz * uy + s ^ 2 * vz * vy
    let pz := m
    let nx := uy * vz - uz * vy
    let ny := uz * vx - ux * vz
    let nz := ux * vy - uy * vx
    let normSq_JPe := p * (px ^ 2 + py ^ 2 + (1 - x) * pz ^ 2)
    let normSq_JuXv := p ^ 2 * ((1 - x) * (nx ^ 2 + ny ^ 2) + nz ^ 2)
    normSq_JPe ≤ p * m * (1 - x * m) ∧
    normSq_JuXv ≤ p ^ 2 * (1 - x * m) ∧
    4 * c ^ 2 * s ^ 2 ≤ 1 := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  let p := (1 - x) / 2
  let m := c ^ 2 * uz ^ 2 + s ^ 2 * vz ^ 2
  let px := c ^ 2 * uz * ux + s ^ 2 * vz * vx
  let py := c ^ 2 * uz * uy + s ^ 2 * vz * vy
  let nx := uy * vz - uz * vy
  let ny := uz * vx - ux * vz
  let nz := ux * vy - uy * vx
  have hp_nn : (0 : F) ≤ p := div_nonneg_of_nonneg (by grind) (by grind)
  -- 1. |P e_z|^2 <= m via exact SOS identity
  have hPe_le_m : px ^ 2 + py ^ 2 + m ^ 2 ≤ m := by
    have hdiff : m - (px ^ 2 + py ^ 2 + m ^ 2) =
        c ^ 2 * s ^ 2 * ((uz * ux - vz * vx) ^ 2 + (uz * uy - vz * vy) ^ 2 + (uz ^ 2 - vz ^ 2) ^ 2) := by
      have hid1 : (uz * ux - vz * vx) ^ 2 + (uz * uy - vz * vy) ^ 2 + (uz ^ 2 - vz ^ 2) ^ 2 =
          uz ^ 2 * (ux ^ 2 + uy ^ 2 + uz ^ 2) + vz ^ 2 * (vx ^ 2 + vy ^ 2 + vz ^ 2) -
          2 * uz * vz * (ux * vx + uy * vy + uz * vz) := by grind
      have hid2 : px ^ 2 + py ^ 2 + m ^ 2 =
          c ^ 4 * uz ^ 2 * (ux ^ 2 + uy ^ 2 + uz ^ 2) + s ^ 4 * vz ^ 2 * (vx ^ 2 + vy ^ 2 + vz ^ 2) +
          2 * c ^ 2 * s ^ 2 * uz * vz * (ux * vx + uy * vy + uz * vz) := by grind
      rw [hu, hv] at hid1 hid2
      grind
    have hcs2 : (0 : F) ≤ c ^ 2 * s ^ 2 := mul_nonneg_of_nonneg (sq_nonneg c) (sq_nonneg s)
    have hsos : (0 : F) ≤ (uz * ux - vz * vx) ^ 2 + (uz * uy - vz * vy) ^ 2 + (uz ^ 2 - vz ^ 2) ^ 2 := by
      have h1 := sq_nonneg (uz * ux - vz * vx)
      have h2 := sq_nonneg (uz * uy - vz * vy)
      have h3 := sq_nonneg (uz ^ 2 - vz ^ 2)
      grind
    have hnn := mul_nonneg_of_nonneg hcs2 hsos
    grind
  have h1 : p * (px ^ 2 + py ^ 2 + (1 - x) * m ^ 2) ≤ p * m * (1 - x * m) := by
    have hsub : px ^ 2 + py ^ 2 + (1 - x) * m ^ 2 ≤ m * (1 - x * m) := by grind
    have hm := mul_le_mul_of_nonneg_left hsub hp_nn
    grind
  -- 2. |J u x J v|^2 <= p^2 * (1 - x * m)
  have h2 : p ^ 2 * ((1 - x) * (nx ^ 2 + ny ^ 2) + nz ^ 2) ≤ p ^ 2 * (1 - x * m) := by
    have hn_le1 : nx ^ 2 + ny ^ 2 + nz ^ 2 ≤ 1 := by
      have hlag : nx ^ 2 + ny ^ 2 + nz ^ 2 =
          (ux ^ 2 + uy ^ 2 + uz ^ 2) * (vx ^ 2 + vy ^ 2 + vz ^ 2) -
          (ux * vx + uy * vy + uz * vz) ^ 2 := by grind
      rw [hu, hv] at hlag
      have := sq_nonneg (ux * vx + uy * vy + uz * vz)
      grind
    have hnz_le : nz ^ 2 ≤ (1 - uz ^ 2) * (1 - vz ^ 2) := by
      have hdet := det_sq_le_norm_sq_prod ux uy vx vy
      have hux : ux ^ 2 + uy ^ 2 = 1 - uz ^ 2 := by grind
      have hvx : vx ^ 2 + vy ^ 2 = 1 - vz ^ 2 := by grind
      rw [hux, hvx] at hdet
      exact hdet
    have h1uz_nn : (0 : F) ≤ 1 - uz ^ 2 := by
      have := sq_nonneg ux; have := sq_nonneg uy; grind
    have h1vz_nn : (0 : F) ≤ 1 - vz ^ 2 := by
      have := sq_nonneg vx; have := sq_nonneg vy; grind
    have h1uz_le1 : 1 - uz ^ 2 ≤ 1 := by have := sq_nonneg uz; grind
    have h1vz_le1 : 1 - vz ^ 2 ≤ 1 := by have := sq_nonneg vz; grind
    have hprod_le_u : (1 - uz ^ 2) * (1 - vz ^ 2) ≤ 1 - uz ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1vz_le1 h1uz_nn; grind
    have hprod_le_v : (1 - uz ^ 2) * (1 - vz ^ 2) ≤ 1 - vz ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1uz_le1 h1vz_nn; grind
    have hnz_le_1m : nz ^ 2 ≤ 1 - m := by
      have hc1 := mul_le_mul_of_nonneg_left hprod_le_u (sq_nonneg c)
      have hs1 := mul_le_mul_of_nonneg_left hprod_le_v (sq_nonneg s)
      have hcomb : (1 - uz ^ 2) * (1 - vz ^ 2) ≤ c ^ 2 * (1 - uz ^ 2) + s ^ 2 * (1 - vz ^ 2) := by
        have hsum : c ^ 2 * ((1 - uz ^ 2) * (1 - vz ^ 2)) + s ^ 2 * ((1 - uz ^ 2) * (1 - vz ^ 2)) =
            (1 - uz ^ 2) * (1 - vz ^ 2) := by grind
        grind
      have h1m : c ^ 2 * (1 - uz ^ 2) + s ^ 2 * (1 - vz ^ 2) = 1 - m := by grind
      grind
    have hcomb : (1 - x) * (nx ^ 2 + ny ^ 2 + nz ^ 2) + x * nz ^ 2 ≤ (1 - x) * 1 + x * (1 - m) := by
      have ha := mul_le_mul_of_nonneg_left hn_le1 (by grind : (0 : F) ≤ 1 - x)
      have hb := mul_le_mul_of_nonneg_left hnz_le_1m hx0
      grind
    have hrew : (1 - x) * (nx ^ 2 + ny ^ 2) + nz ^ 2 = (1 - x) * (nx ^ 2 + ny ^ 2 + nz ^ 2) + x * nz ^ 2 := by grind
    have hrew2 : (1 - x) * 1 + x * (1 - m) = 1 - x * m := by grind
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (by rw [hrew2] at hcomb; exact hcomb) (sq_nonneg p)
  -- 3. 4 * c^2 * s^2 <= 1
  have h3 : 4 * c ^ 2 * s ^ 2 ≤ 1 := by
    have hsq := sq_nonneg (c ^ 2 - s ^ 2)
    have hcs2 : (c ^ 2 + s ^ 2) ^ 2 = 1 := by rw [hcs]; grind
    have hid : (c ^ 2 + s ^ 2) ^ 2 - 4 * c ^ 2 * s ^ 2 = (c ^ 2 - s ^ 2) ^ 2 := by
      clear h1 h2 hp_nn hPe_le_m hcs2 hsq hu hv hx0 hx1
      grind
    rw [hcs2] at hid
    rw [← hid] at hsq
    clear h1 h2 hp_nn hPe_le_m hcs2 hid hu hv hx0 hx1 hcs
    grind
  exact ⟨h1, h2, h3⟩

/-! ### Section 2: Non-LMM Type I Tilted Family -/

@[simp] def cIYI : CMat 8 F := cKron3 cpI cpY cpI
@[simp] def cIXZ : CMat 8 F := cKron3 cpI cpX cpZ

/-- Non-LMM Type I tilted family: rho(a, b, u, v) = (I + a IYI + b IXZ + u XXX + v ZZZ) / 8. -/
@[simp] def tiltedTypeIRho (a b u v : F) : CMat 8 F :=
  cmScale8 ((1 : F) / 8)
    (cmAdd8 cmId8
      (cmAdd8 (cmScale8 a cIYI)
        (cmAdd8 (cmScale8 b cIXZ)
          (cmAdd8 (cmScale8 u cXXX) (cmScale8 v cZZZ)))))

/-- Noisy non-LMM Type I tilted state t * rho + (1 - t) * I_8 / 8. -/
@[simp] def tiltedTypeINoisy (t a b u v : F) : CMat 8 F :=
  tiltedTypeIRho (t * a) (t * b) (t * u) (t * v)

/-- Sign of partial transpose on site B (bit 1, value 2). -/
@[simp] def ptSignB (m : Fin 8) : F :=
  if m.val &&& 2 ≠ 0 then -1 else 1

private theorem cIYI_sq : cmMul8 (cIYI (F := F)) cIYI = cmId8 := by
  rw [cIYI, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_cpY_sq_u, cmId8_eq_cKron3]
private theorem cIXZ_sq : cmMul8 (cIXZ (F := F)) cIXZ = cmId8 := by
  rw [cIXZ, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_cpX_sq_u, cmMul2_cpZ_sq_u, cmId8_eq_cKron3]
private theorem cXXX_sq_u : cmMul8 (cXXX (F := F)) cXXX = cmId8 := by
  rw [cXXX, cmMul8_cKron3, cmMul2_cpX_sq_u, cmId8_eq_cKron3]
private theorem cZZZ_sq_u : cmMul8 (cZZZ (F := F)) cZZZ = cmId8 := by
  rw [cZZZ, cmMul8_cKron3, cmMul2_cpZ_sq_u, cmId8_eq_cKron3]

private theorem cIYI_cIXZ_anti : cmAdd8 (cmMul8 (cIYI (F := F)) cIXZ) (cmMul8 cIXZ cIYI) = fun _ _ => cZero := by
  rw [cIYI, cIXZ, cmMul8_cKron3, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_u_cpI, cmMul2_cpY_cpX_u, cmMul2_cpX_cpY_u]
  funext i j; apply cpx_ext_eq <;> (simp <;> grind)
private theorem cIYI_cXXX_anti : cmAdd8 (cmMul8 (cIYI (F := F)) cXXX) (cmMul8 cXXX cIYI) = fun _ _ => cZero := by
  rw [cIYI, cXXX, cmMul8_cKron3, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_u_cpI, cmMul2_cpY_cpX_u, cmMul2_cpX_cpY_u]
  funext i j; apply cpx_ext_eq <;> (simp <;> grind)
private theorem cIYI_cZZZ_anti : cmAdd8 (cmMul8 (cIYI (F := F)) cZZZ) (cmMul8 cZZZ cIYI) = fun _ _ => cZero := by
  rw [cIYI, cZZZ, cmMul8_cKron3, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_u_cpI, cmMul2_cpY_cpZ_u, cmMul2_cpZ_cpY_u]
  funext i j; apply cpx_ext_eq <;> (simp <;> grind)
private theorem cIXZ_cXXX_anti : cmAdd8 (cmMul8 (cIXZ (F := F)) cXXX) (cmMul8 cXXX cIXZ) = fun _ _ => cZero := by
  rw [cIXZ, cXXX, cmMul8_cKron3, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_u_cpI, cmMul2_cpX_sq_u, cmMul2_cpZ_cpX_u, cmMul2_cpX_cpZ_u]
  funext i j; apply cpx_ext_eq <;> (simp <;> grind)
private theorem cIXZ_cZZZ_anti : cmAdd8 (cmMul8 (cIXZ (F := F)) cZZZ) (cmMul8 cZZZ cIXZ) = fun _ _ => cZero := by
  rw [cIXZ, cZZZ, cmMul8_cKron3, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_u_cpI, cmMul2_cpZ_sq_u, cmMul2_cpX_cpZ_u, cmMul2_cpZ_cpX_u]
  funext i j; apply cpx_ext_eq <;> (simp <;> grind)
private theorem cXXX_cZZZ_anti_u : cmAdd8 (cmMul8 (cXXX (F := F)) cZZZ) (cmMul8 cZZZ cXXX) = fun _ _ => cZero := by
  rw [cXXX, cZZZ, cmMul8_cKron3, cmMul8_cKron3, cmMul2_cpX_cpZ_u, cmMul2_cpZ_cpX_u]
  funext i j; apply cpx_ext_eq <;> (simp <;> grind)

theorem tiltedTypeIRho_hermitian (a b u v : F) :
    IsHermitian (tiltedTypeIRho a b u v) := by
  dsimp only [IsHermitian]
  simp only [tiltedTypeIRho, cmId8_eq_cKron3, cIYI, cIXZ, cXXX, cZZZ,
             cmDagger8_scale, cmDagger8_add, cmDagger8_cKron3,
             cmDagger2_cpI, cmDagger2_cpX, cmDagger2_cpY, cmDagger2_cpZ]

theorem tiltedTypeIRho_trace (a b u v : F) :
    cmTr8 (tiltedTypeIRho a b u v) = cOne := by
  simp only [tiltedTypeIRho, cmId8_eq_cKron3, cIYI, cIXZ, cXXX, cZZZ,
             cmTr8_scale, cmTr8_add, cmTr8_cKron3,
             cmTr2_cpI_pub, cmTr2_cpX_pub, cmTr2_cpY_pub, cmTr2_cpZ_pub]
  apply cpx_ext_eq <;> (simp <;> grind)

theorem tiltedTypeIRho_ptMask (m : Fin 8) (a b u v : F) :
    cmPtMask m (tiltedTypeIRho a b u v) = tiltedTypeIRho (ptSignB m * a) b u v := by
  have hIYI : cmPtMask m (cIYI (F := F)) = cmScale8 (ptSignB m) cIYI := by
    rw [cIYI, cmPtMask_cKron3, cmTrans2_cpI, cmTrans2_cpY]
    revert m
    refine fin8_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (funext i j; apply cpx_ext_eq <;> (simp [ptSignB, cKron3, cKron2, cmScale8] <;> grind))
  have hI : cmPtMask m (cmId8 (F := F)) = cmId8 := by
    rw [cmId8_eq_cKron3, cmPtMask_cKron3, cmTrans2_cpI]; simp
  have hIXZ : cmPtMask m (cIXZ (F := F)) = cIXZ := by
    rw [cIXZ, cmPtMask_cKron3, cmTrans2_cpI, cmTrans2_cpX, cmTrans2_cpZ]; simp
  have hXXX : cmPtMask m (cXXX (F := F)) = cXXX := by
    rw [cXXX, cmPtMask_cKron3, cmTrans2_cpX]; simp
  have hZZZ : cmPtMask m (cZZZ (F := F)) = cZZZ := by
    rw [cZZZ, cmPtMask_cKron3, cmTrans2_cpZ]; simp
  simp only [tiltedTypeIRho, cmPtMask_scale, cmPtMask_add, hI, hIYI, hIXZ, hXXX, hZZZ]
  funext i j; apply cpx_ext_eq <;> (simp <;> grind)

theorem tiltedTypeIRho_projector (a b u v : F)
    (hnorm : a ^ 2 + b ^ 2 + u ^ 2 + v ^ 2 = 1) :
    cmScale8 (4 : F) (cmMul8 (tiltedTypeIRho a b u v) (tiltedTypeIRho a b u v)) = tiltedTypeIRho a b u v := by
  have e1 := fun i j => congrFun (congrFun (cIYI_cIXZ_anti (F := F)) i) j
  have e2 := fun i j => congrFun (congrFun (cIYI_cXXX_anti (F := F)) i) j
  have e3 := fun i j => congrFun (congrFun (cIYI_cZZZ_anti (F := F)) i) j
  have e4 := fun i j => congrFun (congrFun (cIXZ_cXXX_anti (F := F)) i) j
  have e5 := fun i j => congrFun (congrFun (cIXZ_cZZZ_anti (F := F)) i) j
  have e6 := fun i j => congrFun (congrFun (cXXX_cZZZ_anti_u (F := F)) i) j
  simp only [tiltedTypeIRho, cmMul8_scale_left, cmMul8_scale_right,
             cmMul8_add_left, cmMul8_add_right, cmMul8_id_left, cmMul8_id_right,
             cIYI_sq, cIXZ_sq, cXXX_sq_u, cZZZ_sq_u]
  funext i j
  have h1 := e1 i j; have h2 := e2 i j; have h3 := e3 i j
  have h4 := e4 i j; have h5 := e5 i j; have h6 := e6 i j
  simp only [cmAdd8, cAdd, cZero, Complex.mk.injEq] at h1 h2 h3 h4 h5 h6
  simp only [cmScale8, cmAdd8, cScale, cAdd, Complex.mk.injEq]
  constructor <;> grind

theorem tiltedTypeIRho_all_pt_projector (m : Fin 8) (a b u v : F)
    (hnorm : a ^ 2 + b ^ 2 + u ^ 2 + v ^ 2 = 1) :
    let M := cmPtMask m (tiltedTypeIRho a b u v)
    cmScale8 (4 : F) (cmMul8 M M) = M := by
  dsimp only
  rw [tiltedTypeIRho_ptMask]
  have hs : (ptSignB (F := F) m) ^ 2 = 1 := by
    revert m; refine fin8_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [ptSignB] <;> grind)
  exact tiltedTypeIRho_projector (ptSignB m * a) b u v (by
    have : (ptSignB m * a) ^ 2 = (ptSignB m) ^ 2 * a ^ 2 := by grind
    rw [this, hs]; grind)

theorem tiltedTypeIRho_isPPT (a b u v : F)
    (hnorm : a ^ 2 + b ^ 2 + u ^ 2 + v ^ 2 = 1) :
    IsPPT (tiltedTypeIRho a b u v) :=
  isPPT_of_hermitian_all_pt_projector _
    (tiltedTypeIRho_hermitian a b u v)
    (fun m => tiltedTypeIRho_all_pt_projector m a b u v hnorm)

/-- Exact Lorentz invariant Q = b^2 / 4 on the unit sphere a^2 + b^2 + u^2 + v^2 = 1. -/
theorem tiltedTypeIRho_lorentzQ (a b u v : F)
    (hnorm : a ^ 2 + b ^ 2 + u ^ 2 + v ^ 2 = 1) :
    cLorentzQ (tiltedTypeIRho a b u v) = cOfReal (b ^ 2 / 4) := by
  rw [cLorentzQ_eq_neg_cSpinBilin]
  simp only [tiltedTypeIRho, cmId8_eq_cKron3, cIYI, cIXZ, cXXX, cZZZ,
             cSpinBilin_scale_left, cSpinBilin_scale_right,
             cSpinBilin_add_left, cSpinBilin_add_right, cSpinBilin_cKron3,
             cSpin2_II, cSpin2_XX, cSpin2_YY, cSpin2_ZZ,
             cSpin2_IX, cSpin2_IY, cSpin2_IZ, cSpin2_XI, cSpin2_XY, cSpin2_XZ,
             cSpin2_YI, cSpin2_YX, cSpin2_YZ, cSpin2_ZI, cSpin2_ZX, cSpin2_ZY]
  apply cpx_ext_eq <;> (simp <;> grind)

/-- Non-LMM marginal on site B: trAC(tiltedTypeIRho) = (I + a Y) / 2, with Y-expectation a. -/
theorem tiltedTypeIRho_trAC (a b u v : F) :
    trAC (tiltedTypeIRho a b u v) =
      (fun i j => cScale ((1 : F) / 2) (cAdd (cpI i j) (cScale a (cpY i j)))) ∧
    cmTr2 (cmMul2 cpY (trAC (tiltedTypeIRho a b u v))) = cOfReal a := by
  have htr : trAC (tiltedTypeIRho a b u v) =
      (fun i j => cScale ((1 : F) / 2) (cAdd (cpI i j) (cScale a (cpY i j)))) := by
    simp only [tiltedTypeIRho, cmId8_eq_cKron3, cIYI, cIXZ, cXXX, cZZZ,
               trAC_scale, trAC_add, trAC_cKron3,
               cmTr2_cpI_pub, cmTr2_cpX_pub, cmTr2_cpZ_pub]
    funext i j; revert i j
    refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (apply cpx_ext_eq <;> (simp <;> grind))
  refine ⟨htr, ?_⟩
  rw [htr]
  apply cpx_ext_eq <;> (simp <;> grind)

/-- Full IsSeparable necessity for the non-LMM Type I tilted family via finite-mixture variance:
    IsSeparable (tiltedTypeINoisy t a b u v) -> t^2 * (a^2 + b^2 + (|u| + |v|)^2) <= 1. -/
theorem tiltedTypeI_separable_necessity (t a b u v : F)
    (hsep : IsSeparable (tiltedTypeINoisy t a b u v)) :
    t ^ 2 * (a ^ 2 + b ^ 2 + (fAbs u + fAbs v) ^ 2) ≤ 1 := by
  rcases hsep with ⟨mix, hmix⟩
  let su : F := by classical exact if (0 : F) ≤ u then 1 else -1
  let sv : F := by classical exact if (0 : F) ≤ v then 1 else -1
  have hsu2 : su ^ 2 = 1 := by dsimp only [su]; by_cases h : (0 : F) ≤ u <;> simp [h] <;> grind
  have hsv2 : sv ^ 2 = 1 := by dsimp only [sv]; by_cases h : (0 : F) ≤ v <;> simp [h] <;> grind
  have hsuu : su * u = fAbs u := by
    dsimp only [su]; by_cases h : (0 : F) ≤ u
    · simp only [h, ↓reduceIte, fAbs_of_nonneg h]; grind
    · simp only [h, ↓reduceIte, fAbs_of_neg h]; grind
  have hsvv : sv * v = fAbs v := by
    dsimp only [sv]; by_cases h : (0 : F) ≤ v
    · simp only [h, ↓reduceIte, fAbs_of_nonneg h]; grind
    · simp only [h, ↓reduceIte, fAbs_of_neg h]; grind
  -- Observable 1: cIYI
  have h1_prod : ∀ p : ProdState F, (cmTr8 (cmMul8 (cIYI (F := F)) p.toMat)).re = p.b.y := by
    intro p
    simp only [ProdState.toMat, prodRhoComplex, cIYI, cmMul8_scale_right, cmMul8_cKron3,
               cmTr8_scale, cmTr8_cKron3, cmTr2_cpI_cBloch_pub, cmTr2_cpY_cBloch_pub]
    simp; grind
  have h1_rho : (cmTr8 (cmMul8 (cIYI (F := F)) (tiltedTypeINoisy t a b u v))).re = t * a := by
    have htr_IYI : cmTr8 (cIYI (F := F)) = cZero := by rw [cIYI, cmTr8_cKron3, cmTr2_cpY_pub]; simp
    have htr_12 : cmTr8 (cmMul8 (cIYI (F := F)) cIXZ) = cZero := by
      rw [cIYI, cIXZ, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_cpY_cpX_u, cmTr8_cKron3]; simp
    have htr_13 : cmTr8 (cmMul8 (cIYI (F := F)) cXXX) = cZero := by
      rw [cIYI, cXXX, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_cpY_cpX_u, cmTr8_cKron3]; simp
    have htr_14 : cmTr8 (cmMul8 (cIYI (F := F)) cZZZ) = cZero := by
      rw [cIYI, cZZZ, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_cpY_cpZ_u, cmTr8_cKron3]; simp
    simp only [tiltedTypeINoisy, tiltedTypeIRho, cmMul8_scale_right, cmMul8_add_right,
               cmMul8_id_right, cIYI_sq, cmTr8_scale, cmTr8_add,
               htr_IYI, cmTr8_cmId8_u, htr_12, htr_13, htr_14]
    simp; grind
  -- Observable 2: cIXZ
  have h2_prod : ∀ p : ProdState F, (cmTr8 (cmMul8 (cIXZ (F := F)) p.toMat)).re = p.b.x * p.c.z := by
    intro p
    simp only [ProdState.toMat, prodRhoComplex, cIXZ, cmMul8_scale_right, cmMul8_cKron3,
               cmTr8_scale, cmTr8_cKron3, cmTr2_cpI_cBloch_pub, cmTr2_cpX_cBloch_pub, cmTr2_cpZ_cBloch_pub]
    simp; grind
  have h2_rho : (cmTr8 (cmMul8 (cIXZ (F := F)) (tiltedTypeINoisy t a b u v))).re = t * b := by
    have htr_IXZ : cmTr8 (cIXZ (F := F)) = cZero := by rw [cIXZ, cmTr8_cKron3, cmTr2_cpX_pub]; simp
    have htr_21 : cmTr8 (cmMul8 (cIXZ (F := F)) cIYI) = cZero := by
      rw [cIXZ, cIYI, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_cpX_cpY_u, cmTr8_cKron3]; simp
    have htr_23 : cmTr8 (cmMul8 (cIXZ (F := F)) cXXX) = cZero := by
      rw [cIXZ, cXXX, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_cpX_sq_u, cmMul2_cpZ_cpX_u, cmTr8_cKron3]; simp
    have htr_24 : cmTr8 (cmMul8 (cIXZ (F := F)) cZZZ) = cZero := by
      rw [cIXZ, cZZZ, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_cpX_cpZ_u, cmMul2_cpZ_sq_u, cmTr8_cKron3]; simp
    simp only [tiltedTypeINoisy, tiltedTypeIRho, cmMul8_scale_right, cmMul8_add_right,
               cmMul8_id_right, cIXZ_sq, cmTr8_scale, cmTr8_add,
               htr_IXZ, cmTr8_cmId8_u, htr_21, htr_23, htr_24]
    simp; grind
  -- Observable 3: su * cXXX + sv * cZZZ
  let W3 : CMat 8 F := cmAdd8 (cmScale8 su cXXX) (cmScale8 sv cZZZ)
  have h3_prod : ∀ p : ProdState F,
      (cmTr8 (cmMul8 W3 p.toMat)).re =
        su * p.a.x * p.b.x * p.c.x + sv * p.a.z * p.b.z * p.c.z := by
    intro p
    simp only [W3, ProdState.toMat, prodRhoComplex, cXXX, cZZZ,
               cmMul8_add_left, cmMul8_scale_left, cmMul8_scale_right, cmMul8_cKron3,
               cmTr8_add, cmTr8_scale, cmTr8_cKron3, cmTr2_cpX_cBloch_pub, cmTr2_cpZ_cBloch_pub]
    simp; grind
  have h3_rho : (cmTr8 (cmMul8 W3 (tiltedTypeINoisy t a b u v))).re = t * (fAbs u + fAbs v) := by
    have htr_X : cmTr8 (cXXX (F := F)) = cZero := by rw [cXXX, cmTr8_cKron3, cmTr2_cpX_pub]; simp
    have htr_Z : cmTr8 (cZZZ (F := F)) = cZero := by rw [cZZZ, cmTr8_cKron3, cmTr2_cpZ_pub]; simp
    have htr_X1 : cmTr8 (cmMul8 (cXXX (F := F)) cIYI) = cZero := by
      rw [cXXX, cIYI, cmMul8_cKron3, cmMul2_u_cpI, cmMul2_cpX_cpY_u, cmTr8_cKron3]; simp
    have htr_X2 : cmTr8 (cmMul8 (cXXX (F := F)) cIXZ) = cZero := by
      rw [cXXX, cIXZ, cmMul8_cKron3, cmMul2_u_cpI, cmMul2_cpX_sq_u, cmMul2_cpX_cpZ_u, cmTr8_cKron3]; simp
    have htr_XZ : cmTr8 (cmMul8 (cXXX (F := F)) cZZZ) = cZero := by
      rw [cXXX, cZZZ, cmMul8_cKron3, cmMul2_cpX_cpZ_u, cmTr8_cKron3]; simp
    have htr_Z1 : cmTr8 (cmMul8 (cZZZ (F := F)) cIYI) = cZero := by
      rw [cZZZ, cIYI, cmMul8_cKron3, cmMul2_u_cpI, cmMul2_cpZ_cpY_u, cmTr8_cKron3]; simp
    have htr_Z2 : cmTr8 (cmMul8 (cZZZ (F := F)) cIXZ) = cZero := by
      rw [cZZZ, cIXZ, cmMul8_cKron3, cmMul2_u_cpI, cmMul2_cpZ_cpX_u, cmMul2_cpZ_sq_u, cmTr8_cKron3]; simp
    have htr_ZX : cmTr8 (cmMul8 (cZZZ (F := F)) cXXX) = cZero := by
      rw [cZZZ, cXXX, cmMul8_cKron3, cmMul2_cpZ_cpX_u, cmTr8_cKron3]; simp
    simp only [W3, tiltedTypeINoisy, tiltedTypeIRho,
               cmMul8_add_left, cmMul8_scale_left, cmMul8_scale_right, cmMul8_add_right,
               cmMul8_id_right, cXXX_sq_u, cZZZ_sq_u, cmTr8_scale, cmTr8_add,
               htr_X, htr_Z, cmTr8_cmId8_u, htr_X1, htr_X2, htr_XZ, htr_Z1, htr_Z2, htr_ZX]
    simp only [cOfReal, cZero, cAdd, cScale]
    have hsu' : su * (t * u) = t * fAbs u := by rw [show su * (t * u) = t * (su * u) by grind, hsuu]
    have hsv' : sv * (t * v) = t * fAbs v := by rw [show sv * (t * v) = t * (sv * v) by grind, hsvv]
    grind
  -- Finite-mixture Cauchy-Schwarz on the 3 observables
  let f1 : ProdState F → F := fun p => (cmTr8 (cmMul8 cIYI p.toMat)).re
  let f2 : ProdState F → F := fun p => (cmTr8 (cmMul8 cIXZ p.toMat)).re
  let f3 : ProdState F → F := fun p => (cmTr8 (cmMul8 W3 p.toMat)).re
  have hs1 : weightedRealSum f1 mix.terms = t * a := by
    have h := convexMixture_tr_eval cIYI mix
    rw [hmix] at h
    have hre := congrArg Complex.re h
    rw [h1_rho, weightedTraceSum_re_eq_realSum] at hre
    exact hre.symm
  have hs2 : weightedRealSum f2 mix.terms = t * b := by
    have h := convexMixture_tr_eval cIXZ mix
    rw [hmix] at h
    have hre := congrArg Complex.re h
    rw [h2_rho, weightedTraceSum_re_eq_realSum] at hre
    exact hre.symm
  have hs3 : weightedRealSum f3 mix.terms = t * (fAbs u + fAbs v) := by
    have h := convexMixture_tr_eval W3 mix
    rw [hmix] at h
    have hre := congrArg Complex.re h
    rw [h3_rho, weightedTraceSum_re_eq_realSum] at hre
    exact hre.symm
  have hcs1 := weightedRealSum_sq_le f1 mix.terms mix.weights_nonneg
  have hcs2 := weightedRealSum_sq_le f2 mix.terms mix.weights_nonneg
  have hcs3 := weightedRealSum_sq_le f3 mix.terms mix.weights_nonneg
  rw [mix.sum_weights_eq_one, hs1] at hcs1
  rw [mix.sum_weights_eq_one, hs2] at hcs2
  rw [mix.sum_weights_eq_one, hs3] at hcs3
  have hpt : ∀ p : ProdState F, f1 p ^ 2 + f2 p ^ 2 + f3 p ^ 2 ≤ 1 := by
    intro p
    dsimp only [f1, f2, f3]
    rw [h1_prod p, h2_prod p, h3_prod p]
    have hA := p.a.norm_le; have hB := p.b.norm_le; have hC := p.c.norm_le
    have hcsA := cauchy_schwarz_2d p.a.x p.a.z (su * p.b.x * p.c.x) (sv * p.b.z * p.c.z)
    have haxz : p.a.x ^ 2 + p.a.z ^ 2 ≤ 1 := by have := sq_nonneg p.a.y; grind
    have hsu_bc : (su * p.b.x * p.c.x) ^ 2 + (sv * p.b.z * p.c.z) ^ 2 =
        p.b.x ^ 2 * p.c.x ^ 2 + p.b.z ^ 2 * p.c.z ^ 2 := by
      have e1 : (su * p.b.x * p.c.x) ^ 2 = su ^ 2 * p.b.x ^ 2 * p.c.x ^ 2 := by grind
      have e2 : (sv * p.b.z * p.c.z) ^ 2 = sv ^ 2 * p.b.z ^ 2 * p.c.z ^ 2 := by grind
      rw [e1, e2, hsu2, hsv2]; grind
    have hbc_nn : (0 : F) ≤ p.b.x ^ 2 * p.c.x ^ 2 + p.b.z ^ 2 * p.c.z ^ 2 := by
      have := mul_nonneg_of_nonneg (sq_nonneg p.b.x) (sq_nonneg p.c.x)
      have := mul_nonneg_of_nonneg (sq_nonneg p.b.z) (sq_nonneg p.c.z)
      grind
    have hf3_le : (su * p.a.x * p.b.x * p.c.x + sv * p.a.z * p.b.z * p.c.z) ^ 2 ≤
        p.b.x ^ 2 * p.c.x ^ 2 + p.b.z ^ 2 * p.c.z ^ 2 := by
      rw [hsu_bc] at hcsA
      have hm := mul_le_mul_of_nonneg_right haxz hbc_nn
      grind
    have hczx : p.c.z ^ 2 + p.c.x ^ 2 ≤ 1 := by have := sq_nonneg p.c.y; grind
    have hcz1 : p.c.z ^ 2 ≤ 1 := by have := sq_nonneg p.c.x; have := sq_nonneg p.c.y; grind
    have hbx_term := mul_le_mul_of_nonneg_left hczx (sq_nonneg p.b.x)
    have hbz_term := mul_le_mul_of_nonneg_left hcz1 (sq_nonneg p.b.z)
    grind
  have hsum_le : weightedRealSum (fun p => f1 p ^ 2 + f2 p ^ 2 + f3 p ^ 2) mix.terms ≤ 1 := by
    have h := weightedRealSum_le (fun p => f1 p ^ 2 + f2 p ^ 2 + f3 p ^ 2) (fun _ => 1)
      mix.terms mix.weights_nonneg (fun e _ => hpt e.2)
    rw [weightedRealSum_const, mix.sum_weights_eq_one] at h
    grind
  have hadd : weightedRealSum (fun p => f1 p ^ 2 + f2 p ^ 2 + f3 p ^ 2) mix.terms =
      weightedRealSum (fun p => f1 p ^ 2) mix.terms +
      weightedRealSum (fun p => f2 p ^ 2) mix.terms +
      weightedRealSum (fun p => f3 p ^ 2) mix.terms := by
    rw [weightedRealSum_add, weightedRealSum_add]
  grind

/-! ### Section 3: Type II Case 2 Non-LMM 1-Boost Projector -/

@[simp] def cYII : CMat 8 F := cKron3 cpY cpI cpI

/-- Type II Case 2 non-LMM 1-boost projector: rho(a, u, v) = (I + a YII + u XXX + v ZZZ) / 8. -/
@[simp] def case2TypeIIRho (a u v : F) : CMat 8 F :=
  cmScale8 ((1 : F) / 8)
    (cmAdd8 cmId8
      (cmAdd8 (cmScale8 a cYII)
        (cmAdd8 (cmScale8 u cXXX) (cmScale8 v cZZZ))))

/-- Noisy Type II Case 2 state. -/
@[simp] def case2TypeIINoisy (t a u v : F) : CMat 8 F :=
  case2TypeIIRho (t * a) (t * u) (t * v)

/-- Sign of partial transpose on site A (bit 2, value 4). -/
@[simp] def ptSignA (m : Fin 8) : F :=
  if m.val &&& 4 ≠ 0 then -1 else 1

private theorem cYII_sq : cmMul8 (cYII (F := F)) cYII = cmId8 := by
  rw [cYII, cmMul8_cKron3, cmMul2_cpY_sq_u, cmMul2_cpI_u, cmId8_eq_cKron3]
private theorem cYII_cXXX_anti : cmAdd8 (cmMul8 (cYII (F := F)) cXXX) (cmMul8 cXXX cYII) = fun _ _ => cZero := by
  rw [cYII, cXXX, cmMul8_cKron3, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_u_cpI, cmMul2_cpY_cpX_u, cmMul2_cpX_cpY_u]
  funext i j; apply cpx_ext_eq <;> (simp <;> grind)
private theorem cYII_cZZZ_anti : cmAdd8 (cmMul8 (cYII (F := F)) cZZZ) (cmMul8 cZZZ cYII) = fun _ _ => cZero := by
  rw [cYII, cZZZ, cmMul8_cKron3, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_u_cpI, cmMul2_cpY_cpZ_u, cmMul2_cpZ_cpY_u]
  funext i j; apply cpx_ext_eq <;> (simp <;> grind)

theorem case2TypeIIRho_hermitian (a u v : F) :
    IsHermitian (case2TypeIIRho a u v) := by
  dsimp only [IsHermitian]
  simp only [case2TypeIIRho, cmId8_eq_cKron3, cYII, cXXX, cZZZ,
             cmDagger8_scale, cmDagger8_add, cmDagger8_cKron3,
             cmDagger2_cpI, cmDagger2_cpX, cmDagger2_cpY, cmDagger2_cpZ]

theorem case2TypeIIRho_trace (a u v : F) :
    cmTr8 (case2TypeIIRho a u v) = cOne := by
  simp only [case2TypeIIRho, cmId8_eq_cKron3, cYII, cXXX, cZZZ,
             cmTr8_scale, cmTr8_add, cmTr8_cKron3,
             cmTr2_cpI_pub, cmTr2_cpX_pub, cmTr2_cpY_pub, cmTr2_cpZ_pub]
  apply cpx_ext_eq <;> (simp <;> grind)

theorem case2TypeIIRho_ptMask (m : Fin 8) (a u v : F) :
    cmPtMask m (case2TypeIIRho a u v) = case2TypeIIRho (ptSignA m * a) u v := by
  have hYII : cmPtMask m (cYII (F := F)) = cmScale8 (ptSignA m) cYII := by
    rw [cYII, cmPtMask_cKron3, cmTrans2_cpI, cmTrans2_cpY]
    revert m
    refine fin8_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (funext i j; apply cpx_ext_eq <;> (simp [ptSignA, cKron3, cKron2, cmScale8] <;> grind))
  have hI : cmPtMask m (cmId8 (F := F)) = cmId8 := by
    rw [cmId8_eq_cKron3, cmPtMask_cKron3, cmTrans2_cpI]; simp
  have hXXX : cmPtMask m (cXXX (F := F)) = cXXX := by
    rw [cXXX, cmPtMask_cKron3, cmTrans2_cpX]; simp
  have hZZZ : cmPtMask m (cZZZ (F := F)) = cZZZ := by
    rw [cZZZ, cmPtMask_cKron3, cmTrans2_cpZ]; simp
  simp only [case2TypeIIRho, cmPtMask_scale, cmPtMask_add, hI, hYII, hXXX, hZZZ]
  funext i j; apply cpx_ext_eq <;> (simp <;> grind)

theorem case2TypeIIRho_projector (a u v : F) (hnorm : a ^ 2 + u ^ 2 + v ^ 2 = 1) :
    cmScale8 (4 : F) (cmMul8 (case2TypeIIRho a u v) (case2TypeIIRho a u v)) = case2TypeIIRho a u v := by
  have e1 := fun i j => congrFun (congrFun (cYII_cXXX_anti (F := F)) i) j
  have e2 := fun i j => congrFun (congrFun (cYII_cZZZ_anti (F := F)) i) j
  have e3 := fun i j => congrFun (congrFun (cXXX_cZZZ_anti_u (F := F)) i) j
  simp only [case2TypeIIRho, cmMul8_scale_left, cmMul8_scale_right,
             cmMul8_add_left, cmMul8_add_right, cmMul8_id_left, cmMul8_id_right,
             cYII_sq, cXXX_sq_u, cZZZ_sq_u]
  funext i j
  have h1 := e1 i j; have h2 := e2 i j; have h3 := e3 i j
  simp only [cmAdd8, cAdd, cZero, Complex.mk.injEq] at h1 h2 h3
  simp only [cmScale8, cmAdd8, cScale, cAdd, Complex.mk.injEq]
  constructor <;> grind

theorem case2TypeIIRho_all_pt_projector (m : Fin 8) (a u v : F)
    (hnorm : a ^ 2 + u ^ 2 + v ^ 2 = 1) :
    let M := cmPtMask m (case2TypeIIRho a u v)
    cmScale8 (4 : F) (cmMul8 M M) = M := by
  dsimp only
  rw [case2TypeIIRho_ptMask]
  have hs : (ptSignA (F := F) m) ^ 2 = 1 := by
    revert m; refine fin8_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [ptSignA] <;> grind)
  exact case2TypeIIRho_projector (ptSignA m * a) u v (by
    have : (ptSignA m * a) ^ 2 = (ptSignA m) ^ 2 * a ^ 2 := by grind
    rw [this, hs]; grind)

theorem case2TypeIIRho_isPPT (a u v : F) (hnorm : a ^ 2 + u ^ 2 + v ^ 2 = 1) :
    IsPPT (case2TypeIIRho a u v) :=
  isPPT_of_hermitian_all_pt_projector _
    (case2TypeIIRho_hermitian a u v)
    (fun m => case2TypeIIRho_all_pt_projector m a u v hnorm)

/-- Exact Type II invariant Q = 0 on the unit sphere a^2 + u^2 + v^2 = 1. -/
theorem case2TypeIIRho_lorentzQ (a u v : F) (hnorm : a ^ 2 + u ^ 2 + v ^ 2 = 1) :
    cLorentzQ (case2TypeIIRho a u v) = cZero := by
  rw [cLorentzQ_eq_neg_cSpinBilin]
  simp only [case2TypeIIRho, cmId8_eq_cKron3, cYII, cXXX, cZZZ,
             cSpinBilin_scale_left, cSpinBilin_scale_right,
             cSpinBilin_add_left, cSpinBilin_add_right, cSpinBilin_cKron3,
             cSpin2_II, cSpin2_XX, cSpin2_YY, cSpin2_ZZ,
             cSpin2_IX, cSpin2_IY, cSpin2_IZ, cSpin2_XI, cSpin2_XY, cSpin2_XZ,
             cSpin2_YI, cSpin2_YX, cSpin2_YZ, cSpin2_ZI, cSpin2_ZX, cSpin2_ZY]
  apply cpx_ext_eq <;> (simp <;> grind)

/-- Non-LMM marginal on site A: trBC(case2TypeIIRho) = (I + a Y) / 2, with Y-expectation a. -/
theorem case2TypeIIRho_trBC (a u v : F) :
    trBC (case2TypeIIRho a u v) =
      (fun i j => cScale ((1 : F) / 2) (cAdd (cpI i j) (cScale a (cpY i j)))) ∧
    cmTr2 (cmMul2 cpY (trBC (case2TypeIIRho a u v))) = cOfReal a := by
  have htr : trBC (case2TypeIIRho a u v) =
      (fun i j => cScale ((1 : F) / 2) (cAdd (cpI i j) (cScale a (cpY i j)))) := by
    simp only [case2TypeIIRho, cmId8_eq_cKron3, cYII, cXXX, cZZZ,
               trBC_scale, trBC_add, trBC_cKron3,
               cmTr2_cpI_pub, cmTr2_cpX_pub, cmTr2_cpZ_pub]
    funext i j; revert i j
    refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (apply cpx_ext_eq <;> (simp <;> grind))
  refine ⟨htr, ?_⟩
  rw [htr]
  apply cpx_ext_eq <;> (simp <;> grind)

/-- Full IsSeparable necessity for Type II Case 2 via finite-mixture variance:
    IsSeparable (case2TypeIINoisy t a u v) -> t^2 * (a^2 + (|u| + |v|)^2) <= 1. -/
theorem case2TypeII_separable_necessity (t a u v : F)
    (hsep : IsSeparable (case2TypeIINoisy t a u v)) :
    t ^ 2 * (a ^ 2 + (fAbs u + fAbs v) ^ 2) ≤ 1 := by
  rcases hsep with ⟨mix, hmix⟩
  let su : F := by classical exact if (0 : F) ≤ u then 1 else -1
  let sv : F := by classical exact if (0 : F) ≤ v then 1 else -1
  have hsu2 : su ^ 2 = 1 := by dsimp only [su]; by_cases h : (0 : F) ≤ u <;> simp [h] <;> grind
  have hsv2 : sv ^ 2 = 1 := by dsimp only [sv]; by_cases h : (0 : F) ≤ v <;> simp [h] <;> grind
  have hsuu : su * u = fAbs u := by
    dsimp only [su]; by_cases h : (0 : F) ≤ u
    · simp only [h, ↓reduceIte, fAbs_of_nonneg h]; grind
    · simp only [h, ↓reduceIte, fAbs_of_neg h]; grind
  have hsvv : sv * v = fAbs v := by
    dsimp only [sv]; by_cases h : (0 : F) ≤ v
    · simp only [h, ↓reduceIte, fAbs_of_nonneg h]; grind
    · simp only [h, ↓reduceIte, fAbs_of_neg h]; grind
  have h1_prod : ∀ p : ProdState F, (cmTr8 (cmMul8 (cYII (F := F)) p.toMat)).re = p.a.y := by
    intro p
    simp only [ProdState.toMat, prodRhoComplex, cYII, cmMul8_scale_right, cmMul8_cKron3,
               cmTr8_scale, cmTr8_cKron3, cmTr2_cpI_cBloch_pub, cmTr2_cpY_cBloch_pub]
    simp; grind
  have h1_rho : (cmTr8 (cmMul8 (cYII (F := F)) (case2TypeIINoisy t a u v))).re = t * a := by
    have htr_YII : cmTr8 (cYII (F := F)) = cZero := by rw [cYII, cmTr8_cKron3, cmTr2_cpY_pub]; simp
    have htr_YX : cmTr8 (cmMul8 (cYII (F := F)) cXXX) = cZero := by
      rw [cYII, cXXX, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_cpY_cpX_u, cmTr8_cKron3]; simp
    have htr_YZ : cmTr8 (cmMul8 (cYII (F := F)) cZZZ) = cZero := by
      rw [cYII, cZZZ, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_cpY_cpZ_u, cmTr8_cKron3]; simp
    simp only [case2TypeIINoisy, case2TypeIIRho, cmMul8_scale_right, cmMul8_add_right,
               cmMul8_id_right, cYII_sq, cmTr8_scale, cmTr8_add,
               htr_YII, cmTr8_cmId8_u, htr_YX, htr_YZ]
    simp; grind
  let W2 : CMat 8 F := cmAdd8 (cmScale8 su cXXX) (cmScale8 sv cZZZ)
  have h2_prod : ∀ p : ProdState F,
      (cmTr8 (cmMul8 W2 p.toMat)).re =
        su * p.a.x * p.b.x * p.c.x + sv * p.a.z * p.b.z * p.c.z := by
    intro p
    simp only [W2, ProdState.toMat, prodRhoComplex, cXXX, cZZZ,
               cmMul8_add_left, cmMul8_scale_left, cmMul8_scale_right, cmMul8_cKron3,
               cmTr8_add, cmTr8_scale, cmTr8_cKron3, cmTr2_cpX_cBloch_pub, cmTr2_cpZ_cBloch_pub]
    simp; grind
  have h2_rho : (cmTr8 (cmMul8 W2 (case2TypeIINoisy t a u v))).re = t * (fAbs u + fAbs v) := by
    have htr_X : cmTr8 (cXXX (F := F)) = cZero := by rw [cXXX, cmTr8_cKron3, cmTr2_cpX_pub]; simp
    have htr_Z : cmTr8 (cZZZ (F := F)) = cZero := by rw [cZZZ, cmTr8_cKron3, cmTr2_cpZ_pub]; simp
    have htr_XY : cmTr8 (cmMul8 (cXXX (F := F)) cYII) = cZero := by
      rw [cXXX, cYII, cmMul8_cKron3, cmMul2_u_cpI, cmMul2_cpX_cpY_u, cmTr8_cKron3]; simp
    have htr_XZ : cmTr8 (cmMul8 (cXXX (F := F)) cZZZ) = cZero := by
      rw [cXXX, cZZZ, cmMul8_cKron3, cmMul2_cpX_cpZ_u, cmTr8_cKron3]; simp
    have htr_ZY : cmTr8 (cmMul8 (cZZZ (F := F)) cYII) = cZero := by
      rw [cZZZ, cYII, cmMul8_cKron3, cmMul2_u_cpI, cmMul2_cpZ_cpY_u, cmTr8_cKron3]; simp
    have htr_ZX : cmTr8 (cmMul8 (cZZZ (F := F)) cXXX) = cZero := by
      rw [cZZZ, cXXX, cmMul8_cKron3, cmMul2_cpZ_cpX_u, cmTr8_cKron3]; simp
    simp only [W2, case2TypeIINoisy, case2TypeIIRho,
               cmMul8_add_left, cmMul8_scale_left, cmMul8_scale_right, cmMul8_add_right,
               cmMul8_id_right, cXXX_sq_u, cZZZ_sq_u, cmTr8_scale, cmTr8_add,
               htr_X, htr_Z, cmTr8_cmId8_u, htr_XY, htr_XZ, htr_ZY, htr_ZX]
    simp only [cOfReal, cZero, cAdd, cScale]
    have hsu' : su * (t * u) = t * fAbs u := by rw [show su * (t * u) = t * (su * u) by grind, hsuu]
    have hsv' : sv * (t * v) = t * fAbs v := by rw [show sv * (t * v) = t * (sv * v) by grind, hsvv]
    grind
  let f1 : ProdState F → F := fun p => (cmTr8 (cmMul8 cYII p.toMat)).re
  let f2 : ProdState F → F := fun p => (cmTr8 (cmMul8 W2 p.toMat)).re
  have hs1 : weightedRealSum f1 mix.terms = t * a := by
    have h := convexMixture_tr_eval cYII mix; rw [hmix] at h
    have hre := congrArg Complex.re h; rw [h1_rho, weightedTraceSum_re_eq_realSum] at hre; exact hre.symm
  have hs2 : weightedRealSum f2 mix.terms = t * (fAbs u + fAbs v) := by
    have h := convexMixture_tr_eval W2 mix; rw [hmix] at h
    have hre := congrArg Complex.re h; rw [h2_rho, weightedTraceSum_re_eq_realSum] at hre; exact hre.symm
  have hcs1 := weightedRealSum_sq_le f1 mix.terms mix.weights_nonneg
  have hcs2 := weightedRealSum_sq_le f2 mix.terms mix.weights_nonneg
  rw [mix.sum_weights_eq_one, hs1] at hcs1
  rw [mix.sum_weights_eq_one, hs2] at hcs2
  have hpt : ∀ p : ProdState F, f1 p ^ 2 + f2 p ^ 2 ≤ 1 := by
    intro p
    dsimp only [f1, f2]
    rw [h1_prod p, h2_prod p]
    have hA := p.a.norm_le; have hB := p.b.norm_le; have hC := p.c.norm_le
    have hcsA := cauchy_schwarz_2d p.a.x p.a.z (su * p.b.x * p.c.x) (sv * p.b.z * p.c.z)
    have hsu_bc : (su * p.b.x * p.c.x) ^ 2 + (sv * p.b.z * p.c.z) ^ 2 =
        p.b.x ^ 2 * p.c.x ^ 2 + p.b.z ^ 2 * p.c.z ^ 2 := by
      have e1 : (su * p.b.x * p.c.x) ^ 2 = su ^ 2 * p.b.x ^ 2 * p.c.x ^ 2 := by grind
      have e2 : (sv * p.b.z * p.c.z) ^ 2 = sv ^ 2 * p.b.z ^ 2 * p.c.z ^ 2 := by grind
      rw [e1, e2, hsu2, hsv2]; grind
    have hcx1 : p.c.x ^ 2 ≤ 1 := by have := sq_nonneg p.c.z; have := sq_nonneg p.c.y; grind
    have hcz1 : p.c.z ^ 2 ≤ 1 := by have := sq_nonneg p.c.x; have := sq_nonneg p.c.y; grind
    have hbc_le1 : p.b.x ^ 2 * p.c.x ^ 2 + p.b.z ^ 2 * p.c.z ^ 2 ≤ 1 := by
      have hm1 := mul_le_mul_of_nonneg_left hcx1 (sq_nonneg p.b.x)
      have hm2 := mul_le_mul_of_nonneg_left hcz1 (sq_nonneg p.b.z)
      have hby := sq_nonneg p.b.y
      grind
    rw [hsu_bc] at hcsA
    have haxz_nn : (0 : F) ≤ p.a.x ^ 2 + p.a.z ^ 2 := by
      have := sq_nonneg p.a.x; have := sq_nonneg p.a.z; grind
    have hm := mul_le_mul_of_nonneg_left hbc_le1 haxz_nn
    grind
  have hsum_le : weightedRealSum (fun p => f1 p ^ 2 + f2 p ^ 2) mix.terms ≤ 1 := by
    have h := weightedRealSum_le (fun p => f1 p ^ 2 + f2 p ^ 2) (fun _ => 1)
      mix.terms mix.weights_nonneg (fun e _ => hpt e.2)
    rw [weightedRealSum_const, mix.sum_weights_eq_one] at h
    grind
  rw [weightedRealSum_add] at hsum_le
  grind

/-! ### Section 4: Type II Case 3 Non-LMM 3-Boost Projector, Exact Quartic Criterion,
    Calculus-Free Cubic Minimizer, & Concrete k = 7/6 DPS-Gap Entanglement -/

@[simp] def cZII : CMat 8 F := cKron3 cpZ cpI cpI
@[simp] def cIZI : CMat 8 F := cKron3 cpI cpZ cpI
@[simp] def cIIZ : CMat 8 F := cKron3 cpI cpI cpZ
@[simp] def cDiagD : CMat 8 F := cmSub8 (cmAdd8 cZII (cmAdd8 cIZI cIIZ)) cZZZ

/-- Type II Case 3 non-LMM 3-boost projector:
    rho(a, u, v) = (I + a*(ZII + IZI + IIZ - ZZZ) + u*XXX + v*YYY) / 8. -/
@[simp] def case3TypeIIRho (a u v : F) : CMat 8 F :=
  cmScale8 ((1 : F) / 8)
    (cmAdd8 cmId8
      (cmAdd8 (cmScale8 a cDiagD)
        (cmAdd8 (cmScale8 u cXXX) (cmScale8 v cYYY))))

/-- Noisy Type II Case 3 state. -/
@[simp] def case3TypeIINoisy (t a u v : F) : CMat 8 F :=
  case3TypeIIRho (t * a) (t * u) (t * v)

private theorem cYYY_sq_u : cmMul8 (cYYY (F := F)) cYYY = cmId8 := by
  rw [cYYY, cmMul8_cKron3, cmMul2_cpY_sq_u, cmId8_eq_cKron3]

private theorem cXXX_cYYY_anti_u : cmAdd8 (cmMul8 (cXXX (F := F)) cYYY) (cmMul8 cYYY cXXX) = fun _ _ => cZero := by
  rw [cXXX, cYYY, cmMul8_cKron3, cmMul8_cKron3, cmMul2_cpX_cpY_u, cmMul2_cpY_cpX_u]
  funext i j; apply cpx_ext_eq <;> (simp <;> grind)

private theorem cDiagD_sq : cmMul8 (cDiagD (F := F)) cDiagD = cmScale8 (4 : F) cmId8 := by
  have h1 : cmMul8 (cZII (F := F)) cZII = cmId8 := by simp only [cZII, cmMul8_cKron3, cmMul2_cpZ_sq_u, cmMul2_cpI_u, cmId8_eq_cKron3]
  have h2 : cmMul8 (cIZI (F := F)) cIZI = cmId8 := by simp only [cIZI, cmMul8_cKron3, cmMul2_cpZ_sq_u, cmMul2_cpI_u, cmId8_eq_cKron3]
  have h3 : cmMul8 (cIIZ (F := F)) cIIZ = cmId8 := by simp only [cIIZ, cmMul8_cKron3, cmMul2_cpZ_sq_u, cmMul2_cpI_u, cmId8_eq_cKron3]
  have h12 : cmMul8 (cZII (F := F)) cIZI = cKron3 cpZ cpZ cpI := by simp only [cZII, cIZI, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_u_cpI]
  have h21 : cmMul8 (cIZI (F := F)) cZII = cKron3 cpZ cpZ cpI := by simp only [cIZI, cZII, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_u_cpI]
  have h34 : cmMul8 (cIIZ (F := F)) cZZZ = cKron3 cpZ cpZ cpI := by simp only [cIIZ, cZZZ, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_cpZ_sq_u]
  have h43 : cmMul8 (cZZZ (F := F)) cIIZ = cKron3 cpZ cpZ cpI := by simp only [cZZZ, cIIZ, cmMul8_cKron3, cmMul2_u_cpI, cmMul2_cpZ_sq_u]
  have h13 : cmMul8 (cZII (F := F)) cIIZ = cKron3 cpZ cpI cpZ := by simp only [cZII, cIIZ, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_u_cpI]
  have h31 : cmMul8 (cIIZ (F := F)) cZII = cKron3 cpZ cpI cpZ := by simp only [cIIZ, cZII, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_u_cpI]
  have h24 : cmMul8 (cIZI (F := F)) cZZZ = cKron3 cpZ cpI cpZ := by simp only [cIZI, cZZZ, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_cpZ_sq_u]
  have h42 : cmMul8 (cZZZ (F := F)) cIZI = cKron3 cpZ cpI cpZ := by simp only [cZZZ, cIZI, cmMul8_cKron3, cmMul2_u_cpI, cmMul2_cpZ_sq_u]
  have h23 : cmMul8 (cIZI (F := F)) cIIZ = cKron3 cpI cpZ cpZ := by simp only [cIZI, cIIZ, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_u_cpI]
  have h32 : cmMul8 (cIIZ (F := F)) cIZI = cKron3 cpI cpZ cpZ := by simp only [cIIZ, cIZI, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_u_cpI]
  have h14 : cmMul8 (cZII (F := F)) cZZZ = cKron3 cpI cpZ cpZ := by simp only [cZII, cZZZ, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_cpZ_sq_u]
  have h41 : cmMul8 (cZZZ (F := F)) cZII = cKron3 cpI cpZ cpZ := by simp only [cZZZ, cZII, cmMul8_cKron3, cmMul2_u_cpI, cmMul2_cpZ_sq_u]
  simp only [cDiagD, cmMul8_sub_left, cmMul8_sub_right, cmMul8_add_left, cmMul8_add_right,
             h1, h2, h3, cZZZ_sq_u, h12, h21, h34, h43, h13, h31, h24, h42, h23, h32, h14, h41]
  funext i j; apply cpx_ext_eq <;> (simp only [cmAdd8, cmSub8, cmScale8, cAdd, cSub, cScale] <;> grind)

private theorem cDiagD_cXXX_anti :
    cmAdd8 (cmMul8 (cDiagD (F := F)) cXXX) (cmMul8 cXXX cDiagD) = fun _ _ => cZero := by
  have h1 : cmAdd8 (cmMul8 (cZII (F := F)) cXXX) (cmMul8 cXXX cZII) = fun _ _ => cZero := by
    rw [cZII, cXXX, cmMul8_cKron3, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_u_cpI, cmMul2_cpZ_cpX_u, cmMul2_cpX_cpZ_u]
    funext i j; apply cpx_ext_eq <;> (simp <;> grind)
  have h2 : cmAdd8 (cmMul8 (cIZI (F := F)) cXXX) (cmMul8 cXXX cIZI) = fun _ _ => cZero := by
    rw [cIZI, cXXX, cmMul8_cKron3, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_u_cpI, cmMul2_cpZ_cpX_u, cmMul2_cpX_cpZ_u]
    funext i j; apply cpx_ext_eq <;> (simp <;> grind)
  have h3 : cmAdd8 (cmMul8 (cIIZ (F := F)) cXXX) (cmMul8 cXXX cIIZ) = fun _ _ => cZero := by
    rw [cIIZ, cXXX, cmMul8_cKron3, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_u_cpI, cmMul2_cpZ_cpX_u, cmMul2_cpX_cpZ_u]
    funext i j; apply cpx_ext_eq <;> (simp <;> grind)
  have h4 : cmAdd8 (cmMul8 (cZZZ (F := F)) cXXX) (cmMul8 cXXX cZZZ) = fun _ _ => cZero := by
    rw [cZZZ, cXXX, cmMul8_cKron3, cmMul8_cKron3, cmMul2_cpZ_cpX_u, cmMul2_cpX_cpZ_u]
    funext i j; apply cpx_ext_eq <;> (simp <;> grind)
  simp only [cDiagD, cmMul8_sub_left, cmMul8_sub_right, cmMul8_add_left, cmMul8_add_right]
  funext i j
  have e1 := congrFun (congrFun h1 i) j
  have e2 := congrFun (congrFun h2 i) j
  have e3 := congrFun (congrFun h3 i) j
  have e4 := congrFun (congrFun h4 i) j
  simp only [cmAdd8, cmSub8, cAdd, cSub, cZero, Complex.mk.injEq] at e1 e2 e3 e4 ⊢
  constructor <;> grind

private theorem cDiagD_cYYY_anti :
    cmAdd8 (cmMul8 (cDiagD (F := F)) cYYY) (cmMul8 cYYY cDiagD) = fun _ _ => cZero := by
  have h1 : cmAdd8 (cmMul8 (cZII (F := F)) cYYY) (cmMul8 cYYY cZII) = fun _ _ => cZero := by
    rw [cZII, cYYY, cmMul8_cKron3, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_u_cpI, cmMul2_cpZ_cpY_u, cmMul2_cpY_cpZ_u]
    funext i j; apply cpx_ext_eq <;> (simp <;> grind)
  have h2 : cmAdd8 (cmMul8 (cIZI (F := F)) cYYY) (cmMul8 cYYY cIZI) = fun _ _ => cZero := by
    rw [cIZI, cYYY, cmMul8_cKron3, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_u_cpI, cmMul2_cpZ_cpY_u, cmMul2_cpY_cpZ_u]
    funext i j; apply cpx_ext_eq <;> (simp <;> grind)
  have h3 : cmAdd8 (cmMul8 (cIIZ (F := F)) cYYY) (cmMul8 cYYY cIIZ) = fun _ _ => cZero := by
    rw [cIIZ, cYYY, cmMul8_cKron3, cmMul8_cKron3, cmMul2_cpI_u, cmMul2_u_cpI, cmMul2_cpZ_cpY_u, cmMul2_cpY_cpZ_u]
    funext i j; apply cpx_ext_eq <;> (simp <;> grind)
  have h4 : cmAdd8 (cmMul8 (cZZZ (F := F)) cYYY) (cmMul8 cYYY cZZZ) = fun _ _ => cZero := by
    rw [cZZZ, cYYY, cmMul8_cKron3, cmMul8_cKron3, cmMul2_cpZ_cpY_u, cmMul2_cpY_cpZ_u]
    funext i j; apply cpx_ext_eq <;> (simp <;> grind)
  simp only [cDiagD, cmMul8_sub_left, cmMul8_sub_right, cmMul8_add_left, cmMul8_add_right]
  funext i j
  have e1 := congrFun (congrFun h1 i) j
  have e2 := congrFun (congrFun h2 i) j
  have e3 := congrFun (congrFun h3 i) j
  have e4 := congrFun (congrFun h4 i) j
  simp only [cmAdd8, cmSub8, cAdd, cSub, cZero, Complex.mk.injEq] at e1 e2 e3 e4 ⊢
  constructor <;> grind

theorem case3TypeIIRho_hermitian (a u v : F) :
    IsHermitian (case3TypeIIRho a u v) := by
  dsimp only [IsHermitian]
  simp only [case3TypeIIRho, cmId8_eq_cKron3, cDiagD, cZII, cIZI, cIIZ, cZZZ, cXXX, cYYY,
             cmDagger8_scale, cmDagger8_add, cmDagger8_sub, cmDagger8_cKron3,
             cmDagger2_cpI, cmDagger2_cpX, cmDagger2_cpY, cmDagger2_cpZ]

theorem case3TypeIIRho_trace (a u v : F) :
    cmTr8 (case3TypeIIRho a u v) = cOne := by
  simp only [case3TypeIIRho, cmId8_eq_cKron3, cDiagD, cZII, cIZI, cIIZ, cZZZ, cXXX, cYYY,
             cmTr8_scale, cmTr8_add, cmTr8_sub, cmTr8_cKron3,
             cmTr2_cpI_pub, cmTr2_cpX_pub, cmTr2_cpY_pub, cmTr2_cpZ_pub]
  apply cpx_ext_eq <;> (simp <;> grind)

theorem case3TypeIIRho_ptMask (m : Fin 8) (a u v : F) :
    cmPtMask m (case3TypeIIRho a u v) = case3TypeIIRho a u (eSign m * v) := by
  have hY : cmPtMask m (cYYY (F := F)) = cmScale8 (eSign m) cYYY := by
    rw [cYYY, cmPtMask_cKron3, cmTrans2_cpY]
    revert m
    refine fin8_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (funext i j; apply cpx_ext_eq <;> (simp [eSign, cKron3, cKron2, cmScale8] <;> grind))
  have hI : cmPtMask m (cmId8 (F := F)) = cmId8 := by
    rw [cmId8_eq_cKron3, cmPtMask_cKron3, cmTrans2_cpI]; simp
  have hZII : cmPtMask m (cZII (F := F)) = cZII := by
    rw [cZII, cmPtMask_cKron3, cmTrans2_cpI, cmTrans2_cpZ]; simp
  have hIZI : cmPtMask m (cIZI (F := F)) = cIZI := by
    rw [cIZI, cmPtMask_cKron3, cmTrans2_cpI, cmTrans2_cpZ]; simp
  have hIIZ : cmPtMask m (cIIZ (F := F)) = cIIZ := by
    rw [cIIZ, cmPtMask_cKron3, cmTrans2_cpI, cmTrans2_cpZ]; simp
  have hZZZ : cmPtMask m (cZZZ (F := F)) = cZZZ := by
    rw [cZZZ, cmPtMask_cKron3, cmTrans2_cpZ]; simp
  have hD : cmPtMask m (cDiagD (F := F)) = cDiagD := by
    simp only [cDiagD, cmPtMask_sub, cmPtMask_add, hZII, hIZI, hIIZ, hZZZ]
  have hX : cmPtMask m (cXXX (F := F)) = cXXX := by
    rw [cXXX, cmPtMask_cKron3, cmTrans2_cpX]; simp
  simp only [case3TypeIIRho, cmPtMask_scale, cmPtMask_add, hI, hD, hX, hY]
  funext i j; apply cpx_ext_eq <;> (simp <;> grind)

theorem case3TypeIIRho_projector (a u v : F) (hnorm : 4 * a ^ 2 + u ^ 2 + v ^ 2 = 1) :
    cmScale8 (4 : F) (cmMul8 (case3TypeIIRho a u v) (case3TypeIIRho a u v)) = case3TypeIIRho a u v := by
  have e1 := fun i j => congrFun (congrFun (cDiagD_cXXX_anti (F := F)) i) j
  have e2 := fun i j => congrFun (congrFun (cDiagD_cYYY_anti (F := F)) i) j
  have e3 := fun i j => congrFun (congrFun (cXXX_cYYY_anti_u (F := F)) i) j
  simp only [case3TypeIIRho, cmMul8_scale_left, cmMul8_scale_right,
             cmMul8_add_left, cmMul8_add_right, cmMul8_id_left, cmMul8_id_right,
             cDiagD_sq, cXXX_sq_u, cYYY_sq_u]
  funext i j
  have h1 := e1 i j; have h2 := e2 i j; have h3 := e3 i j
  simp only [cmAdd8, cAdd, cZero, Complex.mk.injEq] at h1 h2 h3
  simp only [cmScale8, cmAdd8, cScale, cAdd, Complex.mk.injEq]
  constructor <;> grind

theorem case3TypeIIRho_all_pt_projector (m : Fin 8) (a u v : F)
    (hnorm : 4 * a ^ 2 + u ^ 2 + v ^ 2 = 1) :
    let M := cmPtMask m (case3TypeIIRho a u v)
    cmScale8 (4 : F) (cmMul8 M M) = M := by
  dsimp only
  rw [case3TypeIIRho_ptMask]
  have he : (eSign (F := F) m) ^ 2 = 1 := by
    revert m; refine fin8_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [eSign] <;> grind)
  exact case3TypeIIRho_projector a u (eSign m * v) (by
    have : (eSign m * v) ^ 2 = (eSign m) ^ 2 * v ^ 2 := by grind
    rw [this, he]; grind)

theorem case3TypeIIRho_isPPT (a u v : F) (hnorm : 4 * a ^ 2 + u ^ 2 + v ^ 2 = 1) :
    IsPPT (case3TypeIIRho a u v) :=
  isPPT_of_hermitian_all_pt_projector _
    (case3TypeIIRho_hermitian a u v)
    (fun m => case3TypeIIRho_all_pt_projector m a u v hnorm)

/-- Exact Type II invariant Q = 0 on 4 * a^2 + u^2 + v^2 = 1. -/
theorem case3TypeIIRho_lorentzQ (a u v : F) (hnorm : 4 * a ^ 2 + u ^ 2 + v ^ 2 = 1) :
    cLorentzQ (case3TypeIIRho a u v) = cZero := by
  rw [cLorentzQ_eq_neg_cSpinBilin]
  simp only [case3TypeIIRho, cmId8_eq_cKron3, cDiagD, cZII, cIZI, cIIZ, cZZZ, cXXX, cYYY,
             cSpinBilin_scale_left, cSpinBilin_scale_right,
             cSpinBilin_add_left, cSpinBilin_add_right,
             cSpinBilin_sub_left, cSpinBilin_sub_right, cSpinBilin_cKron3,
             cSpin2_II, cSpin2_XX, cSpin2_YY, cSpin2_ZZ,
             cSpin2_IX, cSpin2_IY, cSpin2_IZ, cSpin2_XI, cSpin2_XY, cSpin2_XZ,
             cSpin2_YI, cSpin2_YX, cSpin2_YZ, cSpin2_ZI, cSpin2_ZX, cSpin2_ZY]
  apply cpx_ext_eq <;> (simp <;> grind)

/-- All three one-body marginals of case3TypeIIRho equal (I + a Z) / 2 (non-LMM when a != 0). -/
theorem case3TypeIIRho_marginals (a u v : F) :
    let mZ : CMat 2 F := fun i j => cScale ((1 : F) / 2) (cAdd (cpI i j) (cScale a (cpZ i j)))
    trBC (case3TypeIIRho a u v) = mZ ∧
    trAC (case3TypeIIRho a u v) = mZ ∧
    trAB (case3TypeIIRho a u v) = mZ ∧
    cmTr2 (cmMul2 cpZ mZ) = cOfReal a := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [case3TypeIIRho, cmId8_eq_cKron3, cDiagD, cZII, cIZI, cIIZ, cZZZ, cXXX, cYYY,
               trBC_scale, trBC_add, trBC_sub, trBC_cKron3,
               cmTr2_cpI_pub, cmTr2_cpX_pub, cmTr2_cpY_pub, cmTr2_cpZ_pub]
    funext i j; revert i j
    refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (apply cpx_ext_eq <;> (simp <;> grind))
  · simp only [case3TypeIIRho, cmId8_eq_cKron3, cDiagD, cZII, cIZI, cIIZ, cZZZ, cXXX, cYYY,
               trAC_scale, trAC_add, trAC_sub, trAC_cKron3,
               cmTr2_cpI_pub, cmTr2_cpX_pub, cmTr2_cpY_pub, cmTr2_cpZ_pub]
    funext i j; revert i j
    refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (apply cpx_ext_eq <;> (simp <;> grind))
  · simp only [case3TypeIIRho, cmId8_eq_cKron3, cDiagD, cZII, cIZI, cIIZ, cZZZ, cXXX, cYYY,
               trAB_scale, trAB_add, trAB_sub, trAB_cKron3,
               cmTr2_cpI_pub, cmTr2_cpX_pub, cmTr2_cpY_pub, cmTr2_cpZ_pub]
    funext i j; revert i j
    refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (apply cpx_ext_eq <;> (simp <;> grind))
  · apply cpx_ext_eq <;> (simp <;> grind)

/-- Helper: strict inequality in weightedRealSum when f <= g everywhere and f < g at a positive-weight entry. -/
private theorem weightedRealSum_lt_of_exists_pos_lt (f g : ProdState F → F)
    (terms : List (F × ProdState F))
    (hnn : ∀ entry ∈ terms, (0 : F) ≤ entry.1)
    (hle : ∀ entry ∈ terms, f entry.2 ≤ g entry.2)
    (hex : ∃ entry ∈ terms, (0 : F) < entry.1 ∧ f entry.2 < g entry.2) :
    weightedRealSum f terms < weightedRealSum g terms := by
  induction terms with
  | nil => rcases hex with ⟨_, hmem, _⟩; simp at hmem
  | cons hd tl ih =>
    rcases hd with ⟨w, p⟩
    have hw : (0 : F) ≤ w := hnn (w, p) (by simp)
    have htl_nn : ∀ e ∈ tl, (0 : F) ≤ e.1 := fun e he => hnn e (by simp [he])
    have htl_le : ∀ e ∈ tl, f e.2 ≤ g e.2 := fun e he => hle e (by simp [he])
    simp only [weightedRealSum]
    rcases hex with ⟨e, hmem, hwe, hfe⟩
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem_tl
    · have hhd_lt : w * f p < w * g p := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hfe hwe
      have htl_sum_le := weightedRealSum_le f g tl htl_nn htl_le
      grind
    · have hhd_le : w * f p ≤ w * g p := mul_le_mul_of_nonneg_left (hle (w, p) (by simp)) hw
      have htl_lt := ih htl_nn htl_le ⟨e, hmem_tl, hwe, hfe⟩
      grind

/-- Root-free exact quartic necessity for Type II Case 3 over ANY OrderedField F:
    for 0 <= t, 0 <= a, y = 2*t*a <= 1, H = t*(|u|+|v|),
    IsSeparable (case3TypeIINoisy t a u v) -> H^4 <= (1 + y) * (1 - y)^3. -/
theorem case3_quartic_necessity (t a u v : F)
    (ht : (0 : F) ≤ t) (ha : (0 : F) ≤ a) (hy : 2 * t * a ≤ 1)
    (hsep : IsSeparable (case3TypeIINoisy t a u v)) :
    (t * (fAbs u + fAbs v)) ^ 4 ≤ (1 + 2 * t * a) * (1 - 2 * t * a) ^ 3 := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  rcases hsep with ⟨mix, hmix⟩
  let y := 2 * t * a
  let H := t * (fAbs u + fAbs v)
  have hy0 : (0 : F) ≤ y := mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (by grind : (0 : F) ≤ 2) ht) ha
  have hH0 : (0 : F) ≤ H := mul_nonneg_of_nonneg ht (by have := fAbs_nonneg u; have := fAbs_nonneg v; grind)
  let su : F := by classical exact if (0 : F) ≤ u then 1 else -1
  let sv : F := by classical exact if (0 : F) ≤ v then 1 else -1
  have hsu2 : su ^ 2 = 1 := by dsimp only [su]; by_cases h : (0 : F) ≤ u <;> simp [h] <;> grind
  have hsv2 : sv ^ 2 = 1 := by dsimp only [sv]; by_cases h : (0 : F) ≤ v <;> simp [h] <;> grind
  have hsuu : su * u = fAbs u := by
    dsimp only [su]; by_cases h : (0 : F) ≤ u
    · simp only [h, ↓reduceIte, fAbs_of_nonneg h]; grind
    · simp only [h, ↓reduceIte, fAbs_of_neg h]; grind
  have hsvv : sv * v = fAbs v := by
    dsimp only [sv]; by_cases h : (0 : F) ≤ v
    · simp only [h, ↓reduceIte, fAbs_of_nonneg h]; grind
    · simp only [h, ↓reduceIte, fAbs_of_neg h]; grind
  -- Four even-parity diagonal observables: 8 * |s><s| for s in {(+,+,+), (+,-,-), (-,+,-), (-,-,+)}
  let pZp : CMat 2 F := fun i j => cAdd (cpI i j) (cpZ i j)
  let pZm : CMat 2 F := fun i j => cSub (cpI i j) (cpZ i j)
  let P0 : CMat 8 F := cKron3 pZp pZp pZp
  let P1 : CMat 8 F := cKron3 pZp pZm pZm
  let P2 : CMat 8 F := cKron3 pZm pZp pZm
  let P3 : CMat 8 F := cKron3 pZm pZm pZp
  let Wtr : CMat 8 F := cmAdd8 (cmScale8 su cXXX) (cmScale8 sv cYYY)
  have htr_pZp : ∀ z x y' : F, cmTr2 (cmMul2 pZp (cBloch2 z x y')) = cOfReal (2 * (1 + z)) := by
    intro z x y'; apply cpx_ext_eq <;> (simp [pZp] <;> grind)
  have htr_pZm : ∀ z x y' : F, cmTr2 (cmMul2 pZm (cBloch2 z x y')) = cOfReal (2 * (1 - z)) := by
    intro z x y'; apply cpx_ext_eq <;> (simp [pZm] <;> grind)
  have hd0_prod : ∀ p : ProdState F,
      (cmTr8 (cmMul8 P0 p.toMat)).re = (1 + p.a.z) * (1 + p.b.z) * (1 + p.c.z) := by
    intro p; simp only [P0, ProdState.toMat, prodRhoComplex, cmMul8_scale_right, cmMul8_cKron3,
                        cmTr8_scale, cmTr8_cKron3, htr_pZp]
    simp; grind
  have hd1_prod : ∀ p : ProdState F,
      (cmTr8 (cmMul8 P1 p.toMat)).re = (1 + p.a.z) * (1 - p.b.z) * (1 - p.c.z) := by
    intro p; simp only [P1, ProdState.toMat, prodRhoComplex, cmMul8_scale_right, cmMul8_cKron3,
                        cmTr8_scale, cmTr8_cKron3, htr_pZp, htr_pZm]
    simp; grind
  have hd2_prod : ∀ p : ProdState F,
      (cmTr8 (cmMul8 P2 p.toMat)).re = (1 - p.a.z) * (1 + p.b.z) * (1 - p.c.z) := by
    intro p; simp only [P2, ProdState.toMat, prodRhoComplex, cmMul8_scale_right, cmMul8_cKron3,
                        cmTr8_scale, cmTr8_cKron3, htr_pZp, htr_pZm]
    simp; grind
  have hd3_prod : ∀ p : ProdState F,
      (cmTr8 (cmMul8 P3 p.toMat)).re = (1 - p.a.z) * (1 - p.b.z) * (1 + p.c.z) := by
    intro p; simp only [P3, ProdState.toMat, prodRhoComplex, cmMul8_scale_right, cmMul8_cKron3,
                        cmTr8_scale, cmTr8_cKron3, htr_pZp, htr_pZm]
    simp; grind
  have htr_prod : ∀ p : ProdState F,
      (cmTr8 (cmMul8 Wtr p.toMat)).re =
        su * p.a.x * p.b.x * p.c.x + sv * p.a.y * p.b.y * p.c.y := by
    intro p
    simp only [Wtr, ProdState.toMat, prodRhoComplex, cXXX, cYYY,
               cmMul8_add_left, cmMul8_scale_left, cmMul8_scale_right, cmMul8_cKron3,
               cmTr8_add, cmTr8_scale, cmTr8_cKron3, cmTr2_cpX_cBloch_pub, cmTr2_cpY_cBloch_pub]
    simp; grind
  -- Evaluate the 5 observables on case3TypeIINoisy t a u v
  have hpZp_I : cmTr2 (cmMul2 pZp (cpI (F := F))) = cOfReal 2 := by apply cpx_ext_eq <;> (simp [pZp] <;> grind)
  have hpZp_Z : cmTr2 (cmMul2 pZp (cpZ (F := F))) = cOfReal 2 := by apply cpx_ext_eq <;> (simp [pZp] <;> grind)
  have hpZp_X : cmTr2 (cmMul2 pZp (cpX (F := F))) = cZero := by apply cpx_ext_eq <;> (simp [pZp] <;> grind)
  have hpZp_Y : cmTr2 (cmMul2 pZp (cpY (F := F))) = cZero := by apply cpx_ext_eq <;> (simp [pZp] <;> grind)
  have hpZm_I : cmTr2 (cmMul2 pZm (cpI (F := F))) = cOfReal 2 := by apply cpx_ext_eq <;> (simp [pZm] <;> grind)
  have hpZm_Z : cmTr2 (cmMul2 pZm (cpZ (F := F))) = cOfReal (-2) := by apply cpx_ext_eq <;> (simp [pZm] <;> grind)
  have hpZm_X : cmTr2 (cmMul2 pZm (cpX (F := F))) = cZero := by apply cpx_ext_eq <;> (simp [pZm] <;> grind)
  have hpZm_Y : cmTr2 (cmMul2 pZm (cpY (F := F))) = cZero := by apply cpx_ext_eq <;> (simp [pZm] <;> grind)
  have hd0_rho : (cmTr8 (cmMul8 P0 (case3TypeIINoisy t a u v))).re = 1 + y := by
    simp only [P0, case3TypeIINoisy, case3TypeIIRho, cmId8_eq_cKron3, cDiagD,
               cZII, cIZI, cIIZ, cZZZ, cXXX, cYYY,
               cmMul8_scale_right, cmMul8_add_right, cmMul8_sub_right, cmMul8_cKron3,
               cmTr8_scale, cmTr8_add, cmTr8_sub, cmTr8_cKron3,
               hpZp_I, hpZp_Z, hpZp_X, hpZp_Y]
    simp; grind
  have hd1_rho : (cmTr8 (cmMul8 P1 (case3TypeIINoisy t a u v))).re = 1 - y := by
    simp only [P1, case3TypeIINoisy, case3TypeIIRho, cmId8_eq_cKron3, cDiagD,
               cZII, cIZI, cIIZ, cZZZ, cXXX, cYYY,
               cmMul8_scale_right, cmMul8_add_right, cmMul8_sub_right, cmMul8_cKron3,
               cmTr8_scale, cmTr8_add, cmTr8_sub, cmTr8_cKron3,
               hpZp_I, hpZp_Z, hpZp_X, hpZp_Y, hpZm_I, hpZm_Z, hpZm_X, hpZm_Y]
    simp; grind
  have hd2_rho : (cmTr8 (cmMul8 P2 (case3TypeIINoisy t a u v))).re = 1 - y := by
    simp only [P2, case3TypeIINoisy, case3TypeIIRho, cmId8_eq_cKron3, cDiagD,
               cZII, cIZI, cIIZ, cZZZ, cXXX, cYYY,
               cmMul8_scale_right, cmMul8_add_right, cmMul8_sub_right, cmMul8_cKron3,
               cmTr8_scale, cmTr8_add, cmTr8_sub, cmTr8_cKron3,
               hpZp_I, hpZp_Z, hpZp_X, hpZp_Y, hpZm_I, hpZm_Z, hpZm_X, hpZm_Y]
    simp; grind
  have hd3_rho : (cmTr8 (cmMul8 P3 (case3TypeIINoisy t a u v))).re = 1 - y := by
    simp only [P3, case3TypeIINoisy, case3TypeIIRho, cmId8_eq_cKron3, cDiagD,
               cZII, cIZI, cIIZ, cZZZ, cXXX, cYYY,
               cmMul8_scale_right, cmMul8_add_right, cmMul8_sub_right, cmMul8_cKron3,
               cmTr8_scale, cmTr8_add, cmTr8_sub, cmTr8_cKron3,
               hpZp_I, hpZp_Z, hpZp_X, hpZp_Y, hpZm_I, hpZm_Z, hpZm_X, hpZm_Y]
    simp; grind
  have htr_rho : (cmTr8 (cmMul8 Wtr (case3TypeIINoisy t a u v))).re = H := by
    have htr_X : cmTr8 (cXXX (F := F)) = cZero := by rw [cXXX, cmTr8_cKron3, cmTr2_cpX_pub]; simp
    have htr_Y : cmTr8 (cYYY (F := F)) = cZero := by rw [cYYY, cmTr8_cKron3, cmTr2_cpY_pub]; simp
    have htr_XY : cmTr8 (cmMul8 (cXXX (F := F)) cYYY) = cZero := by
      rw [cXXX, cYYY, cmMul8_cKron3, cmMul2_cpX_cpY_u, cmTr8_cKron3]; simp
    have htr_YX : cmTr8 (cmMul8 (cYYY (F := F)) cXXX) = cZero := by
      rw [cYYY, cXXX, cmMul8_cKron3, cmMul2_cpY_cpX_u, cmTr8_cKron3]; simp
    have htr_XZ1 : cmTr8 (cmMul8 (cXXX (F := F)) cZII) = cZero := by
      rw [cXXX, cZII, cmMul8_cKron3, cmMul2_u_cpI, cmMul2_cpX_cpZ_u, cmTr8_cKron3]; simp
    have htr_XZ2 : cmTr8 (cmMul8 (cXXX (F := F)) cIZI) = cZero := by
      rw [cXXX, cIZI, cmMul8_cKron3, cmMul2_u_cpI, cmMul2_cpX_cpZ_u, cmTr8_cKron3]; simp
    have htr_XZ3 : cmTr8 (cmMul8 (cXXX (F := F)) cIIZ) = cZero := by
      rw [cXXX, cIIZ, cmMul8_cKron3, cmMul2_u_cpI, cmMul2_cpX_cpZ_u, cmTr8_cKron3]; simp
    have htr_XZ4 : cmTr8 (cmMul8 (cXXX (F := F)) cZZZ) = cZero := by
      rw [cXXX, cZZZ, cmMul8_cKron3, cmMul2_cpX_cpZ_u, cmTr8_cKron3]; simp
    have htr_YZ1 : cmTr8 (cmMul8 (cYYY (F := F)) cZII) = cZero := by
      rw [cYYY, cZII, cmMul8_cKron3, cmMul2_u_cpI, cmMul2_cpY_cpZ_u, cmTr8_cKron3]; simp
    have htr_YZ2 : cmTr8 (cmMul8 (cYYY (F := F)) cIZI) = cZero := by
      rw [cYYY, cIZI, cmMul8_cKron3, cmMul2_u_cpI, cmMul2_cpY_cpZ_u, cmTr8_cKron3]; simp
    have htr_YZ3 : cmTr8 (cmMul8 (cYYY (F := F)) cIIZ) = cZero := by
      rw [cYYY, cIIZ, cmMul8_cKron3, cmMul2_u_cpI, cmMul2_cpY_cpZ_u, cmTr8_cKron3]; simp
    have htr_YZ4 : cmTr8 (cmMul8 (cYYY (F := F)) cZZZ) = cZero := by
      rw [cYYY, cZZZ, cmMul8_cKron3, cmMul2_cpY_cpZ_u, cmTr8_cKron3]; simp
    simp only [Wtr, case3TypeIINoisy, case3TypeIIRho, cDiagD,
               cmMul8_add_left, cmMul8_scale_left, cmMul8_scale_right, cmMul8_add_right,
               cmMul8_sub_right, cmMul8_id_right, cXXX_sq_u, cYYY_sq_u,
               cmTr8_scale, cmTr8_add, cmTr8_sub,
               htr_X, htr_Y, cmTr8_cmId8_u, htr_XY, htr_YX,
               htr_XZ1, htr_XZ2, htr_XZ3, htr_XZ4, htr_YZ1, htr_YZ2, htr_YZ3, htr_YZ4]
    simp only [cOfReal, cZero, cAdd, cSub, cScale]
    have hsu' : su * (t * u) = t * fAbs u := by rw [show su * (t * u) = t * (su * u) by grind, hsuu]
    have hsv' : sv * (t * v) = t * fAbs v := by rw [show sv * (t * v) = t * (sv * v) by grind, hsvv]
    grind
  -- Mixture functionals
  let d0 : ProdState F → F := fun p => (cmTr8 (cmMul8 P0 p.toMat)).re
  let d1 : ProdState F → F := fun p => (cmTr8 (cmMul8 P1 p.toMat)).re
  let d2 : ProdState F → F := fun p => (cmTr8 (cmMul8 P2 p.toMat)).re
  let d3 : ProdState F → F := fun p => (cmTr8 (cmMul8 P3 p.toMat)).re
  let hf : ProdState F → F := fun p => (cmTr8 (cmMul8 Wtr p.toMat)).re
  have hsum_d0 : weightedRealSum d0 mix.terms = 1 + y := by
    have h := convexMixture_tr_eval P0 mix; rw [hmix] at h
    have hre := congrArg Complex.re h; rw [hd0_rho, weightedTraceSum_re_eq_realSum] at hre; exact hre.symm
  have hsum_d1 : weightedRealSum d1 mix.terms = 1 - y := by
    have h := convexMixture_tr_eval P1 mix; rw [hmix] at h
    have hre := congrArg Complex.re h; rw [hd1_rho, weightedTraceSum_re_eq_realSum] at hre; exact hre.symm
  have hsum_d2 : weightedRealSum d2 mix.terms = 1 - y := by
    have h := convexMixture_tr_eval P2 mix; rw [hmix] at h
    have hre := congrArg Complex.re h; rw [hd2_rho, weightedTraceSum_re_eq_realSum] at hre; exact hre.symm
  have hsum_d3 : weightedRealSum d3 mix.terms = 1 - y := by
    have h := convexMixture_tr_eval P3 mix; rw [hmix] at h
    have hre := congrArg Complex.re h; rw [hd3_rho, weightedTraceSum_re_eq_realSum] at hre; exact hre.symm
  have hsum_hf : weightedRealSum hf mix.terms = H := by
    have h := convexMixture_tr_eval Wtr mix; rw [hmix] at h
    have hre := congrArg Complex.re h; rw [htr_rho, weightedTraceSum_re_eq_realSum] at hre; exact hre.symm
  -- Pointwise nonnegativity of d0..d3 and quartic product bound hf^4 <= d0*d1*d2*d3
  have hd_nn : ∀ p : ProdState F, (0 : F) ≤ d0 p ∧ (0 : F) ≤ d1 p ∧ (0 : F) ≤ d2 p ∧ (0 : F) ≤ d3 p := by
    intro p
    have ha1 : fAbs p.a.z ≤ 1 := le_of_sq_le_sq (by grind) (by rw [fAbs_sq]; have := p.a.norm_le; have := sq_nonneg p.a.x; have := sq_nonneg p.a.y; grind)
    have hb1 : fAbs p.b.z ≤ 1 := le_of_sq_le_sq (by grind) (by rw [fAbs_sq]; have := p.b.norm_le; have := sq_nonneg p.b.x; have := sq_nonneg p.b.y; grind)
    have hc1 : fAbs p.c.z ≤ 1 := le_of_sq_le_sq (by grind) (by rw [fAbs_sq]; have := p.c.norm_le; have := sq_nonneg p.c.x; have := sq_nonneg p.c.y; grind)
    have hap : (0 : F) ≤ 1 + p.a.z := by have := neg_le_fAbs p.a.z; grind
    have ham : (0 : F) ≤ 1 - p.a.z := by have := le_fAbs p.a.z; grind
    have hbp : (0 : F) ≤ 1 + p.b.z := by have := neg_le_fAbs p.b.z; grind
    have hbm : (0 : F) ≤ 1 - p.b.z := by have := le_fAbs p.b.z; grind
    have hcp : (0 : F) ≤ 1 + p.c.z := by have := neg_le_fAbs p.c.z; grind
    have hcm : (0 : F) ≤ 1 - p.c.z := by have := le_fAbs p.c.z; grind
    dsimp only [d0, d1, d2, d3]
    rw [hd0_prod p, hd1_prod p, hd2_prod p, hd3_prod p]
    exact ⟨mul_nonneg_of_nonneg (mul_nonneg_of_nonneg hap hbp) hcp,
           mul_nonneg_of_nonneg (mul_nonneg_of_nonneg hap hbm) hcm,
           mul_nonneg_of_nonneg (mul_nonneg_of_nonneg ham hbp) hcm,
           mul_nonneg_of_nonneg (mul_nonneg_of_nonneg ham hbm) hcp⟩
  have hquartic_pt : ∀ p : ProdState F, hf p ^ 4 ≤ d0 p * d1 p * d2 p * d3 p := by
    intro p
    dsimp only [hf, d0, d1, d2, d3]
    rw [htr_prod p, hd0_prod p, hd1_prod p, hd2_prod p, hd3_prod p]
    have hcsA := cauchy_schwarz_2d p.a.x p.a.y (su * p.b.x * p.c.x) (sv * p.b.y * p.c.y)
    have hsu_bc : (su * p.b.x * p.c.x) ^ 2 + (sv * p.b.y * p.c.y) ^ 2 =
        p.b.x ^ 2 * p.c.x ^ 2 + p.b.y ^ 2 * p.c.y ^ 2 := by
      have e1 : (su * p.b.x * p.c.x) ^ 2 = su ^ 2 * p.b.x ^ 2 * p.c.x ^ 2 := by grind
      have e2 : (sv * p.b.y * p.c.y) ^ 2 = sv ^ 2 * p.b.y ^ 2 * p.c.y ^ 2 := by grind
      rw [e1, e2, hsu2, hsv2]; grind
    have hbc_prod : p.b.x ^ 2 * p.c.x ^ 2 + p.b.y ^ 2 * p.c.y ^ 2 ≤
        (p.b.x ^ 2 + p.b.y ^ 2) * (p.c.x ^ 2 + p.c.y ^ 2) := by
      have := mul_nonneg_of_nonneg (sq_nonneg p.b.x) (sq_nonneg p.c.y)
      have := mul_nonneg_of_nonneg (sq_nonneg p.b.y) (sq_nonneg p.c.x)
      grind
    have hA_xy : p.a.x ^ 2 + p.a.y ^ 2 ≤ 1 - p.a.z ^ 2 := by have := p.a.norm_le; grind
    have hB_xy : p.b.x ^ 2 + p.b.y ^ 2 ≤ 1 - p.b.z ^ 2 := by have := p.b.norm_le; grind
    have hC_xy : p.c.x ^ 2 + p.c.y ^ 2 ≤ 1 - p.c.z ^ 2 := by have := p.c.norm_le; grind
    have hA_nn : (0 : F) ≤ p.a.x ^ 2 + p.a.y ^ 2 := by have := sq_nonneg p.a.x; have := sq_nonneg p.a.y; grind
    have hB_nn : (0 : F) ≤ p.b.x ^ 2 + p.b.y ^ 2 := by have := sq_nonneg p.b.x; have := sq_nonneg p.b.y; grind
    have hC_nn : (0 : F) ≤ p.c.x ^ 2 + p.c.y ^ 2 := by have := sq_nonneg p.c.x; have := sq_nonneg p.c.y; grind
    have hBC_le : (p.b.x ^ 2 + p.b.y ^ 2) * (p.c.x ^ 2 + p.c.y ^ 2) ≤ (1 - p.b.z ^ 2) * (1 - p.c.z ^ 2) :=
      mul_le_mul_nonneg hB_nn hB_xy hC_nn hC_xy
    have hBC_nn : (0 : F) ≤ p.b.x ^ 2 * p.c.x ^ 2 + p.b.y ^ 2 * p.c.y ^ 2 := by
      have := mul_nonneg_of_nonneg (sq_nonneg p.b.x) (sq_nonneg p.c.x)
      have := mul_nonneg_of_nonneg (sq_nonneg p.b.y) (sq_nonneg p.c.y)
      grind
    rw [hsu_bc] at hcsA
    have hsq_le : (su * p.a.x * p.b.x * p.c.x + sv * p.a.y * p.b.y * p.c.y) ^ 2 ≤
        (1 - p.a.z ^ 2) * (1 - p.b.z ^ 2) * (1 - p.c.z ^ 2) := by
      have hm := mul_le_mul_nonneg hA_nn hA_xy hBC_nn (by grind : p.b.x ^ 2 * p.c.x ^ 2 + p.b.y ^ 2 * p.c.y ^ 2 ≤ (1 - p.b.z ^ 2) * (1 - p.c.z ^ 2))
      grind
    have h4 := sq_le_sq_of_nonneg (sq_nonneg _) hsq_le
    have hid1 : ((su * p.a.x * p.b.x * p.c.x + sv * p.a.y * p.b.y * p.c.y) ^ 2) ^ 2 =
        (su * p.a.x * p.b.x * p.c.x + sv * p.a.y * p.b.y * p.c.y) ^ 4 := by grind
    have hid2 : ((1 - p.a.z ^ 2) * (1 - p.b.z ^ 2) * (1 - p.c.z ^ 2)) ^ 2 =
        ((1 + p.a.z) * (1 + p.b.z) * (1 + p.c.z)) *
        ((1 + p.a.z) * (1 - p.b.z) * (1 - p.c.z)) *
        ((1 - p.a.z) * (1 + p.b.z) * (1 - p.c.z)) *
        ((1 - p.a.z) * (1 - p.b.z) * (1 + p.c.z)) := by grind
    rw [hid1, hid2] at h4
    exact h4
  -- Case split on y = 1 vs y < 1
  by_cases hy1 : y = 1
  · -- At y = 1, d1 averages to 0 so every positive-weight term has d1 = 0, hence hf = 0, hence H = 0
    have hsum_d1_zero : weightedRealSum d1 mix.terms = 0 := by rw [hsum_d1, hy1]; grind
    have hH_le0 : H ≤ 0 := by
      by_cases hHpos : (0 : F) < H
      · exfalso
        have hlt : weightedRealSum (fun _ => (0 : F)) mix.terms < weightedRealSum hf mix.terms := by
          rw [weightedRealSum_const, of_zero_mul, hsum_hf]; exact hHpos
        rcases exists_pos_lt_of_weightedRealSum_lt _ _ mix.terms mix.weights_nonneg hlt with ⟨e, hmem, hwe, hfe⟩
        have hd1_pos : (0 : F) < d1 e.2 := by
          have hq := hquartic_pt e.2
          have hf4_pos : (0 : F) < hf e.2 ^ 4 := by
            have h2 := sq_pos_of_ne_zero (by grind : hf e.2 ≠ 0)
            have h4 := sq_pos_of_ne_zero (by grind : hf e.2 ^ 2 ≠ 0)
            have : (hf e.2 ^ 2) ^ 2 = hf e.2 ^ 4 := by grind
            rw [this] at h4; exact h4
          by_cases hd10 : d1 e.2 = 0
          · rw [hd10] at hq; grind
          · have := (hd_nn e.2).2.1; grind
        have hd1_sum_pos : weightedRealSum (fun _ => (0 : F)) mix.terms < weightedRealSum d1 mix.terms :=
          weightedRealSum_lt_of_exists_pos_lt _ _ mix.terms mix.weights_nonneg
            (fun x _ => (hd_nn x.2).2.1) ⟨e, hmem, hwe, hd1_pos⟩
        rw [weightedRealSum_const, of_zero_mul, hsum_d1_zero] at hd1_sum_pos
        grind
      · grind
    have hH_eq0 : H = 0 := by grind
    change H ^ 4 ≤ (1 + y) * (1 - y) ^ 3
    rw [hH_eq0, hy1]; grind
  · -- Main case: 0 <= y < 1, root-free AM-GM finite-mixture contradiction!
    have hD0_pos : (0 : F) < 1 + y := by grind
    have hD1_pos : (0 : F) < 1 - y := by grind
    have hDprod_pos : (0 : F) < (1 + y) * (1 - y) ^ 3 :=
      mul_pos_of_pos hD0_pos (cube_pos_of_pos hD1_pos)
    by_cases hle : H ^ 4 ≤ (1 + y) * (1 - y) ^ 3
    · exact hle
    · exfalso
      have hviol : (1 + y) * (1 - y) ^ 3 < H ^ 4 := by grind
      have hH_pos : (0 : F) < H := by
        by_cases hH0' : H = 0
        · rw [hH0'] at hviol; grind
        · grind
      let D0 := 1 + y
      let D1 := 1 - y
      let g : ProdState F → F := fun p =>
        (d0 p / D0 + d1 p / D1 + d2 p / D1 + d3 p / D1) * (H / 4)
      have hsum_g : weightedRealSum g mix.terms = H := by
        have hrew : g = fun p => (H / 4 / D0) * d0 p + (H / 4 / D1) * d1 p +
                                 (H / 4 / D1) * d2 p + (H / 4 / D1) * d3 p := by
          funext p; dsimp only [g]; grind
        rw [hrew, weightedRealSum_add, weightedRealSum_add, weightedRealSum_add,
            weightedRealSum_scale, weightedRealSum_scale, weightedRealSum_scale, weightedRealSum_scale,
            hsum_d0, hsum_d1, hsum_d2, hsum_d3]
        have hne0 : D0 ≠ 0 := by grind
        have hne1 : D1 ≠ 0 := by grind
        grind
      have hg_nn : ∀ p : ProdState F, (0 : F) ≤ g p := by
        intro p
        have hdn := hd_nn p
        have q0 := div_nonneg_of_nonneg hdn.1 hD0_pos
        have q1 := div_nonneg_of_nonneg hdn.2.1 hD1_pos
        have q2 := div_nonneg_of_nonneg hdn.2.2.1 hD1_pos
        have q3 := div_nonneg_of_nonneg hdn.2.2.2 hD1_pos
        have hH4 : (0 : F) ≤ H / 4 := div_nonneg_of_nonneg hH0 (by grind)
        exact mul_nonneg_of_nonneg (by grind) hH4
      have hratio_gt1 : (1 : F) < H ^ 4 / (D0 * D1 ^ 3) := by
        have hinv := inv_pos_of_pos hDprod_pos
        have hm := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hviol hinv
        have hne : D0 * D1 ^ 3 ≠ 0 := by grind
        have h1 : D0 * D1 ^ 3 * (D0 * D1 ^ 3)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hne
        have h2 : H ^ 4 * (D0 * D1 ^ 3)⁻¹ = H ^ 4 / (D0 * D1 ^ 3) := (Lean.Grind.Field.div_eq_mul_inv _ _).symm
        rw [h1, h2] at hm
        exact hm
      have hgp4 : ∀ p : ProdState F, hf p ^ 4 * (H ^ 4 / (D0 * D1 ^ 3)) ≤ g p ^ 4 := by
        intro p
        have hdn := hd_nn p
        have q0 := div_nonneg_of_nonneg hdn.1 hD0_pos
        have q1 := div_nonneg_of_nonneg hdn.2.1 hD1_pos
        have q2 := div_nonneg_of_nonneg hdn.2.2.1 hD1_pos
        have q3 := div_nonneg_of_nonneg hdn.2.2.2 hD1_pos
        have ham := amgm4_fourth q0 q1 q2 q3
        have hne0 : D0 ≠ 0 := by grind
        have hne1 : D1 ≠ 0 := by grind
        have hne4 : (4 : F) ≠ 0 := by grind
        have hstep1 : d0 p * d1 p * d2 p * d3 p / (D0 * D1 ^ 3) ≤
            ((d0 p / D0 + d1 p / D1 + d2 p / D1 + d3 p / D1) / 4) ^ 4 := by
          have h256pos : (0 : F) < 256 := by grind
          have hinv := inv_pos_of_pos h256pos
          have hm := mul_le_mul_of_nonneg_right ham (by grind : (0 : F) ≤ (256 : F)⁻¹)
          have hl := div_four_prod_id (d0 p) (d1 p) (d2 p) (d3 p) D0 D1 hne0 hne1 h01
          have hr : (d0 p / D0 + d1 p / D1 + d2 p / D1 + d3 p / D1) ^ 4 * (256 : F)⁻¹ =
              ((d0 p / D0 + d1 p / D1 + d2 p / D1 + d3 p / D1) / 4) ^ 4 := by
            have : (4 : F) ^ 4 = 256 := by grind
            clear hmix hsum_d0 hsum_d1 hsum_d2 hsum_d3 hsum_hf hsum_g ham hm hl
            grind
          rw [hl, hr] at hm
          exact hm
        have hstep2 : hf p ^ 4 / (D0 * D1 ^ 3) ≤ d0 p * d1 p * d2 p * d3 p / (D0 * D1 ^ 3) := by
          have hinv := inv_pos_of_pos hDprod_pos
          have hm := mul_le_mul_of_nonneg_right (hquartic_pt p) (by grind : (0 : F) ≤ (D0 * D1 ^ 3)⁻¹)
          simp only [← Lean.Grind.Field.div_eq_mul_inv] at hm
          exact hm
        have hH4_nn : (0 : F) ≤ H ^ 4 := pow4_nonneg_of_nonneg H
        have hm := mul_le_mul_of_nonneg_left
          (Std.IsPreorder.le_trans _ _ _ hstep2 hstep1) hH4_nn
        have hl : H ^ 4 * (hf p ^ 4 / (D0 * D1 ^ 3)) = hf p ^ 4 * (H ^ 4 / (D0 * D1 ^ 3)) := by
          clear hmix hsum_d0 hsum_d1 hsum_d2 hsum_d3 hsum_hf hsum_g hm hstep1 hstep2
          grind
        have hr : H ^ 4 * ((d0 p / D0 + d1 p / D1 + d2 p / D1 + d3 p / D1) / 4) ^ 4 = g p ^ 4 := by
          dsimp only [g]
          clear hmix hsum_d0 hsum_d1 hsum_d2 hsum_d3 hsum_hf hsum_g hm hstep1 hstep2 hl
          grind
        rw [hl, hr] at hm
        exact hm
      have hle_all : ∀ e ∈ mix.terms, hf e.2 ≤ g e.2 := by
        intro e _
        have hf4_nn : (0 : F) ≤ hf e.2 ^ 4 := pow4_nonneg_of_nonneg (hf e.2)
        have h1le : (1 : F) ≤ H ^ 4 / (D0 * D1 ^ 3) :=
          (Std.LawfulOrderLT.lt_iff _ _).mp hratio_gt1 |>.1
        have hm := mul_le_mul_of_nonneg_left h1le hf4_nn
        rw [of_mul_one] at hm
        have h4 : hf e.2 ^ 4 ≤ g e.2 ^ 4 := Std.IsPreorder.le_trans _ _ _ hm (hgp4 e.2)
        exact le_of_pow4_le_pow4 (hg_nn e.2) h4
      have hlt_0 : weightedRealSum (fun _ => (0 : F)) mix.terms < weightedRealSum hf mix.terms := by
        rw [weightedRealSum_const, of_zero_mul, hsum_hf]; exact hH_pos
      rcases exists_pos_lt_of_weightedRealSum_lt _ _ mix.terms mix.weights_nonneg hlt_0 with ⟨e, hmem, hwe, hfe_pos⟩
      have hfe_lt : hf e.2 < g e.2 := by
        have hf4_pos : (0 : F) < hf e.2 ^ 4 := pow4_pos_of_pos hfe_pos
        have hm := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hratio_gt1 hf4_pos
        rw [of_mul_one] at hm
        have h4 : hf e.2 ^ 4 < g e.2 ^ 4 := lt_of_lt_of_le_of hm (hgp4 e.2)
        exact lt_of_pow4_lt_pow4 (hg_nn e.2) h4
      have hstrict := weightedRealSum_lt_of_exists_pos_lt hf g mix.terms mix.weights_nonneg hle_all ⟨e, hmem, hwe, hfe_lt⟩
      rw [hsum_hf, hsum_g] at hstrict
      exact Std.Irrefl.irrefl H hstrict

private def cDiag2 (p q : F) : CMat 2 F :=
  fun i j => if i.val = j.val then (if i.val = 0 then cOfReal p else cOfReal q) else cZero

private theorem cKron3_cDiag2 (a0 a1 b0 b1 c0 c1 : F) (i j : Fin 8) :
    cKron3 (cDiag2 a0 a1) (cDiag2 b0 b1) (cDiag2 c0 c1) i j =
      if i.val = j.val then
        cOfReal ((if i.val / 4 = 0 then a0 else a1) *
                 (if i.val % 4 / 2 = 0 then b0 else b1) *
                 (if i.val % 4 % 2 = 0 then c0 else c1))
      else cZero := by
  by_cases hij : i.val = j.val
  · have hij' : i = j := Fin.ext hij
    subst hij'
    simp only [cKron3, cKron2, cDiag2, ↓reduceIte]
    split <;> split <;> split <;> (apply cpx_ext_eq <;> (simp <;> grind))
  · have hne : i.val / 4 ≠ j.val / 4 ∨ i.val % 4 / 2 ≠ j.val % 4 / 2 ∨ i.val % 4 % 2 ≠ j.val % 4 % 2 := by omega
    simp only [cKron3, cKron2, cDiag2, hij, ↓reduceIte]
    rcases hne with h1' | h2' | h3'
    · simp only [h1', ↓reduceIte]; apply cpx_ext_eq <;> simp
    · simp only [h2', ↓reduceIte]; split <;> (apply cpx_ext_eq <;> simp)
    · simp only [h3', ↓reduceIte]; split <;> split <;> (apply cpx_ext_eq <;> simp)

private theorem case3_diag_val (ta : F) (i j : Fin 8) :
    cmScale8 ((1 : F) / 8) (cmAdd8 cmId8 (cmScale8 ta cDiagD)) i j =
      if i.val = j.val then
        cOfReal ((1 + (if i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 4 then 2 * ta else -(2 * ta))) / 8)
      else cZero := by
  have hZ : cpZ (F := F) = cDiag2 1 (-1) := by
    funext x y'; revert x y'; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (apply cpx_ext_eq <;> simp [cDiag2])
  have hI : cpI (F := F) = cDiag2 1 1 := by
    funext x y'; revert x y'; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (apply cpx_ext_eq <;> simp [cDiag2])
  have hZII : cZII (F := F) = cKron3 (cDiag2 1 (-1)) (cDiag2 1 1) (cDiag2 1 1) := by rw [cZII, hZ, hI]
  have hIZI : cIZI (F := F) = cKron3 (cDiag2 1 1) (cDiag2 1 (-1)) (cDiag2 1 1) := by rw [cIZI, hZ, hI]
  have hIIZ : cIIZ (F := F) = cKron3 (cDiag2 1 1) (cDiag2 1 1) (cDiag2 1 (-1)) := by rw [cIIZ, hZ, hI]
  have hZZZ : cZZZ (F := F) = cKron3 (cDiag2 1 (-1)) (cDiag2 1 (-1)) (cDiag2 1 (-1)) := by rw [cZZZ, hZ]
  simp only [cmScale8, cmAdd8, cmSub8, cDiagD, hZII, hIZI, hIIZ, hZZZ, cKron3_cDiag2, cmId8]
  by_cases hij : i.val = j.val
  · simp only [hij, ↓reduceIte]
    revert i
    refine fin8_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (intro _; apply cpx_ext_eq <;> (simp <;> grind))
  · simp only [hij, ↓reduceIte]
    apply cpx_ext_eq <;> simp

private theorem linear_xy_scalar_comb (wX wY su sv r03 tu tv Hr03 A B C : F)
    (h1 : wX + wY = Hr03) (h2 : wX * su * r03 = tu) (h3 : wY * sv * r03 = tv) :
    wX / 8 * (A + su * (r03 * B)) + wY / 8 * (A + sv * (r03 * C)) =
      Hr03 / 8 * A + 1 / 8 * (tu * B + tv * C) := by
  rw [← h1, ← h2, ← h3]; grind

private theorem diag_cancel_pos (A B : F) :
    A / 8 + (1 + B - A) / 8 * (1 / 8 * (2 * 2 * 2)) = (1 + B) / 8 := by
  have _ : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one; grind

private theorem diag_cancel_neg (A B : F) :
    A / 8 + (1 - B - A) / 8 * (1 / 8 * (2 * 2 * 2)) = (1 + -B) / 8 := by
  have _ : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one; grind

/-- Exact quartic sufficiency for Type II Case 3 over ANY OrderedField F containing
    k >= 1 with k^4 * (1 - 2*t*a) = 1 + 2*t*a: constructs an explicit 16-term
    nonnegative ConvexMixture (4 X-boosted + 4 Y-boosted + 8 computational basis states)! -/
theorem case3_quartic_sufficiency (t a u v k : F)
    (ht : (0 : F) ≤ t) (ha : (0 : F) ≤ a) (hy : 2 * t * a < 1)
    (hk1 : (1 : F) ≤ k) (hk_eq : k ^ 4 * (1 - 2 * t * a) = 1 + 2 * t * a)
    (hH : (t * (fAbs u + fAbs v)) ^ 4 ≤ (1 + 2 * t * a) * (1 - 2 * t * a) ^ 3) :
    IsSeparable (case3TypeIINoisy t a u v) := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  let y := 2 * t * a
  let H := t * (fAbs u + fAbs v)
  have hy0 : (0 : F) ≤ y := mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (by grind : (0 : F) ≤ 2) ht) ha
  have hH0 : (0 : F) ≤ H := mul_nonneg_of_nonneg ht (by have := fAbs_nonneg u; have := fAbs_nonneg v; grind)
  have hk_pos : (0 : F) < k := by grind
  have hk_ne : k ≠ 0 := by grind
  have hk2_pos : (0 : F) < k ^ 2 + 1 := by have := sq_nonneg k; grind
  have hk2_ne : k ^ 2 + 1 ≠ 0 := by grind
  let z0 : F := (k ^ 2 - 1) / (k ^ 2 + 1)
  let r0 : F := (2 * k) / (k ^ 2 + 1)
  have hr0_pos : (0 : F) < r0 := div_pos_of_pos (by grind) hk2_pos
  have hr0_ne : r0 ≠ 0 := by grind
  have hr03_pos : (0 : F) < r0 ^ 3 := cube_pos_of_pos hr0_pos
  have hzr_unit : z0 ^ 2 + r0 ^ 2 = 1 := by dsimp only [z0, r0]; grind
  let su : F := by classical exact if (0 : F) ≤ u then 1 else -1
  let sv : F := by classical exact if (0 : F) ≤ v then 1 else -1
  have hsu2 : su ^ 2 = 1 := by dsimp only [su]; by_cases h : (0 : F) ≤ u <;> simp [h] <;> grind
  have hsv2 : sv ^ 2 = 1 := by dsimp only [sv]; by_cases h : (0 : F) ≤ v <;> simp [h] <;> grind
  have hsu_abs : su * fAbs u = u := by
    dsimp only [su]; by_cases h : (0 : F) ≤ u
    · simp only [h, ↓reduceIte, fAbs_of_nonneg h]; grind
    · simp only [h, ↓reduceIte, fAbs_of_neg h]; grind
  have hsv_abs : sv * fAbs v = v := by
    dsimp only [sv]; by_cases h : (0 : F) ≤ v
    · simp only [h, ↓reduceIte, fAbs_of_nonneg h]; grind
    · simp only [h, ↓reduceIte, fAbs_of_neg h]; grind
  -- Diagonal budget inequalities: H*k^3 <= 1+y, H*k <= 1+y, H/k <= 1-y, H/k^3 <= 1-y
  have hk3_pos : (0 : F) < k ^ 3 := cube_pos_of_pos hk_pos
  have hk4_pos : (0 : F) < k ^ 4 := pow4_pos_of_pos hk_pos
  have h1my_pos : (0 : F) < 1 - y := by grind
  have h1py_nn : (0 : F) ≤ 1 + y := by grind
  have h1my_nn : (0 : F) ≤ 1 - y := by grind
  have hbudget_k3 : H * k ^ 3 ≤ 1 + y := by
    apply le_of_pow4_le_pow4 h1py_nn
    have h1my3_pos : (0 : F) < (1 - y) ^ 3 := cube_pos_of_pos h1my_pos
    apply le_of_mul_le_mul_pos_right h1my3_pos
    have hid1 : (H * k ^ 3) ^ 4 * (1 - y) ^ 3 = H ^ 4 * (k ^ 4 * (1 - y)) ^ 3 := by grind
    rw [hid1, hk_eq]
    have h1py3_nn : (0 : F) ≤ (1 + y) ^ 3 := cube_nonneg_of_nonneg h1py_nn
    have hm := mul_le_mul_of_nonneg_right hH h1py3_nn
    have hrhs : (1 + y) * (1 - y) ^ 3 * (1 + y) ^ 3 = (1 + y) ^ 4 * (1 - y) ^ 3 := by grind
    rw [hrhs] at hm
    exact hm
  have hbudget_k1 : H * k ≤ 1 + y := by
    have hk_le_k3 : k ≤ k ^ 3 := by
      have h1 : (1 : F) ≤ k ^ 2 := by have := mul_le_mul_nonneg (by grind : (0 : F) ≤ 1) hk1 (by grind : (0 : F) ≤ 1) hk1; grind
      have h2 := mul_le_mul_of_nonneg_left h1 (by grind : (0 : F) ≤ k)
      grind
    have hm := mul_le_mul_of_nonneg_left hk_le_k3 hH0
    exact Std.IsPreorder.le_trans _ _ _ hm hbudget_k3
  have hbudget_invk : H / k ≤ 1 - y := by
    apply le_of_pow4_le_pow4 h1my_nn
    apply le_of_mul_le_mul_pos_right hk4_pos
    have hid1 : (H / k) ^ 4 * k ^ 4 = H ^ 4 := by
      have : (H / k) ^ 4 * k ^ 4 = (H / k * k) ^ 4 := by grind
      have hc : H / k * k = H := by
        rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Semiring.mul_assoc,
            Lean.Grind.CommRing.mul_comm k⁻¹ k, Lean.Grind.Field.mul_inv_cancel hk_ne, of_mul_one]
      rw [this, hc]
    have hid2 : (1 - y) ^ 4 * k ^ 4 = (k ^ 4 * (1 - y)) * (1 - y) ^ 3 := by grind
    rw [hid1, hid2, hk_eq]
    exact hH
  have hbudget_invk3 : H / k ^ 3 ≤ 1 - y := by
    have h1 : k ≤ k ^ 3 := by
      have h2 : (1 : F) ≤ k ^ 2 := by have := mul_le_mul_nonneg (by grind : (0 : F) ≤ 1) hk1 (by grind : (0 : F) ≤ 1) hk1; grind
      have h3 := mul_le_mul_of_nonneg_left h2 (by grind : (0 : F) ≤ k)
      grind
    have hinv_le : (k ^ 3)⁻¹ ≤ k⁻¹ := by
      apply le_of_mul_le_mul_pos_right hk3_pos
      apply le_of_mul_le_mul_pos_right hk_pos
      have hne3 : k ^ 3 ≠ 0 := by grind
      have e1 : (k ^ 3)⁻¹ * k ^ 3 * k = k := by
        rw [Lean.Grind.CommRing.mul_comm (k ^ 3)⁻¹ (k ^ 3), Lean.Grind.Field.mul_inv_cancel hne3, of_one_mul]
      have e2 : k⁻¹ * k ^ 3 * k = k ^ 3 := by
        rw [Lean.Grind.Semiring.mul_assoc, Lean.Grind.CommRing.mul_comm (k ^ 3) k,
            ← Lean.Grind.Semiring.mul_assoc, Lean.Grind.CommRing.mul_comm k⁻¹ k,
            Lean.Grind.Field.mul_inv_cancel hk_ne, of_one_mul]
      rw [e1, e2]; exact h1
    have hm := mul_le_mul_of_nonneg_left hinv_le hH0
    simp only [← Lean.Grind.Field.div_eq_mul_inv] at hm
    exact Std.IsPreorder.le_trans _ _ _ hm hbudget_invk
  -- Mixture weights (all >= 0)
  let wX : F := (t * fAbs u) / r0 ^ 3
  let wY : F := (t * fAbs v) / r0 ^ 3
  let rem0 : F := (1 + y - H * k ^ 3) / 8
  let rem1 : F := (1 + y - H * k) / 8
  let rem2 : F := (1 - y - H / k) / 8
  let rem3 : F := (1 - y - H / k ^ 3) / 8
  have hwX_nn : (0 : F) ≤ wX := div_nonneg_of_nonneg (mul_nonneg_of_nonneg ht (fAbs_nonneg u)) hr03_pos
  have hwY_nn : (0 : F) ≤ wY := div_nonneg_of_nonneg (mul_nonneg_of_nonneg ht (fAbs_nonneg v)) hr03_pos
  have hwXq_nn : (0 : F) ≤ wX / 4 := div_nonneg_of_nonneg hwX_nn (by grind)
  have hwYq_nn : (0 : F) ≤ wY / 4 := div_nonneg_of_nonneg hwY_nn (by grind)
  have hrem0_nn : (0 : F) ≤ rem0 := div_nonneg_of_nonneg (by grind) (by grind)
  have hrem1_nn : (0 : F) ≤ rem1 := div_nonneg_of_nonneg (by grind) (by grind)
  have hrem2_nn : (0 : F) ≤ rem2 := div_nonneg_of_nonneg (by grind) (by grind)
  have hrem3_nn : (0 : F) ≤ rem3 := div_nonneg_of_nonneg (by grind) (by grind)
  -- BlochBall atoms
  let bXp : BlochBall F := ⟨z0, r0, 0, by grind⟩
  let bXm : BlochBall F := ⟨z0, -r0, 0, by grind⟩
  let bXsp : BlochBall F := ⟨z0, su * r0, 0, by
    have : (su * r0) ^ 2 = su ^ 2 * r0 ^ 2 := by grind
    rw [show z0 ^ 2 + (su * r0) ^ 2 + 0 ^ 2 = z0 ^ 2 + su ^ 2 * r0 ^ 2 by grind, hsu2]; grind⟩
  let bXsm : BlochBall F := ⟨z0, -(su * r0), 0, by
    have : (-(su * r0)) ^ 2 = su ^ 2 * r0 ^ 2 := by grind
    rw [show z0 ^ 2 + (-(su * r0)) ^ 2 + 0 ^ 2 = z0 ^ 2 + su ^ 2 * r0 ^ 2 by grind, hsu2]; grind⟩
  let bYp : BlochBall F := ⟨z0, 0, r0, by grind⟩
  let bYm : BlochBall F := ⟨z0, 0, -r0, by grind⟩
  let bYsp : BlochBall F := ⟨z0, 0, sv * r0, by
    have : (sv * r0) ^ 2 = sv ^ 2 * r0 ^ 2 := by grind
    rw [show z0 ^ 2 + 0 ^ 2 + (sv * r0) ^ 2 = z0 ^ 2 + sv ^ 2 * r0 ^ 2 by grind, hsv2]; grind⟩
  let bYsm : BlochBall F := ⟨z0, 0, -(sv * r0), by
    have : (-(sv * r0)) ^ 2 = sv ^ 2 * r0 ^ 2 := by grind
    rw [show z0 ^ 2 + 0 ^ 2 + (-(sv * r0)) ^ 2 = z0 ^ 2 + sv ^ 2 * r0 ^ 2 by grind, hsv2]; grind⟩
  let bUp : BlochBall F := ⟨1, 0, 0, by grind⟩
  let bDn : BlochBall F := ⟨-1, 0, 0, by grind⟩
  let terms : List (F × ProdState F) :=
    [ (wX / 4, ⟨bXp, bXp, bXsp⟩), (wX / 4, ⟨bXp, bXm, bXsm⟩),
      (wX / 4, ⟨bXm, bXp, bXsm⟩), (wX / 4, ⟨bXm, bXm, bXsp⟩),
      (wY / 4, ⟨bYp, bYp, bYsp⟩), (wY / 4, ⟨bYp, bYm, bYsm⟩),
      (wY / 4, ⟨bYm, bYp, bYsm⟩), (wY / 4, ⟨bYm, bYm, bYsp⟩),
      (rem0, ⟨bUp, bUp, bUp⟩), (rem1, ⟨bUp, bUp, bDn⟩),
      (rem1, ⟨bUp, bDn, bUp⟩), (rem2, ⟨bUp, bDn, bDn⟩),
      (rem1, ⟨bDn, bUp, bUp⟩), (rem2, ⟨bDn, bUp, bDn⟩),
      (rem2, ⟨bDn, bDn, bUp⟩), (rem3, ⟨bDn, bDn, bDn⟩) ]
  have hnn : ∀ entry ∈ terms, (0 : F) ≤ entry.1 := by
    intro entry hentry
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hentry
    rcases hentry with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hsumw : sumWeights terms = 1 := by
    simp only [terms, sumWeights]
    have hinv_id := inv_r0_cube_id k hk_ne hk2_ne h01
    have hwx_wy : wX + wY = H / r0 ^ 3 := by
      dsimp only [wX, wY, H]
      rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]
      grind
    have hHr0 : H / r0 ^ 3 = H * (k ^ 3 + 3 * k + 3 / k + 1 / k ^ 3) / 8 := by
      have h1 : H / r0 ^ 3 = H * ((1 : F) / r0 ^ 3) := by
        rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv, of_one_mul]
      rw [h1]
      change H * ((1 : F) / ((2 * k) / (k ^ 2 + 1)) ^ 3) = _
      rw [hinv_id]
      grind
    have hrem_sum : rem0 + 3 * rem1 + 3 * rem2 + rem3 =
        1 - H * (k ^ 3 + 3 * k + 3 / k + 1 / k ^ 3) / 8 := by
      dsimp only [rem0, rem1, rem2, rem3]
      grind
    have htot : wX / 4 + (wX / 4 + (wX / 4 + (wX / 4 +
        (wY / 4 + (wY / 4 + (wY / 4 + (wY / 4 +
        (rem0 + (rem1 + (rem1 + (rem2 + (rem1 + (rem2 + (rem2 + (rem3 + 0))))))))))))))) =
        (wX + wY) + (rem0 + 3 * rem1 + 3 * rem2 + rem3) := by grind
    rw [htot, hwx_wy, hHr0, hrem_sum]
    grind
  refine ⟨⟨terms, hnn, hsumw⟩, ?_⟩
  -- Matrix equality: collapse the 4 X-terms and 4 Y-terms via eval4_parity_signed_u!
  let Ik : CMat 2 F := fun i j => cAdd (cpI i j) (cScale z0 (cpZ i j))
  let Px : CMat 2 F := fun i j => cScale r0 (cpX i j)
  let Py : CMat 2 F := fun i j => cScale r0 (cpY i j)
  have hxP : cBloch2 z0 r0 0 = fun i j => cAdd (Ik i j) (Px i j) := by
    funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (apply cpx_ext_eq <;> (simp [Ik, Px] <;> grind))
  have hxM : cBloch2 z0 (-r0) 0 = fun i j => cSub (Ik i j) (Px i j) := by
    funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (apply cpx_ext_eq <;> (simp [Ik, Px] <;> grind))
  have hxSP : cBloch2 z0 (su * r0) 0 = fun i j => cAdd (Ik i j) (cScale su (Px i j)) := by
    funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (apply cpx_ext_eq <;> (simp [Ik, Px] <;> grind))
  have hxSM : cBloch2 z0 (-(su * r0)) 0 = fun i j => cSub (Ik i j) (cScale su (Px i j)) := by
    funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (apply cpx_ext_eq <;> (simp [Ik, Px] <;> grind))
  have hyP : cBloch2 z0 0 r0 = fun i j => cAdd (Ik i j) (Py i j) := by
    funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (apply cpx_ext_eq <;> (simp [Ik, Py] <;> grind))
  have hyM : cBloch2 z0 0 (-r0) = fun i j => cSub (Ik i j) (Py i j) := by
    funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (apply cpx_ext_eq <;> (simp [Ik, Py] <;> grind))
  have hySP : cBloch2 z0 0 (sv * r0) = fun i j => cAdd (Ik i j) (cScale sv (Py i j)) := by
    funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (apply cpx_ext_eq <;> (simp [Ik, Py] <;> grind))
  have hySM : cBloch2 z0 0 (-(sv * r0)) = fun i j => cSub (Ik i j) (cScale sv (Py i j)) := by
    funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (apply cpx_ext_eq <;> (simp [Ik, Py] <;> grind))
  have hXsum := eval4_parity_signed_u wX su Ik Px
    ⟨bXp, bXp, bXsp⟩ ⟨bXp, bXm, bXsm⟩ ⟨bXm, bXp, bXsm⟩ ⟨bXm, bXm, bXsp⟩
    (by simp only [ProdState.toMat, prodRhoComplex, bXp, bXsp, hxP, hxSP])
    (by simp only [ProdState.toMat, prodRhoComplex, bXp, bXm, bXsm, hxP, hxM, hxSM])
    (by simp only [ProdState.toMat, prodRhoComplex, bXm, bXp, bXsm, hxM, hxP, hxSM])
    (by simp only [ProdState.toMat, prodRhoComplex, bXm, bXsp, hxM, hxSP])
  have hYsum := eval4_parity_signed_u wY sv Ik Py
    ⟨bYp, bYp, bYsp⟩ ⟨bYp, bYm, bYsm⟩ ⟨bYm, bYp, bYsm⟩ ⟨bYm, bYm, bYsp⟩
    (by simp only [ProdState.toMat, prodRhoComplex, bYp, bYsp, hyP, hySP])
    (by simp only [ProdState.toMat, prodRhoComplex, bYp, bYm, bYsm, hyP, hyM, hySM])
    (by simp only [ProdState.toMat, prodRhoComplex, bYm, bYp, bYsm, hyM, hyP, hySM])
    (by simp only [ProdState.toMat, prodRhoComplex, bYm, bYsp, hyM, hySP])
  -- Rewrite Px^3 = r0^3 * XXX and Py^3 = r0^3 * YYY
  have hPx3 : cKron3 Px Px Px = cmScale8 (r0 ^ 3) cXXX := by
    funext i j; apply cpx_ext_eq <;> (simp [Px, cXXX, cKron3, cKron2] <;> grind)
  have hPy3 : cKron3 Py Py Py = cmScale8 (r0 ^ 3) cYYY := by
    funext i j; apply cpx_ext_eq <;> (simp [Py, cYYY, cKron3, cKron2] <;> grind)
  have hr03_ne : r0 ^ 3 ≠ 0 := by grind
  have hcoeffX : wX * su * r0 ^ 3 = t * u := by
    dsimp only [wX]
    rw [Lean.Grind.Field.div_eq_mul_inv]
    have h1 : t * fAbs u * (r0 ^ 3)⁻¹ * su * r0 ^ 3 = t * (su * fAbs u) * ((r0 ^ 3) * (r0 ^ 3)⁻¹) := by grind
    rw [h1, Lean.Grind.Field.mul_inv_cancel hr03_ne, of_mul_one, hsu_abs]
  have hcoeffY : wY * sv * r0 ^ 3 = t * v := by
    dsimp only [wY]
    rw [Lean.Grind.Field.div_eq_mul_inv]
    have h1 : t * fAbs v * (r0 ^ 3)⁻¹ * sv * r0 ^ 3 = t * (sv * fAbs v) * ((r0 ^ 3) * (r0 ^ 3)⁻¹) := by grind
    rw [h1, Lean.Grind.Field.mul_inv_cancel hr03_ne, of_mul_one, hsv_abs]
  have hXY_comb :
      cmAdd8 (cmScale8 (wX / 8) (cmAdd8 (cKron3 Ik Ik Ik) (cmScale8 su (cKron3 Px Px Px))))
             (cmScale8 (wY / 8) (cmAdd8 (cKron3 Ik Ik Ik) (cmScale8 sv (cKron3 Py Py Py)))) =
      cmAdd8 (cmScale8 ((H / r0 ^ 3) / 8) (cKron3 Ik Ik Ik))
             (cmScale8 ((1 : F) / 8) (cmAdd8 (cmScale8 (t * u) cXXX) (cmScale8 (t * v) cYYY))) := by
    rw [hPx3, hPy3]
    have hwsum : wX + wY = H / r0 ^ 3 := by
      dsimp only [wX, wY, H]
      rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]
      grind
    funext i j
    apply cpx_ext_eq
    · simp only [cmAdd8, cmScale8, cAdd, cScale]
      exact linear_xy_scalar_comb wX wY su sv (r0 ^ 3) (t * u) (t * v) (H / r0 ^ 3)
        (cKron3 Ik Ik Ik i j).re (cXXX i j).re (cYYY i j).re hwsum hcoeffX hcoeffY
    · simp only [cmAdd8, cmScale8, cAdd, cScale]
      exact linear_xy_scalar_comb wX wY su sv (r0 ^ 3) (t * u) (t * v) (H / r0 ^ 3)
        (cKron3 Ik Ik Ik i j).im (cXXX i j).im (cYYY i j).im hwsum hcoeffX hcoeffY
  -- Express evalWeightedList terms cleanly
  let diagSum : CMat 8 F :=
    cmAdd8 (cmScale8 rem0 (ProdState.mk bUp bUp bUp).toMat)
      (cmAdd8 (cmScale8 rem1 (ProdState.mk bUp bUp bDn).toMat)
        (cmAdd8 (cmScale8 rem1 (ProdState.mk bUp bDn bUp).toMat)
          (cmAdd8 (cmScale8 rem2 (ProdState.mk bUp bDn bDn).toMat)
            (cmAdd8 (cmScale8 rem1 (ProdState.mk bDn bUp bUp).toMat)
              (cmAdd8 (cmScale8 rem2 (ProdState.mk bDn bUp bDn).toMat)
                (cmAdd8 (cmScale8 rem2 (ProdState.mk bDn bDn bUp).toMat)
                        (cmScale8 rem3 (ProdState.mk bDn bDn bDn).toMat)))))))
  have heval : evalWeightedList terms =
      cmAdd8
        (cmAdd8 (cmScale8 ((H / r0 ^ 3) / 8) (cKron3 Ik Ik Ik)) diagSum)
        (cmScale8 ((1 : F) / 8) (cmAdd8 (cmScale8 (t * u) cXXX) (cmScale8 (t * v) cYYY))) := by
    have hstep : evalWeightedList terms =
        cmAdd8
          (cmAdd8 (cmScale8 (wX / 8) (cmAdd8 (cKron3 Ik Ik Ik) (cmScale8 su (cKron3 Px Px Px))))
                  (cmScale8 (wY / 8) (cmAdd8 (cKron3 Ik Ik Ik) (cmScale8 sv (cKron3 Py Py Py)))))
          diagSum := by
      simp only [terms, evalWeightedList, cmAdd8_zero_right_u, diagSum]
      rw [← hXsum, ← hYsum]
      simp only [cmAdd8_assoc_u]
    rw [hstep, hXY_comb]
    funext i j; apply cpx_ext_eq <;> (simp <;> grind)
  -- Check the diagonal part equals (I + (t*a)*cDiagD) / 8 structurally (zero timeout!)
  have hIk_d2 : Ik = cDiag2 (k * r0) (r0 / k) := by
    have h1pz : 1 + z0 = k * r0 := by dsimp only [z0, r0]; grind
    have h1mz : 1 - z0 = r0 / k := by dsimp only [z0, r0]; grind
    funext i j; revert i j
    refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;>
      (apply cpx_ext_eq <;> (simp [Ik, cDiag2]; try grind))
  have hbUp_d2 : cBloch2 (1 : F) 0 0 = cDiag2 2 0 := by
    funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (apply cpx_ext_eq <;> (simp [cDiag2] <;> grind))
  have hbDn_d2 : cBloch2 (-1 : F) 0 0 = cDiag2 0 2 := by
    funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (apply cpx_ext_eq <;> (simp [cDiag2] <;> grind))
  have hdiag_eq :
      cmAdd8 (cmScale8 ((H / r0 ^ 3) / 8) (cKron3 Ik Ik Ik)) diagSum =
      cmScale8 ((1 : F) / 8) (cmAdd8 cmId8 (cmScale8 (t * a) cDiagD)) := by
    have hk_r0_1 : (H / r0 ^ 3) / 8 * (k * r0 * (k * r0) * (k * r0)) = (H * k ^ 3) / 8 := by
      rw [Lean.Grind.Field.div_eq_mul_inv H (r0 ^ 3)]
      have h1 : H * (r0 ^ 3)⁻¹ / 8 * (k * r0 * (k * r0) * (k * r0)) =
          H * k ^ 3 / 8 * ((r0 ^ 3) * (r0 ^ 3)⁻¹) := by grind
      rw [h1, Lean.Grind.Field.mul_inv_cancel hr03_ne, of_mul_one]
    have hk_r0_2 : (H / r0 ^ 3) / 8 * (k * r0 * (k * r0) * (r0 / k)) = (H * k) / 8 := by
      rw [Lean.Grind.Field.div_eq_mul_inv H (r0 ^ 3), Lean.Grind.Field.div_eq_mul_inv r0 k]
      have h1 : H * (r0 ^ 3)⁻¹ / 8 * (k * r0 * (k * r0) * (r0 * k⁻¹)) =
          H * k / 8 * ((r0 ^ 3) * (r0 ^ 3)⁻¹) * (k * k⁻¹) := by grind
      rw [h1, Lean.Grind.Field.mul_inv_cancel hr03_ne, Lean.Grind.Field.mul_inv_cancel hk_ne, of_mul_one, of_mul_one]
    have hk_r0_2b : (H / r0 ^ 3) / 8 * (k * r0 * (r0 / k) * (k * r0)) = (H * k) / 8 := by
      rw [show k * r0 * (r0 / k) * (k * r0) = k * r0 * (k * r0) * (r0 / k) by grind, hk_r0_2]
    have hk_r0_2c : (H / r0 ^ 3) / 8 * (r0 / k * (k * r0) * (k * r0)) = (H * k) / 8 := by
      rw [show r0 / k * (k * r0) * (k * r0) = k * r0 * (k * r0) * (r0 / k) by grind, hk_r0_2]
    have hk_r0_3 : (H / r0 ^ 3) / 8 * (k * r0 * (r0 / k) * (r0 / k)) = (H / k) / 8 := by
      rw [Lean.Grind.Field.div_eq_mul_inv H (r0 ^ 3), Lean.Grind.Field.div_eq_mul_inv r0 k,
          Lean.Grind.Field.div_eq_mul_inv H k]
      have h1 : H * (r0 ^ 3)⁻¹ / 8 * (k * r0 * (r0 * k⁻¹) * (r0 * k⁻¹)) =
          H * k⁻¹ / 8 * ((r0 ^ 3) * (r0 ^ 3)⁻¹) * (k * k⁻¹) := by grind
      rw [h1, Lean.Grind.Field.mul_inv_cancel hr03_ne, Lean.Grind.Field.mul_inv_cancel hk_ne, of_mul_one, of_mul_one]
    have hk_r0_3b : (H / r0 ^ 3) / 8 * (r0 / k * (k * r0) * (r0 / k)) = (H / k) / 8 := by
      rw [show r0 / k * (k * r0) * (r0 / k) = k * r0 * (r0 / k) * (r0 / k) by grind, hk_r0_3]
    have hk_r0_3c : (H / r0 ^ 3) / 8 * (r0 / k * (r0 / k) * (k * r0)) = (H / k) / 8 := by
      rw [show r0 / k * (r0 / k) * (k * r0) = k * r0 * (r0 / k) * (r0 / k) by grind, hk_r0_3]
    have hk_r0_4 : (H / r0 ^ 3) / 8 * ((r0 / k) * (r0 / k) * (r0 / k)) = (H / k ^ 3) / 8 := by
      rw [Lean.Grind.Field.div_eq_mul_inv H (r0 ^ 3), Lean.Grind.Field.div_eq_mul_inv r0 k,
          Lean.Grind.Field.div_eq_mul_inv H (k ^ 3)]
      have h1 : H * (r0 ^ 3)⁻¹ / 8 * (r0 * k⁻¹ * (r0 * k⁻¹) * (r0 * k⁻¹)) =
          H * (k ^ 3)⁻¹ / 8 * ((r0 ^ 3) * (r0 ^ 3)⁻¹) := by
        have hk3inv : (k⁻¹) ^ 3 = (k ^ 3)⁻¹ := by
          have hne3 : k ^ 3 ≠ 0 := by grind
          have hmul : k ^ 3 * (k⁻¹) ^ 3 = 1 := by
            have : k ^ 3 * (k⁻¹) ^ 3 = (k * k⁻¹) ^ 3 := by grind
            rw [this, Lean.Grind.Field.mul_inv_cancel hk_ne]; grind
          have h2 : (k ^ 3)⁻¹ * (k ^ 3 * (k⁻¹) ^ 3) = (k ^ 3)⁻¹ * 1 := congrArg ((k ^ 3)⁻¹ * ·) hmul
          rw [← Lean.Grind.Semiring.mul_assoc, Lean.Grind.CommRing.mul_comm (k ^ 3)⁻¹ (k ^ 3),
              Lean.Grind.Field.mul_inv_cancel hne3, of_one_mul, of_mul_one] at h2
          exact h2
        rw [← hk3inv]; grind
      rw [h1, Lean.Grind.Field.mul_inv_cancel hr03_ne, of_mul_one]
    funext i j
    rw [case3_diag_val (t * a) i j]
    simp only [diagSum, ProdState.toMat, prodRhoComplex, bUp, bDn, hIk_d2, hbUp_d2, hbDn_d2,
               cmAdd8, cmScale8, cKron3_cDiag2]
    by_cases hij : i.val = j.val
    · have hij' : i = j := Fin.ext hij
      subst hij'
      clear hij
      simp only [↓reduceIte]
      revert i
      refine fin8_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (
        apply cpx_ext_eq
        · simp [rem0, rem1, rem2, rem3, y]
          try rw [hk_r0_1]
          try rw [hk_r0_2]
          try rw [hk_r0_2b]
          try rw [hk_r0_2c]
          try rw [hk_r0_3]
          try rw [hk_r0_3b]
          try rw [hk_r0_3c]
          try rw [hk_r0_4]
          rw [show 2 * (t * a) = 2 * t * a by exact (Lean.Grind.Semiring.mul_assoc 2 t a).symm]
          first | exact diag_cancel_pos _ _ | exact diag_cancel_neg _ _
        · simp)
    · simp only [hij, ↓reduceIte]
      apply cpx_ext_eq <;> simp
  change evalWeightedList terms = case3TypeIINoisy t a u v
  rw [heval, hdiag_eq]
  funext i j; apply cpx_ext_eq <;> (simp [case3TypeIINoisy, case3TypeIIRho] <;> grind)

/-- Calculus-free cubic stationarity identity for Case 3:
    16*y^2*(1+y)*(1-y)^3 - ((1+2*y)*(1-y)^2)^2 = (1-y)^3*(20*y^3 + 16*y^2 - 3*y - 1). -/
theorem case3_cubic_identity (y : F) :
    16 * y ^ 2 * ((1 + y) * (1 - y) ^ 3) - ((1 + 2 * y) * (1 - y) ^ 2) ^ 2 =
      (1 - y) ^ 3 * (20 * y ^ 3 + 16 * y ^ 2 - 3 * y - 1) := by
  grind

/-- Exact bracket 29/100 < r < 3/10 and uniqueness of the positive root of 20*y^3 + 16*y^2 - 3*y - 1 = 0
    without calculus or derivatives! -/
theorem case3_root_bracket_unique (r : F)
    (hr_pos : (0 : F) < r) (hr_root : 20 * r ^ 3 + 16 * r ^ 2 - 3 * r - 1 = 0) :
    (29 : F) / 100 < r ∧ r < (3 : F) / 10 ∧
    ∀ r2 : F, (0 : F) < r2 → 20 * r2 ^ 3 + 16 * r2 ^ 2 - 3 * r2 - 1 = 0 → r2 = r := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hmono : ∀ a b : F, (0 : F) < a → a < b →
      a * (20 * b ^ 3 + 16 * b ^ 2 - 3 * b - 1) - b * (20 * a ^ 3 + 16 * a ^ 2 - 3 * a - 1) > 0 := by
    intro a b ha hab
    have hb : (0 : F) < b := by grind
    have hid : a * (20 * b ^ 3 + 16 * b ^ 2 - 3 * b - 1) - b * (20 * a ^ 3 + 16 * a ^ 2 - 3 * a - 1) =
        (b - a) * (20 * a * b * (a + b) + 16 * a * b + 1) := by grind
    rw [hid]
    have hsum_pos : (0 : F) < a + b := by grind
    have h20a : (0 : F) < 20 * a := mul_pos_of_pos (by grind : (0 : F) < 20) ha
    have h16a : (0 : F) < 16 * a := mul_pos_of_pos (by grind : (0 : F) < 16) ha
    have ht1 : (0 : F) < 20 * a * b * (a + b) :=
      mul_pos_of_pos (mul_pos_of_pos h20a hb) hsum_pos
    have ht2 : (0 : F) < 16 * a * b := mul_pos_of_pos h16a hb
    exact mul_pos_of_pos (by grind) (by grind)
  refine ⟨?_, ?_, ?_⟩
  · by_cases h : (29 : F) / 100 < r
    · exact h
    · exfalso
      by_cases heq : r = (29 : F) / 100
      · rw [heq] at hr_root; grind
      · have hlt : r < (29 : F) / 100 := by grind
        have hm := hmono r ((29 : F) / 100) hr_pos hlt
        rw [hr_root] at hm
        have hp29 : 20 * ((29 : F) / 100) ^ 3 + 16 * ((29 : F) / 100) ^ 2 - 3 * ((29 : F) / 100) - 1 < 0 := by grind
        have hmul := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hp29 hr_pos
        grind
  · by_cases h : r < (3 : F) / 10
    · exact h
    · exfalso
      by_cases heq : r = (3 : F) / 10
      · rw [heq] at hr_root; grind
      · have hlt : (3 : F) / 10 < r := by grind
        have hm := hmono ((3 : F) / 10) r (by grind) hlt
        rw [hr_root] at hm
        have hp30 : (0 : F) < 20 * ((3 : F) / 10) ^ 3 + 16 * ((3 : F) / 10) ^ 2 - 3 * ((3 : F) / 10) - 1 := by grind
        have hmul := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hp30 hr_pos
        grind
  · intro r2 hr2_pos hr2_root
    by_cases hlt : r2 < r
    · have hm := hmono r2 r hr2_pos hlt
      rw [hr_root, hr2_root] at hm; grind
    · by_cases hgt : r < r2
      · have hm := hmono r r2 hr_pos hgt
        rw [hr_root, hr2_root] at hm; grind
      · grind

private theorem case3_T_bracket (r T : F)
    (hr_pos : (0 : F) < r)
    (hr_root : 20 * r ^ 3 + 16 * r ^ 2 - 3 * r - 1 = 0)
    (h2 : 8 * r * (T - r ^ 2) = (1 + 2 * r) * (1 - r) ^ 2) :
    (2 : F) / 5 < T ∧ T < (4 : F) / 9 := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hbr := case3_root_bracket_unique r hr_pos hr_root
  have hr_lo : (29 : F) / 100 < r := hbr.1
  have hr_hi : r < (3 : F) / 10 := hbr.2.1
  have h8rT : 8 * r * T = 10 * r ^ 3 - 3 * r ^ 2 + 1 := by grind
  constructor
  · have hr2_lt : r ^ 2 < ((3 : F) / 10) ^ 2 := sq_lt_sq_of_pos hr_pos hr_hi
    have hgap : (0 : F) < 15 - 17 * r - 110 * r ^ 2 := by
      clear h2 hr_root hbr h8rT; grind
    have hid80 : 80 * r * (T - (2 : F) / 5) - (15 - 17 * r - 110 * r ^ 2) =
        10 * (8 * r * T - (10 * r ^ 3 - 3 * r ^ 2 + 1)) +
        5 * (20 * r ^ 3 + 16 * r ^ 2 - 3 * r - 1) := by
      clear h2 hr_root hbr hr_lo hr_hi h8rT hgap hr2_lt; grind
    rw [h8rT, hr_root] at hid80
    have hpos : (0 : F) < 80 * r * (T - (2 : F) / 5) := by
      clear h2 hr_root hbr hr_lo hr_hi h8rT hr2_lt; grind
    have h80_pos : (0 : F) < 80 * r := mul_pos_of_pos (by clear h2 hr_root hbr hr_lo hr_hi h8rT hr2_lt hid80 hgap hpos; grind) hr_pos
    have hsub_pos := pos_of_mul_pos_left h80_pos hpos
    clear h2 hr_root hbr hr_lo hr_hi h8rT hr2_lt hid80 hgap hpos h80_pos
    grind
  · have h29pos : (0 : F) < (29 : F) / 100 := by clear h2 hr_root hbr hr_lo hr_hi h8rT; grind
    have hr2_gt : ((29 : F) / 100) ^ 2 < r ^ 2 := sq_lt_sq_of_pos h29pos hr_lo
    have hgap : 27 - 37 * r - 198 * r ^ 2 < 0 := by
      clear h2 hr_root hbr h8rT; grind
    have hid144 : 144 * r * (T - (4 : F) / 9) - (27 - 37 * r - 198 * r ^ 2) =
        18 * (8 * r * T - (10 * r ^ 3 - 3 * r ^ 2 + 1)) +
        9 * (20 * r ^ 3 + 16 * r ^ 2 - 3 * r - 1) := by
      clear h2 hr_root hbr hr_lo hr_hi h8rT hgap hr2_gt h29pos; grind
    rw [h8rT, hr_root] at hid144
    have hneg : 144 * r * (T - (4 : F) / 9) < 0 := by
      clear h2 hr_root hbr hr_lo hr_hi h8rT hr2_gt h29pos; grind
    have h144_pos : (0 : F) < 144 * r := mul_pos_of_pos (by clear h2 hr_root hbr hr_lo hr_hi h8rT hr2_gt h29pos hid144 hgap hneg; grind) hr_pos
    have hsub_neg := neg_of_mul_neg_left h144_pos hneg
    clear h2 hr_root hbr hr_lo hr_hi h8rT hr2_gt h29pos hid144 hgap hneg h144_pos
    grind

private theorem case3_Q_pos (r T y : F)
    (hr_pos : (0 : F) < r) (hr_lo : (29 : F) / 100 < r) (hr_hi : r < (3 : F) / 10)
    (hT_lo : (2 : F) / 5 < T) (hT_hi : T < (4 : F) / 9)
    (hy0 : (0 : F) ≤ y) (hy2_lt_T : y ^ 2 < T) :
    (0 : F) < -5 * y ^ 2 + (2 - 10 * r) * y + 8 * T + 4 * r - 15 * r ^ 2 := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hy2_lt : y ^ 2 < (4 : F) / 9 := lt_of_lt_of_le_of hy2_lt_T ((Std.LawfulOrderLT.lt_iff _ _).mp hT_hi).1
  have hy_lt : y < (2 : F) / 3 := by
    apply lt_of_sq_lt_sq (by grind : (0 : F) ≤ (2 : F) / 3)
    have : ((2 : F) / 3) ^ 2 = (4 : F) / 9 := by grind
    grind
  have hr2_lt : r ^ 2 < (9 : F) / 100 := by
    have h := sq_lt_sq_of_pos hr_pos hr_hi
    have : ((3 : F) / 10) ^ 2 = (9 : F) / 100 := by grind
    grind
  have hlin : (-1 : F) * ((2 : F) / 3) ≤ (2 - 10 * r) * y := by
    have h1' : (-1 : F) ≤ 2 - 10 * r := by grind
    have h2' := mul_le_mul_of_nonneg_right h1' hy0
    grind
  grind

/-- Calculus-free global minimizer certificate for Case 3:
    proves both the exact residual factorization, the bracket 2/5 < T < 4/9, and that
    for ALL y in [0, 1] and any nonnegative s with s^2 = (1+y)*(1-y)^3,
    T <= y^2 + s/2 (with equality iff y = r)! -/
theorem case3_global_min_cert (r T y s : F)
    (hr_pos : (0 : F) < r)
    (hr_root : 20 * r ^ 3 + 16 * r ^ 2 - 3 * r - 1 = 0)
    (h1 : (1 + r) * (1 - r) ^ 3 = 4 * (T - r ^ 2) ^ 2)
    (h2 : 8 * r * (T - r ^ 2) = (1 + 2 * r) * (1 - r) ^ 2)
    (hy0 : (0 : F) ≤ y) (hy1 : y ≤ 1)
    (hs0 : (0 : F) ≤ s) (hs2 : s ^ 2 = (1 + y) * (1 - y) ^ 3) :
    (1 + y) * (1 - y) ^ 3 - 4 * (T - y ^ 2) ^ 2 =
      (y - r) ^ 2 * (-5 * y ^ 2 + (2 - 10 * r) * y + 8 * T + 4 * r - 15 * r ^ 2) ∧
    (2 : F) / 5 < T ∧ T < (4 : F) / 9 ∧
    T ≤ y ^ 2 + s / 2 ∧
    (T = y ^ 2 + s / 2 ↔ y = r) := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hbr := case3_root_bracket_unique r hr_pos hr_root
  have hr_lo : (29 : F) / 100 < r := hbr.1
  have hr_hi : r < (3 : F) / 10 := hbr.2.1
  have hfac : (1 + y) * (1 - y) ^ 3 - 4 * (T - y ^ 2) ^ 2 =
      (y - r) ^ 2 * (-5 * y ^ 2 + (2 - 10 * r) * y + 8 * T + 4 * r - 15 * r ^ 2) := by
    have res : (1 + y) * (1 - y) ^ 3 - 4 * (T - y ^ 2) ^ 2 =
        (y - r) ^ 2 * (-5 * y ^ 2 + (2 - 10 * r) * y + 8 * T + 4 * r - 15 * r ^ 2) +
        ((1 + r) * (1 - r) ^ 3 - 4 * (T - r ^ 2) ^ 2) +
        2 * (y - r) * (8 * r * (T - r ^ 2) - (1 + 2 * r) * (1 - r) ^ 2) := by
      clear h1 h2 hr_root hbr hr_lo hr_hi hs2
      grind
    rw [res, h1, h2]
    grind
  have hTbr := case3_T_bracket r T hr_pos hr_root h2
  have hT_lo : (2 : F) / 5 < T := hTbr.1
  have hT_hi : T < (4 : F) / 9 := hTbr.2
  have hmin : T ≤ y ^ 2 + s / 2 ∧ (T = y ^ 2 + s / 2 ↔ y = r) := by
    by_cases hy2 : T ≤ y ^ 2
    · refine ⟨by grind, ?_⟩
      constructor
      · intro heq
        have hs_eq0 : s = 0 := by grind
        have hy_eq_T : y ^ 2 = T := by grind
        rw [hs_eq0] at hs2
        have h1py_pos : (0 : F) < 1 + y := by grind
        have h1my0 : 1 - y = 0 := by
          by_cases hne : 1 - y = 0
          · exact hne
          · have hp : (0 : F) < 1 - y := by clear h1 h2 hr_root hbr hfac hTbr; grind
            have h3 : (0 : F) < (1 + y) * (1 - y) ^ 3 := mul_pos_of_pos h1py_pos (cube_pos_of_pos hp)
            rw [← hs2] at h3
            clear h1 h2 hr_root hbr hfac hTbr hs2 hp h1py_pos
            grind
        have hy_one : y = 1 := by clear h1 h2 hr_root hbr hfac hTbr hs2; grind
        rw [hy_one] at hy_eq_T
        clear h1 h2 hr_root hbr hfac hTbr hs2
        grind
      · intro hyr
        rw [hyr] at hy2
        have hr2_lt : r ^ 2 < ((3 : F) / 10) ^ 2 := sq_lt_sq_of_pos hr_pos hr_hi
        clear h1 h2 hr_root hbr hfac hTbr hs2
        grind
    · -- Main region: y^2 < T < 4/9 -> 0 <= y < 2/3, where the quadratic bracket is strictly positive!
      have hy2_lt : y ^ 2 < T := by clear h1 h2 hr_root hbr hfac hTbr hs2; grind
      have hQ_pos := case3_Q_pos r T y hr_pos hr_lo hr_hi hT_lo hT_hi hy0 hy2_lt
      have hdiff_nn : (0 : F) ≤ (1 + y) * (1 - y) ^ 3 - 4 * (T - y ^ 2) ^ 2 := by
        rw [hfac]
        exact mul_nonneg_of_nonneg (sq_nonneg (y - r)) ((Std.LawfulOrderLT.lt_iff _ _).mp hQ_pos).1
      have hsq_le : (2 * (T - y ^ 2)) ^ 2 ≤ s ^ 2 := by
        rw [hs2]
        clear h1 h2 hr_root hbr hfac hTbr hs2 hQ_pos
        grind
      have hle_2 : 2 * (T - y ^ 2) ≤ s := le_of_sq_le_sq hs0 hsq_le
      refine ⟨by clear h1 h2 hr_root hbr hfac hTbr hs2 hQ_pos hdiff_nn hsq_le; grind, ?_⟩
      constructor
      · intro heq
        have hsq_eq : (1 + y) * (1 - y) ^ 3 - 4 * (T - y ^ 2) ^ 2 = 0 := by
          rw [← hs2]
          clear h1 h2 hr_root hbr hfac hTbr hs2 hQ_pos hdiff_nn hsq_le hle_2
          grind
        rw [hfac] at hsq_eq
        by_cases hyr : y = r
        · exact hyr
        · have hne : y - r ≠ 0 := by clear h1 h2 hr_root hbr hfac hTbr hs2 hQ_pos hdiff_nn hsq_le hle_2 hsq_eq; grind
          have hpos := mul_pos_of_pos (sq_pos_of_ne_zero hne) hQ_pos
          clear h1 h2 hr_root hbr hfac hTbr hs2 hQ_pos hdiff_nn hsq_le hle_2
          grind
      · intro hyr
        rw [hyr] at hs2 hy2_lt ⊢
        rw [h1] at hs2
        have h2T : (0 : F) ≤ 2 * (T - r ^ 2) := by
          clear h1 h2 hr_root hbr hfac hTbr hs2 hQ_pos hdiff_nn hsq_le hle_2; grind
        have hsq_eq : s ^ 2 = (2 * (T - r ^ 2)) ^ 2 := by
          rw [hs2]; clear h1 h2 hr_root hbr hfac hTbr hs2 hQ_pos hdiff_nn hsq_le hle_2; grind
        have hle1 : s ≤ 2 * (T - r ^ 2) := le_of_sq_le_sq h2T (by rw [hsq_eq]; exact Std.IsPreorder.le_refl _)
        have hle2 : 2 * (T - r ^ 2) ≤ s := le_of_sq_le_sq hs0 (by rw [hsq_eq]; exact Std.IsPreorder.le_refl _)
        have hs_eq : s = 2 * (T - r ^ 2) := Std.IsPartialOrder.le_antisymm _ _ hle1 hle2
        rw [hs_eq]
        clear h1 h2 hr_root hbr hfac hTbr hs2 hQ_pos hdiff_nn hsq_le hle_2 hsq_eq hle1 hle2 hs_eq
        grind
  exact ⟨hfac, hT_lo, hT_hi, hmin.1, hmin.2⟩

/-- Exact k = 7/6 Case 3 DPS-gap projector & entanglement theorem over ANY OrderedField F
    containing s > 0 with s^2 = 5793313:
    1. IsPPT (case3TypeIIRho a u v) and cLorentzQ = 0 (rank-4 Type II PPT projector)
    2. IsSeparable at exact contact t0 = s / 3697
    3. NOT IsSeparable at t = (1001/1000) * t0 (where a Sym^2(A) x B x C PPT extension exists!). -/
theorem case3_k76_entangled_at_1001 (s : F)
    (hs_pos : (0 : F) < s) (hs_sq : s ^ 2 = 5793313) :
    let a : F := 1105 / (2 * s)
    let u : F := 3024 / (2 * s)
    let v : F := 3024 / (2 * s)
    let t0 : F := s / 3697
    IsPPT (case3TypeIIRho a u v) ∧
    cLorentzQ (case3TypeIIRho a u v) = cZero ∧
    IsSeparable (case3TypeIINoisy t0 a u v) ∧
    ¬ IsSeparable (case3TypeIINoisy ((1001 : F) / 1000 * t0) a u v) := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hs_ne : s ≠ 0 := by grind
  let a : F := 1105 / (2 * s)
  let u : F := 3024 / (2 * s)
  let v : F := 3024 / (2 * s)
  let t0 : F := s / 3697
  have hnorm : 4 * a ^ 2 + u ^ 2 + v ^ 2 = 1 := by
    dsimp only [a, u, v]
    have h1 : 4 * (1105 / (2 * s)) ^ 2 + (3024 / (2 * s)) ^ 2 + (3024 / (2 * s)) ^ 2 =
        5793313 / s ^ 2 := by grind
    rw [h1, hs_sq]; grind
  have ha_nn : (0 : F) ≤ a := div_nonneg_of_nonneg (by grind) (by grind)
  have hu_nn : (0 : F) ≤ u := div_nonneg_of_nonneg (by grind) (by grind)
  have ht0_nn : (0 : F) ≤ t0 := div_nonneg_of_nonneg (by grind) (by grind)
  have h2t0a : 2 * t0 * a = (1105 : F) / 3697 := by dsimp only [t0, a]; grind
  have ht0uv : t0 * (fAbs u + fAbs v) = (3024 : F) / 3697 := by
    rw [fAbs_of_nonneg hu_nn]
    dsimp only [t0, u, v]; grind
  refine ⟨case3TypeIIRho_isPPT a u v hnorm, case3TypeIIRho_lorentzQ a u v hnorm, ?_, ?_⟩
  · -- Separable at t0 via case3_quartic_sufficiency with k = 7/6
    apply case3_quartic_sufficiency t0 a u v ((7 : F) / 6) ht0_nn ha_nn
    · rw [h2t0a]; grind
    · grind
    · rw [h2t0a]; grind
    · rw [ht0uv, h2t0a]; grind
  · -- Entangled at (1001/1000) * t0 via case3_quartic_necessity
    intro hsep
    have ht1_nn : (0 : F) ≤ (1001 : F) / 1000 * t0 :=
      mul_nonneg_of_nonneg (by grind) ht0_nn
    have h2t1a : 2 * ((1001 : F) / 1000 * t0) * a = (1001 : F) / 1000 * ((1105 : F) / 3697) := by
      have : 2 * ((1001 : F) / 1000 * t0) * a = (1001 : F) / 1000 * (2 * t0 * a) := by grind
      rw [this, h2t0a]
    have hq := case3_quartic_necessity ((1001 : F) / 1000 * t0) a u v ht1_nn ha_nn
      (by rw [h2t1a]; grind) hsep
    have ht1uv : ((1001 : F) / 1000 * t0) * (fAbs u + fAbs v) = (1001 : F) / 1000 * ((3024 : F) / 3697) := by
      have : ((1001 : F) / 1000 * t0) * (fAbs u + fAbs v) = (1001 : F) / 1000 * (t0 * (fAbs u + fAbs v)) := by grind
      rw [this, ht0uv]
    rw [ht1uv, h2t1a] at hq
    grind

/-- Pure-Rat corollary for k = 7/6 (ZERO square roots needed!):
    at contact y = 1105/3697, H = 3024/3697 the state is separable over Rat,
    and scaled by 1001/1000 it is strictly non-separable over Rat! -/
theorem case3_k76_rat_gap :
    IsSeparable (case3TypeIIRho ((1105 : Rat) / 7394) ((1512 : Rat) / 3697) ((1512 : Rat) / 3697)) ∧
    ¬ IsSeparable (case3TypeIINoisy ((1001 : Rat) / 1000)
        ((1105 : Rat) / 7394) ((1512 : Rat) / 3697) ((1512 : Rat) / 3697)) := by
  constructor
  · have h := case3_quartic_sufficiency (1 : Rat) ((1105 : Rat) / 7394) ((1512 : Rat) / 3697)
      ((1512 : Rat) / 3697) ((7 : Rat) / 6) (by grind) (by grind) (by grind) (by grind) (by grind)
      (by rw [fAbs_of_nonneg (by grind : (0 : Rat) ≤ 1512 / 3697)]; grind)
    simpa only [case3TypeIINoisy, of_one_mul] using h
  · intro hsep
    have hq := case3_quartic_necessity ((1001 : Rat) / 1000) ((1105 : Rat) / 7394)
      ((1512 : Rat) / 3697) ((1512 : Rat) / 3697) (by grind) (by grind) (by grind) hsep
    rw [fAbs_of_nonneg (by grind : (0 : Rat) ≤ 1512 / 3697)] at hq
    grind

/-! ### Section 5: Unequal-Spectrum Type II Algebraic Cores -/

/-- Helper: 4-vector triangle inequality in R^3 (squared, root-free):
    if |v_k|^2 <= q_k^2 and q_k >= 0 for k = 1..4, then |v1+v2+v3+v4|^2 <= (q1+q2+q3+q4)^2. -/
private theorem vec3_sum4_norm_sq_le
    (q1 q2 q3 q4 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 : F)
    (hq1 : (0 : F) ≤ q1) (hq2 : (0 : F) ≤ q2) (hq3 : (0 : F) ≤ q3) (hq4 : (0 : F) ≤ q4)
    (hv1 : x1 ^ 2 + y1 ^ 2 + z1 ^ 2 ≤ q1 ^ 2)
    (hv2 : x2 ^ 2 + y2 ^ 2 + z2 ^ 2 ≤ q2 ^ 2)
    (hv3 : x3 ^ 2 + y3 ^ 2 + z3 ^ 2 ≤ q3 ^ 2)
    (hv4 : x4 ^ 2 + y4 ^ 2 + z4 ^ 2 ≤ q4 ^ 2) :
    (x1 + x2 + x3 + x4) ^ 2 + (y1 + y2 + y3 + y4) ^ 2 + (z1 + z2 + z3 + z4) ^ 2 ≤
      (q1 + q2 + q3 + q4) ^ 2 := by
  have hdot : ∀ (qa qb xa ya za xb yb zb : F),
      (0 : F) ≤ qa → (0 : F) ≤ qb →
      xa ^ 2 + ya ^ 2 + za ^ 2 ≤ qa ^ 2 → xb ^ 2 + yb ^ 2 + zb ^ 2 ≤ qb ^ 2 →
      xa * xb + ya * yb + za * zb ≤ qa * qb := by
    intro qa qb xa ya za xb yb zb hqa hqb hva hvb
    apply le_of_sq_le_sq (mul_nonneg_of_nonneg hqa hqb)
    have hcs := cauchy_schwarz_3d xa ya za xb yb zb
    have ha_nn : (0 : F) ≤ xa ^ 2 + ya ^ 2 + za ^ 2 := by
      have := sq_nonneg xa; have := sq_nonneg ya; have := sq_nonneg za; grind
    have hb_nn : (0 : F) ≤ xb ^ 2 + yb ^ 2 + zb ^ 2 := by
      have := sq_nonneg xb; have := sq_nonneg yb; have := sq_nonneg zb; grind
    have hm := mul_le_mul_nonneg ha_nn hva hb_nn hvb
    grind
  have d12 := hdot q1 q2 x1 y1 z1 x2 y2 z2 hq1 hq2 hv1 hv2
  have d13 := hdot q1 q3 x1 y1 z1 x3 y3 z3 hq1 hq3 hv1 hv3
  have d14 := hdot q1 q4 x1 y1 z1 x4 y4 z4 hq1 hq4 hv1 hv4
  have d23 := hdot q2 q3 x2 y2 z2 x3 y3 z3 hq2 hq3 hv2 hv3
  have d24 := hdot q2 q4 x2 y2 z2 x4 y4 z4 hq2 hq4 hv2 hv4
  have d34 := hdot q3 q4 x3 y3 z3 x4 y4 z4 hq3 hq4 hv3 hv4
  grind

/-- Unequal-spectrum Type II one-site arbitrary Hermitian filter algebraic core:
    1. Conditional 4-sign averaging gives D_j^2 + |w|^2 - w_j^2 <= 1 for each axis j,
       summing to |D|^2 <= 3 - 2*m^2.
    2. Exact SOS and convexity polynomial identities:
       (1+z)*(2*(1-m*x) - (1+z)*(1-x^2)) = ((1+z)*x - m)^2
       (1+(h-1)*z)^2 - (1+2*z^2) = 2*(h-1)*z*(1-z)
    3. Witness lower bound: 0 <= (h-1)*(1-z)/2 <= 1 - D_norm + (h-1)*(1-m*x)/(1-x^2)! -/
theorem oneSiteFilter_bloch_bound
    (w1 w2 w3 D1 D2 D3 m z h x D_norm : F)
    (h1 : D1 ^ 2 + (w1 ^ 2 + w2 ^ 2 + w3 ^ 2) - w1 ^ 2 ≤ 1)
    (h2 : D2 ^ 2 + (w1 ^ 2 + w2 ^ 2 + w3 ^ 2) - w2 ^ 2 ≤ 1)
    (h3 : D3 ^ 2 + (w1 ^ 2 + w2 ^ 2 + w3 ^ 2) - w3 ^ 2 ≤ 1)
    (hm_sq : m ^ 2 = w1 ^ 2 + w2 ^ 2 + w3 ^ 2)
    (hz_nn : (0 : F) ≤ z) (hz_sq : z ^ 2 = 1 - m ^ 2)
    (hh_pos : (0 : F) < h) (hh_sq : h ^ 2 = 3)
    (hx0 : (0 : F) ≤ x) (hx1 : x < 1)
    (_hD_nn : (0 : F) ≤ D_norm) (hD_sq : D_norm ^ 2 ≤ D1 ^ 2 + D2 ^ 2 + D3 ^ 2) :
    D1 ^ 2 + D2 ^ 2 + D3 ^ 2 ≤ 3 - 2 * m ^ 2 ∧
    (1 + z) * (2 * (1 - m * x) - (1 + z) * (1 - x ^ 2)) = ((1 + z) * x - m) ^ 2 ∧
    (1 + (h - 1) * z) ^ 2 - (1 + 2 * z ^ 2) = 2 * (h - 1) * z * (1 - z) ∧
    (0 : F) ≤ (h - 1) * (1 - z) / 2 ∧
    (h - 1) * (1 - z) / 2 ≤ 1 - D_norm + (h - 1) * (1 - m * x) / (1 - x ^ 2) := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hDsum : D1 ^ 2 + D2 ^ 2 + D3 ^ 2 ≤ 3 - 2 * m ^ 2 := by grind
  have hid1 : (1 + z) * (2 * (1 - m * x) - (1 + z) * (1 - x ^ 2)) = ((1 + z) * x - m) ^ 2 := by
    have hmz : m ^ 2 = 1 - z ^ 2 := by grind
    grind
  have hid2 : (1 + (h - 1) * z) ^ 2 - (1 + 2 * z ^ 2) = 2 * (h - 1) * z * (1 - z) := by
    grind
  have hh_gt1 : (1 : F) < h := by
    by_cases hle : h ≤ 1
    · have hsq := sq_le_sq_of_nonneg (by grind : (0 : F) ≤ h) hle
      grind
    · grind
  have hz_le1 : z ≤ 1 := by
    apply le_of_sq_le_sq (by grind : (0 : F) ≤ 1)
    have hm2_nn : (0 : F) ≤ m ^ 2 := sq_nonneg m
    grind
  have hlb_nn : (0 : F) ≤ (h - 1) * (1 - z) / 2 :=
    div_nonneg_of_nonneg (mul_nonneg_of_nonneg (by grind) (by grind)) (by grind)
  -- Ratio lower bound: (1 + z)/2 <= (1 - m*x)/(1 - x^2)
  have h1pz_pos : (0 : F) < 1 + z := by grind
  have h1mx2_pos : (0 : F) < 1 - x ^ 2 := by
    have h1 : 1 - x ^ 2 = (1 - x) * (1 + x) := by grind
    rw [h1]; exact mul_pos_of_pos (by grind) (by grind)
  have hratio : (1 + z) / 2 ≤ (1 - m * x) / (1 - x ^ 2) := by
    have hsq_nn : (0 : F) ≤ ((1 + z) * x - m) ^ 2 := sq_nonneg _
    rw [← hid1] at hsq_nn
    have hbr_nn : (0 : F) ≤ 2 * (1 - m * x) - (1 + z) * (1 - x ^ 2) := by
      have hinv := inv_pos_of_pos h1pz_pos
      have hm := mul_nonneg_of_nonneg (by grind : (0 : F) ≤ (1 + z)⁻¹) hsq_nn
      have hne : 1 + z ≠ 0 := by grind
      have hc : (1 + z)⁻¹ * ((1 + z) * (2 * (1 - m * x) - (1 + z) * (1 - x ^ 2))) =
          2 * (1 - m * x) - (1 + z) * (1 - x ^ 2) := by grind
      rw [hc] at hm; exact hm
    have hden_pos : (0 : F) < 2 * (1 - x ^ 2) := mul_pos_of_pos (by grind) h1mx2_pos
    have hdiv := div_nonneg_of_nonneg hbr_nn hden_pos
    have hne : 1 - x ^ 2 ≠ 0 := by grind
    have hrew := div_sub_cancel_id (1 - m * x) (1 + z) (1 - x ^ 2) hne h01
    rw [hrew] at hdiv
    grind
  -- Convexity upper bound: D_norm <= 1 + (h - 1)*z
  have hD_le : D_norm ≤ 1 + (h - 1) * z := by
    have hrhs_nn : (0 : F) ≤ 1 + (h - 1) * z := by
      have := mul_nonneg_of_nonneg (by grind : (0 : F) ≤ h - 1) hz_nn; grind
    apply le_of_sq_le_sq hrhs_nn
    have hgap_nn : (0 : F) ≤ 2 * (h - 1) * z * (1 - z) :=
      mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (by grind : (0 : F) ≤ 2) (by grind)) hz_nn) (by grind)
    have h12z : 3 - 2 * m ^ 2 = 1 + 2 * z ^ 2 := by grind
    grind
  have hmul_r := mul_le_mul_of_nonneg_left hratio (by grind : (0 : F) ≤ h - 1)
  have hfinal : (h - 1) * (1 - z) / 2 ≤ 1 - D_norm + (h - 1) * (1 - m * x) / (1 - x ^ 2) := by
    grind
  exact ⟨hDsum, hid1, hid2, hlb_nn, hfinal⟩

/-- Derivation of D_j^2 + |w|^2 - w_j^2 <= 1 from 4 conditional Bloch triples. -/
theorem oneSiteFilter_conditional_axis_bound
    (q1 q2 q3 q4 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 : F)
    (hq1 : (0 : F) ≤ q1) (hq2 : (0 : F) ≤ q2) (hq3 : (0 : F) ≤ q3) (hq4 : (0 : F) ≤ q4)
    (hqsum : (q1 + q2 + q3 + q4) / 4 = 1)
    (hv1 : x1 ^ 2 + y1 ^ 2 + z1 ^ 2 ≤ q1 ^ 2)
    (hv2 : x2 ^ 2 + y2 ^ 2 + z2 ^ 2 ≤ q2 ^ 2)
    (hv3 : x3 ^ 2 + y3 ^ 2 + z3 ^ 2 ≤ q3 ^ 2)
    (hv4 : x4 ^ 2 + y4 ^ 2 + z4 ^ 2 ≤ q4 ^ 2) :
    let Dj := (x1 - x2 - x3 + x4) / 4
    let w2 := (y1 + y2 + y3 + y4) / 4
    let w3 := (z1 + z2 + z3 + z4) / 4
    Dj ^ 2 + w2 ^ 2 + w3 ^ 2 ≤ 1 := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hv2' : (-x2) ^ 2 + y2 ^ 2 + z2 ^ 2 ≤ q2 ^ 2 := by grind
  have hv3' : (-x3) ^ 2 + y3 ^ 2 + z3 ^ 2 ≤ q3 ^ 2 := by grind
  have hsum := vec3_sum4_norm_sq_le q1 q2 q3 q4 x1 y1 z1 (-x2) y2 z2 (-x3) y3 z3 x4 y4 z4
    hq1 hq2 hq3 hq4 hv1 hv2' hv3' hv4
  have hq4' : q1 + q2 + q3 + q4 = 4 := by grind
  rw [hq4'] at hsum
  have h16pos : (0 : F) < 16 := by grind
  have hm := mul_le_mul_of_nonneg_right hsum (by grind : (0 : F) ≤ (16 : F)⁻¹)
  grind

/-- Unequal-spectrum Type II common-axis boost capacity bounds:
    for positive local inverse-boost eigenvalues xA, xB, xC > 0, nonnegative b, beta,
    and parity-constant diagonal weights w_even, w_odd >= 0 with 4*w_even + 4*w_odd = 1:
    1. Z0 >= 1
    2. C_s * C_{-s} >= (b + beta)^2 for every parity product
    3. prod_{even} C_s >= (b + beta)^4 (and prod_{odd} C_s >= (b + beta)^4)! -/
theorem commonAxis_capacity_bounds (xA xB xC b beta wEven wOdd : F)
    (hxA : (0 : F) < xA) (hxB : (0 : F) < xB) (hxC : (0 : F) < xC)
    (hb : (0 : F) ≤ b) (hbeta : (0 : F) ≤ beta)
    (hwE : (0 : F) ≤ wEven) (hwO : (0 : F) ≤ wOdd) (hwSum : 4 * wEven + 4 * wOdd = 1) :
    let X_ppp := xA * xB * xC
    let X_pmm := xA / (xB * xC)
    let X_mpm := xB / (xA * xC)
    let X_mmp := xC / (xA * xB)
    let X_mmm := 1 / X_ppp
    let X_mpp := 1 / X_pmm
    let X_pmp := 1 / X_mpm
    let X_ppm := 1 / X_mmp
    let Z0 := wEven * (X_ppp + X_pmm + X_mpm + X_mmp) + wOdd * (X_mmm + X_mpp + X_pmp + X_ppm)
    let C : F → F := fun X => b + beta * X
    (1 : F) ≤ Z0 ∧
    (b + beta) ^ 2 ≤ C X_ppp * C X_mmm ∧
    (b + beta) ^ 2 ≤ C X_pmm * C X_mpp ∧
    (b + beta) ^ 2 ≤ C X_mpm * C X_pmp ∧
    (b + beta) ^ 2 ≤ C X_mmp * C X_ppm ∧
    (b + beta) ^ 4 ≤ C X_ppp * C X_pmm * C X_mpm * C X_mmp ∧
    (b + beta) ^ 4 ≤ C X_mmm * C X_mpp * C X_pmp * C X_ppm := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hxA_ne : xA ≠ 0 := by grind
  have hxB_ne : xB ≠ 0 := by grind
  have hxC_ne : xC ≠ 0 := by grind
  -- General helper for any X > 0: X + 1/X >= 2 and (b+beta)^2 <= C(X)*C(1/X)
  have hrecip_ge2 : ∀ X : F, (0 : F) < X → (2 : F) ≤ X + 1 / X := by
    intro X hX
    have hsq := sq_nonneg (X - 1)
    have hdiv := div_nonneg_of_nonneg hsq hX
    have hne : X ≠ 0 := by grind
    have hid : (X - 1) ^ 2 / X = X + 1 / X - 2 := by grind
    rw [hid] at hdiv; grind
  have hpair_C : ∀ X : F, (0 : F) < X → (b + beta) ^ 2 ≤ (b + beta * X) * (b + beta * (1 / X)) := by
    intro X hX
    have h2 := hrecip_ge2 X hX
    have hbb : (0 : F) ≤ b * beta := mul_nonneg_of_nonneg hb hbeta
    have hm := mul_nonneg_of_nonneg hbb (by grind : (0 : F) ≤ X + 1 / X - 2)
    have hid : (b + beta * X) * (b + beta * (1 / X)) - (b + beta) ^ 2 = b * beta * (X + 1 / X - 2) := by
      have hne : X ≠ 0 := by grind
      grind
    grind
  -- General helper for any 4 positive numbers with product 1: sum >= 4 and prod C >= (b+beta)^4
  have h4_sum_ge4 : ∀ p1 p2 p3 p4 : F,
      (0 : F) < p1 → (0 : F) < p2 → (0 : F) < p3 → (0 : F) < p4 →
      p1 * p2 * p3 * p4 = 1 → (4 : F) ≤ p1 + p2 + p3 + p4 := by
    intro p1 p2 p3 p4 hp1 hp2 hp3 hp4 hprod
    have ham := amgm4_fourth
      ((Std.LawfulOrderLT.lt_iff _ _).mp hp1).1
      ((Std.LawfulOrderLT.lt_iff _ _).mp hp2).1
      ((Std.LawfulOrderLT.lt_iff _ _).mp hp3).1
      ((Std.LawfulOrderLT.lt_iff _ _).mp hp4).1
    have h1 : 256 * p1 * p2 * p3 * p4 = 256 * (p1 * p2 * p3 * p4) := by grind
    rw [h1, hprod] at ham
    apply le_of_pow4_le_pow4 (by grind : (0 : F) ≤ p1 + p2 + p3 + p4)
    have : (4 : F) ^ 4 = 256 * 1 := by grind
    grind
  have h4_prod_C : ∀ p1 p2 p3 p4 : F,
      (0 : F) < p1 → (0 : F) < p2 → (0 : F) < p3 → (0 : F) < p4 →
      p1 * p2 * p3 * p4 = 1 →
      (b + beta) ^ 4 ≤ (b + beta * p1) * (b + beta * p2) * (b + beta * p3) * (b + beta * p4) := by
    intro p1 p2 p3 p4 hp1 hp2 hp3 hp4 hprod
    have hs1 : (4 : F) ≤ p1 + p2 + p3 + p4 := h4_sum_ge4 p1 p2 p3 p4 hp1 hp2 hp3 hp4 hprod
    have hpair1 : (2 : F) ≤ p1 * p2 + p3 * p4 := by
      have hp12 : (0 : F) < p1 * p2 := mul_pos_of_pos hp1 hp2
      have h := hrecip_ge2 (p1 * p2) hp12
      have hne : p1 * p2 ≠ 0 := by grind
      have heq : 1 / (p1 * p2) = p3 * p4 := by
        have : (p1 * p2) * (p3 * p4) = 1 := by grind
        grind
      rw [heq] at h; exact h
    have hpair2 : (2 : F) ≤ p1 * p3 + p2 * p4 := by
      have hp13 : (0 : F) < p1 * p3 := mul_pos_of_pos hp1 hp3
      have h := hrecip_ge2 (p1 * p3) hp13
      have hne : p1 * p3 ≠ 0 := by grind
      have heq : 1 / (p1 * p3) = p2 * p4 := by
        have : (p1 * p3) * (p2 * p4) = 1 := by grind
        grind
      rw [heq] at h; exact h
    have hpair3 : (2 : F) ≤ p1 * p4 + p2 * p3 := by
      have hp14 : (0 : F) < p1 * p4 := mul_pos_of_pos hp1 hp4
      have h := hrecip_ge2 (p1 * p4) hp14
      have hne : p1 * p4 ≠ 0 := by grind
      have heq : 1 / (p1 * p4) = p2 * p3 := by
        have : (p1 * p4) * (p2 * p3) = 1 := by grind
        grind
      rw [heq] at h; exact h
    have hs2 : (6 : F) ≤ p1 * p2 + p1 * p3 + p1 * p4 + p2 * p3 + p2 * p4 + p3 * p4 := by grind
    have hs3 : (4 : F) ≤ p1 * p2 * p3 + p1 * p2 * p4 + p1 * p3 * p4 + p2 * p3 * p4 := by
      apply h4_sum_ge4 (p1 * p2 * p3) (p1 * p2 * p4) (p1 * p3 * p4) (p2 * p3 * p4)
      · exact mul_pos_of_pos (mul_pos_of_pos hp1 hp2) hp3
      · exact mul_pos_of_pos (mul_pos_of_pos hp1 hp2) hp4
      · exact mul_pos_of_pos (mul_pos_of_pos hp1 hp3) hp4
      · exact mul_pos_of_pos (mul_pos_of_pos hp2 hp3) hp4
      · have : (p1 * p2 * p3) * (p1 * p2 * p4) * (p1 * p3 * p4) * (p2 * p3 * p4) =
            (p1 * p2 * p3 * p4) ^ 3 := by grind
        rw [this, hprod]; grind
    have hb2 : (0 : F) ≤ b ^ 2 := sq_nonneg b
    have hb3 : (0 : F) ≤ b ^ 3 := cube_nonneg_of_nonneg hb
    have hbe2 : (0 : F) ≤ beta ^ 2 := sq_nonneg beta
    have hbe3 : (0 : F) ≤ beta ^ 3 := cube_nonneg_of_nonneg hbeta
    have ht1 := mul_nonneg_of_nonneg (mul_nonneg_of_nonneg hb3 hbeta) (by grind : (0 : F) ≤ p1 + p2 + p3 + p4 - 4)
    have ht2 := mul_nonneg_of_nonneg (mul_nonneg_of_nonneg hb2 hbe2) (by grind : (0 : F) ≤ p1 * p2 + p1 * p3 + p1 * p4 + p2 * p3 + p2 * p4 + p3 * p4 - 6)
    have ht3 := mul_nonneg_of_nonneg (mul_nonneg_of_nonneg hb hbe3) (by grind : (0 : F) ≤ p1 * p2 * p3 + p1 * p2 * p4 + p1 * p3 * p4 + p2 * p3 * p4 - 4)
    have hid : (b + beta * p1) * (b + beta * p2) * (b + beta * p3) * (b + beta * p4) - (b + beta) ^ 4 =
        b ^ 3 * beta * (p1 + p2 + p3 + p4 - 4) +
        b ^ 2 * beta ^ 2 * (p1 * p2 + p1 * p3 + p1 * p4 + p2 * p3 + p2 * p4 + p3 * p4 - 6) +
        b * beta ^ 3 * (p1 * p2 * p3 + p1 * p2 * p4 + p1 * p3 * p4 + p2 * p3 * p4 - 4) +
        beta ^ 4 * (p1 * p2 * p3 * p4 - 1) := by grind
    rw [hprod] at hid
    grind
  let X_ppp := xA * xB * xC
  let X_pmm := xA / (xB * xC)
  let X_mpm := xB / (xA * xC)
  let X_mmp := xC / (xA * xB)
  have hX1 : (0 : F) < X_ppp := mul_pos_of_pos (mul_pos_of_pos hxA hxB) hxC
  have hX2 : (0 : F) < X_pmm := div_pos_of_pos hxA (mul_pos_of_pos hxB hxC)
  have hX3 : (0 : F) < X_mpm := div_pos_of_pos hxB (mul_pos_of_pos hxA hxC)
  have hX4 : (0 : F) < X_mmp := div_pos_of_pos hxC (mul_pos_of_pos hxA hxB)
  have hX1i : (0 : F) < 1 / X_ppp := div_pos_of_pos h01 hX1
  have hX2i : (0 : F) < 1 / X_pmm := div_pos_of_pos h01 hX2
  have hX3i : (0 : F) < 1 / X_mpm := div_pos_of_pos h01 hX3
  have hX4i : (0 : F) < 1 / X_mmp := div_pos_of_pos h01 hX4
  have hprodE : X_ppp * X_pmm * X_mpm * X_mmp = 1 := by dsimp only [X_ppp, X_pmm, X_mpm, X_mmp]; grind
  have hprodO : (1 / X_ppp) * (1 / X_pmm) * (1 / X_mpm) * (1 / X_mmp) = 1 := by
    have : (1 / X_ppp) * (1 / X_pmm) * (1 / X_mpm) * (1 / X_mmp) = 1 / (X_ppp * X_pmm * X_mpm * X_mmp) := by grind
    rw [this, hprodE]; grind
  have hsumE := h4_sum_ge4 X_ppp X_pmm X_mpm X_mmp hX1 hX2 hX3 hX4 hprodE
  have hsumO := h4_sum_ge4 (1 / X_ppp) (1 / X_pmm) (1 / X_mpm) (1 / X_mmp) hX1i hX2i hX3i hX4i hprodO
  have hZ0 : (1 : F) ≤ wEven * (X_ppp + X_pmm + X_mpm + X_mmp) +
      wOdd * (1 / X_ppp + 1 / X_pmm + 1 / X_mpm + 1 / X_mmp) := by
    have hmE := mul_le_mul_of_nonneg_left hsumE hwE
    have hmO := mul_le_mul_of_nonneg_left hsumO hwO
    grind
  exact ⟨hZ0, hpair_C X_ppp hX1, hpair_C X_pmm hX2, hpair_C X_mpm hX3, hpair_C X_mmp hX4,
         h4_prod_C X_ppp X_pmm X_mpm X_mmp hX1 hX2 hX3 hX4 hprodE,
         h4_prod_C (1 / X_ppp) (1 / X_pmm) (1 / X_mpm) (1 / X_mmp) hX1i hX2i hX3i hX4i hprodO⟩

end UnrestrictedProjectors

end Rank4PPT
