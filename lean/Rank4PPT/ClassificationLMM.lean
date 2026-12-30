/-
  ClassificationLMM.lean
  Pure Init-only formalization of the LMM rank-4 PPT projector classification bounds,
  using structural complex Kronecker-product and partial-transpose proofs for compact
  kernel terms.
-/

import Rank4PPT.Separability

namespace Rank4PPT

section ClassificationLMM

variable {F : Type u} [OrderedField F]

/-! ### 1. Real-Filter Reduction: 2x2 Determinant Identity -/

theorem real_part_det_identity (a d u v : F) (hdet : a * d - (u ^ 2 + v ^ 2) = 1) :
    let detRe := a * d - u ^ 2
    detRe = 1 + v ^ 2 ∧ (1 : F) ≤ detRe ∧ (detRe = 1 ↔ v = 0) := by
  intro detRe
  have hv2 := sq_nonneg v
  refine ⟨by grind, by grind, ?_⟩
  constructor
  · intro heq
    by_cases hne : v = 0
    · exact hne
    · have hpos := sq_pos_of_ne_zero hne
      grind
  · intro hv0; subst hv0; grind

theorem real_filter_det_product_gt_one (dA dB dC : F)
    (hA : (1 : F) ≤ dA) (hB : (1 : F) ≤ dB) (hC : (1 : F) ≤ dC)
    (hstrict : (1 : F) < dA ∨ (1 : F) < dB ∨ (1 : F) < dC) :
    (1 : F) < dA * dB * dC := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hApos : (0 : F) < dA := by grind
  have hBpos : (0 : F) < dB := by grind
  have hCpos : (0 : F) < dC := by grind
  have hAB_ge : (1 : F) ≤ dA * dB := by
    have := mul_le_mul_nonneg (by grind : (0 : F) ≤ 1) hA (by grind : (0 : F) ≤ 1) hB
    grind
  rcases hstrict with hAs | hBs | hCs
  · have hAB : (1 : F) < dA * dB := by
      have h1 : (1 : F) * dB < dA * dB := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hAs hBpos
      grind
    have hABC : (1 : F) * dC < (dA * dB) * dC := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hAB hCpos
    grind
  · have hAB : (1 : F) < dA * dB := by
      have h1 : dA * 1 < dA * dB := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hBs hApos
      grind
    have hABC : (1 : F) * dC < (dA * dB) * dC := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hAB hCpos
    grind
  · have hABpos : (0 : F) < dA * dB := mul_pos_of_pos hApos hBpos
    have hABC : (dA * dB) * 1 < (dA * dB) * dC := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hCs hABpos
    grind

/-! ### 2. Rank-2 Pair-Correlation Bound in the 6D Section -/

theorem rank2_det_bound (b d g1 g2 h1 h2 : F)
    (hr1 : b ^ 2 + g1 ^ 2 + g2 ^ 2 = 1) (hr2 : d ^ 2 + h1 ^ 2 + h2 ^ 2 = 1) :
    let Q := (b ^ 2 + d ^ 2) / 8
    (g1 * h2 - g2 * h1) ^ 2 ≤ (1 - b ^ 2) * (1 - d ^ 2) ∧
    (1 - b ^ 2) * (1 - d ^ 2) ≤ (1 - 4 * Q) ^ 2 ∧
    fAbs (g1 * h2 - g2 * h1) ≤ 1 - 4 * Q := by
  intro Q
  have hb1 : (g1 * h2 - g2 * h1) ^ 2 ≤ (1 - b ^ 2) * (1 - d ^ 2) := by
    have hcs := det_sq_le_norm_sq_prod g1 g2 h1 h2
    have hg : g1 ^ 2 + g2 ^ 2 = 1 - b ^ 2 := by grind
    have hh : h1 ^ 2 + h2 ^ 2 = 1 - d ^ 2 := by grind
    rw [hg, hh] at hcs
    exact hcs
  have hb2 : (1 - b ^ 2) * (1 - d ^ 2) ≤ (1 - 4 * Q) ^ 2 := by
    have hsq := sq_nonneg (b ^ 2 - d ^ 2)
    have hid : (1 - 4 * Q) ^ 2 - (1 - b ^ 2) * (1 - d ^ 2) = (b ^ 2 - d ^ 2) ^ 2 / 4 := by grind
    have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    have h4pos : (0 : F) < (4 : F) := by grind
    have hdiv := div_nonneg_of_nonneg hsq h4pos
    grind
  have h1m4Q_nn : (0 : F) ≤ 1 - 4 * Q := by
    have hg : (0 : F) ≤ g1 ^ 2 + g2 ^ 2 := by have := sq_nonneg g1; have := sq_nonneg g2; grind
    have hh : (0 : F) ≤ h1 ^ 2 + h2 ^ 2 := by have := sq_nonneg h1; have := sq_nonneg h2; grind
    have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    grind
  have hb3 : fAbs (g1 * h2 - g2 * h1) ≤ 1 - 4 * Q := by
    apply le_of_sq_le_sq h1m4Q_nn
    rw [fAbs_sq]
    grind
  exact ⟨hb1, hb2, hb3⟩

/-! ### 3. Rank <= 1 Pair-Correlation Case & Sharp Fixed-Q Cubic Bound -/

/-- Single-pair reduction lemma proved structurally via mMul8_kron3! -/
theorem mcbee_1pair_sq_identity (A v1 v2 w1 w2 : F) :
    let Fop := mAdd (mScale A pXXI)
                    (mAdd (kron3 pX pZ (pAxis v1 v2)) (kron3 pZ pX (pAxis w1 w2)))
    let matYYI := mNeg (kron3 piY piY pI)
    mMul8 Fop Fop =
      mAdd (mScale (A ^ 2 + v1 ^ 2 + v2 ^ 2 + w1 ^ 2 + w2 ^ 2) (mId 8))
           (mScale (2 * (v1 * w1 + v2 * w2)) matYYI) := by
  have hanti_pAxis : ∀ a1 a2 b1 b2 : F,
      mAdd (mMul2 (pAxis a1 a2) (pAxis b1 b2)) (mMul2 (pAxis b1 b2) (pAxis a1 a2)) =
        mScale (2 * (a1 * b1 + a2 * b2)) pI := by
    intro a1 a2 b1 b2; funext i j; revert i j
    refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (simp <;> grind)
  have hpAxis_sq : ∀ a1 a2 : F,
      mMul2 (pAxis a1 a2) (pAxis a1 a2) = mScale (a1 ^ 2 + a2 ^ 2) pI := by
    intro a1 a2; funext i j; revert i j
    refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (simp <;> grind)
  simp only [pXXI, mMul8_add_left, mMul8_add_right, mMul8_scale_left, mMul8_scale_right,
             mMul8_kron3, pX_sq, pZ_sq, pI_mul, mul_pI, pX_pZ, pZ_pX, hpAxis_sq,
             kron3_neg_left, kron3_neg_mid, kron3_id]
  have hYY : ∀ C : Mat 2 F, kron3 (mNeg (piY (F := F))) piY C = mNeg (kron3 piY piY C) := by
    intro C; exact kron3_neg_left piY piY C
  have hYY2 : ∀ C : Mat 2 F, kron3 (piY (F := F)) (mNeg piY) C = mNeg (kron3 piY piY C) := by
    intro C; exact kron3_neg_mid piY piY C
  have hscale3 : ∀ (c : F) (B : Mat 2 F), kron3 (pI (F := F)) pI (mScale c B) = mScale c (kron3 pI pI B) := by
    intro c B; funext i j; simp; grind
  have hk_add : ∀ (C1 C2 : Mat 2 F),
      mAdd (kron3 (piY (F := F)) piY C1) (kron3 piY piY C2) = kron3 piY piY (mAdd C1 C2) := by
    intro C1 C2; funext i j; simp; grind
  funext i j
  have hp := congrFun (congrFun (hanti_pAxis v1 v2 w1 w2) ⟨i.val % 4 % 2, by omega⟩) ⟨j.val % 4 % 2, by omega⟩
  have hid := congrFun (congrFun (kron3_id (F := F)) i) j
  simp only [mAdd, mScale, mNeg, kron3, kron12, kron2] at hp hid ⊢
  grind

theorem mcbee_product_invariant (az ax bz bx cz cx : F) :
    (ax * bx) * (az * cx) * (bz * cz) = (az * bx * cz) * (ax * bz * cx) := by
  grind

theorem mcbee_fixed_s_cubic_bound (A B C U V s t r : F)
    (hs : A ^ 2 + B ^ 2 + C ^ 2 = s) (huv : U ^ 2 + V ^ 2 = 1 - s)
    (ht : (0 : F) ≤ t) (hr_nn : (0 : F) ≤ r) (hr_sq : r ^ 2 = (s / 3) ^ 3) :
    t ^ 2 + 2 * fAbs (t ^ 2 * U * V - t ^ 3 * A * B * C) ≤
      (2 - s) * t ^ 2 + 2 * r * t ^ 3 := by
  have htri : fAbs (t ^ 2 * U * V - t ^ 3 * A * B * C) ≤
      fAbs (t ^ 2 * U * V) + fAbs (t ^ 3 * A * B * C) := fAbs_sub_le _ _
  have ht2_nn : (0 : F) ≤ t ^ 2 := sq_nonneg t
  have ht3_nn : (0 : F) ≤ t ^ 3 := by
    have : t ^ 3 = t ^ 2 * t := by grind
    rw [this]; exact mul_nonneg_of_nonneg ht2_nn ht
  have habs_uv : fAbs (t ^ 2 * U * V) = t ^ 2 * fAbs (U * V) := by
    have h1 : t ^ 2 * U * V = t ^ 2 * (U * V) := by grind
    rw [h1, fAbs_mul, fAbs_of_nonneg ht2_nn]
  have habs_abc : fAbs (t ^ 3 * A * B * C) = t ^ 3 * fAbs (A * B * C) := by
    have h1 : t ^ 3 * A * B * C = t ^ 3 * (A * B * C) := by grind
    rw [h1, fAbs_mul, fAbs_of_nonneg ht3_nn]
  have huv_bound : 2 * fAbs (U * V) ≤ 1 - s := by
    have h := two_mul_fAbs_le_add_sq U V
    grind
  have habc_sq : (fAbs (A * B * C)) ^ 2 ≤ r ^ 2 := by
    rw [fAbs_sq, hr_sq]
    have ham := amgm3_cube (sq_nonneg A) (sq_nonneg B) (sq_nonneg C)
    rw [hs] at ham
    have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    have h27pos : (0 : F) < (27 : F) := by grind
    have hinv := inv_pos_of_pos h27pos
    have hm := mul_le_mul_of_nonneg_right ham (by grind : (0 : F) ≤ (27 : F)⁻¹)
    have hne : (27 : F) ≠ 0 := by grind
    have hne3 : (3 : F) ≠ 0 := by grind
    grind
  have habc_bound : fAbs (A * B * C) ≤ r := le_of_sq_le_sq hr_nn habc_sq
  have hterm1 : 2 * (t ^ 2 * fAbs (U * V)) ≤ (1 - s) * t ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right huv_bound ht2_nn
    grind
  have hterm2 : 2 * (t ^ 3 * fAbs (A * B * C)) ≤ 2 * r * t ^ 3 := by
    have h2t3 : (0 : F) ≤ 2 * t ^ 3 := by
      have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
      grind
    have hm := mul_le_mul_of_nonneg_left habc_bound h2t3
    grind
  rw [habs_uv, habs_abc] at htri
  grind

theorem mcbee_strict_unattainability (A B C U V s t : F)
    (hs : A ^ 2 + B ^ 2 + C ^ 2 = s) (huv : U ^ 2 + V ^ 2 = 1 - s)
    (hs_pos : (0 : F) < s) (hs_le : s ≤ 1)
    (ht_pos : (0 : F) < t) (ht_sq : t ^ 2 = 1 / 2) :
    t ^ 2 + 2 * fAbs (t ^ 2 * U * V - t ^ 3 * A * B * C) < 1 := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have htri : fAbs (t ^ 2 * U * V - t ^ 3 * A * B * C) ≤
      fAbs (t ^ 2 * U * V) + fAbs (t ^ 3 * A * B * C) := fAbs_sub_le _ _
  have ht2_nn : (0 : F) ≤ t ^ 2 := sq_nonneg t
  have ht3_nn : (0 : F) ≤ t ^ 3 := by
    have : t ^ 3 = t ^ 2 * t := by grind
    rw [this]; exact mul_nonneg_of_nonneg ht2_nn (by grind)
  have habs_uv : fAbs (t ^ 2 * U * V) = t ^ 2 * fAbs (U * V) := by
    rw [show t ^ 2 * U * V = t ^ 2 * (U * V) by grind, fAbs_mul, fAbs_of_nonneg ht2_nn]
  have habs_abc : fAbs (t ^ 3 * A * B * C) = t ^ 3 * fAbs (A * B * C) := by
    rw [show t ^ 3 * A * B * C = t ^ 3 * (A * B * C) by grind, fAbs_mul, fAbs_of_nonneg ht3_nn]
  have huv_bound : 2 * fAbs (U * V) ≤ 1 - s := by
    have := two_mul_fAbs_le_add_sq U V; grind
  have hstrict_sq : (2 * t ^ 3 * fAbs (A * B * C)) ^ 2 < (s / 2) ^ 2 := by
    have ham := amgm3_cube (sq_nonneg A) (sq_nonneg B) (sq_nonneg C)
    rw [hs] at ham
    have ht6 : t ^ 6 = 1 / 8 := by
      have : t ^ 6 = (t ^ 2) ^ 3 := by grind
      rw [this, ht_sq]; grind
    have h4 : (2 * t ^ 3 * fAbs (A * B * C)) ^ 2 = (A ^ 2 * B ^ 2 * C ^ 2) / 2 := by
      have h1 : (2 * t ^ 3 * fAbs (A * B * C)) ^ 2 = 4 * t ^ 6 * (fAbs (A * B * C)) ^ 2 := by grind
      rw [h1, ht6, fAbs_sq]; grind
    have hs2_pos : (0 : F) < s ^ 2 := sq_pos_of_ne_zero (by grind)
    have hgap : (0 : F) < s ^ 2 * (27 - 2 * s) := mul_pos_of_pos hs2_pos (by grind)
    have h54 : (0 : F) < (54 : F) := by grind
    have h54ne : (54 : F) ≠ 0 := by grind
    have hdiff : (s / 2) ^ 2 - s ^ 3 / 54 = s ^ 2 * (27 - 2 * s) / 108 := by grind
    have h108pos : (0 : F) < (108 : F) := by grind
    have hdiff_pos : (0 : F) < (s / 2) ^ 2 - s ^ 3 / 54 := by
      rw [hdiff]; exact div_pos_of_pos hgap h108pos
    have h54_le : (A ^ 2 * B ^ 2 * C ^ 2) / 2 ≤ s ^ 3 / 54 := by
      have hinv := inv_pos_of_pos h54
      have hm := mul_le_mul_of_nonneg_right ham (by grind : (0 : F) ≤ (54 : F)⁻¹)
      grind
    rw [h4]; grind
  have hstrict : 2 * t ^ 3 * fAbs (A * B * C) < s / 2 :=
    lt_of_sq_lt_sq (by grind : (0 : F) ≤ s / 2) hstrict_sq
  rw [habs_uv, habs_abc] at htri
  have hterm1 : 2 * (t ^ 2 * fAbs (U * V)) ≤ (1 - s) / 2 := by
    rw [ht_sq]; grind
  have h2tri : 2 * fAbs (t ^ 2 * U * V - t ^ 3 * A * B * C) ≤
      2 * (t ^ 2 * fAbs (U * V)) + 2 * (t ^ 3 * fAbs (A * B * C)) := by
    have h := mul_le_mul_of_nonneg_left htri (by grind : (0 : F) ≤ (2 : F))
    grind
  rw [ht_sq]
  grind

theorem mcbee_cubic_tightness (a0 u0 s t : F)
    (ha0 : (0 : F) < a0)
    (hs : 3 * a0 ^ 2 = s) (huv : 2 * u0 ^ 2 = 1 - s) (ht : (0 : F) < t) :
    (0 : F) < s ∧
    t ^ 2 + 2 * fAbs (t ^ 2 * u0 * (-u0) - t ^ 3 * a0 * a0 * a0) =
      (2 - s) * t ^ 2 + 2 * a0 ^ 3 * t ^ 3 ∧
    (1 : F) < (2 - s) + 2 * a0 ^ 3 ∧
    ((2 - s) * t ^ 2 + 2 * a0 ^ 3 * t ^ 3 = 1 → (2 - s) * t ^ 2 < 1) := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hs_pos : (0 : F) < s := by
    have ha2 := sq_pos_of_ne_zero (by grind : a0 ≠ 0)
    grind
  have ht2_nn : (0 : F) ≤ t ^ 2 := sq_nonneg t
  have hu2_nn : (0 : F) ≤ u0 ^ 2 := sq_nonneg u0
  have ha3_pos : (0 : F) < a0 ^ 3 := by
    have : a0 ^ 3 = a0 ^ 2 * a0 := by grind
    rw [this]; exact mul_pos_of_pos (sq_pos_of_ne_zero (by grind)) ha0
  have ht3_pos : (0 : F) < t ^ 3 := by
    have : t ^ 3 = t ^ 2 * t := by grind
    rw [this]; exact mul_pos_of_pos (sq_pos_of_ne_zero (by grind)) ht
  have hpos_inner : (0 : F) < t ^ 2 * u0 ^ 2 + t ^ 3 * a0 ^ 3 := by
    have h1 := mul_nonneg_of_nonneg ht2_nn hu2_nn
    have h2 := mul_pos_of_pos ht3_pos ha3_pos
    grind
  have hneg : ¬ (0 : F) ≤ t ^ 2 * u0 * (-u0) - t ^ 3 * a0 * a0 * a0 := by
    have hid : t ^ 2 * u0 * (-u0) - t ^ 3 * a0 * a0 * a0 = -(t ^ 2 * u0 ^ 2 + t ^ 3 * a0 ^ 3) := by grind
    rw [hid]; grind
  have heq : t ^ 2 + 2 * fAbs (t ^ 2 * u0 * (-u0) - t ^ 3 * a0 * a0 * a0) =
      (2 - s) * t ^ 2 + 2 * a0 ^ 3 * t ^ 3 := by
    rw [fAbs_of_neg hneg]
    grind
  have hent : (1 : F) < (2 - s) + 2 * a0 ^ 3 := by grind
  have hdom : (2 - s) * t ^ 2 + 2 * a0 ^ 3 * t ^ 3 = 1 → (2 - s) * t ^ 2 < 1 := by
    intro hroot
    have h2a3t3 : (0 : F) < 2 * a0 ^ 3 * t ^ 3 := by
      have hp := mul_pos_of_pos ha3_pos ht3_pos
      grind
    grind
  exact ⟨hs_pos, heq, hent, hdom⟩

/-! ### 4. Type II Bell-Quadrilateral Identity & Three-Axis Octahedron Theorem -/

theorem bell_quadrilateral_orthogonality
    (x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 : F)
    (hn1 : x1 ^ 2 + y1 ^ 2 + z1 ^ 2 = 1)
    (hn2 : x2 ^ 2 + y2 ^ 2 + z2 ^ 2 = 1)
    (hn3 : x3 ^ 2 + y3 ^ 2 + z3 ^ 2 = 1)
    (hn4 : x4 ^ 2 + y4 ^ 2 + z4 ^ 2 = 1)
    (hsx : x1 + x2 + x3 + x4 = 0)
    (hsy : y1 + y2 + y3 + y4 = 0)
    (hsz : z1 + z2 + z3 + z4 = 0) :
    ((x1 + x2) * (x1 + x3) + (y1 + y2) * (y1 + y3) + (z1 + z2) * (z1 + z3) = 0) ∧
    ((x1 + x2) * (x1 + x4) + (y1 + y2) * (y1 + y4) + (z1 + z2) * (z1 + z4) = 0) ∧
    ((x1 + x3) * (x1 + x4) + (y1 + y3) * (y1 + y4) + (z1 + z3) * (z1 + z4) = 0) ∧
    (((x1 + x2) / 2) ^ 2 + ((y1 + y2) / 2) ^ 2 + ((z1 + z2) / 2) ^ 2 +
     ((x1 + x3) / 2) ^ 2 + ((y1 + y3) / 2) ^ 2 + ((z1 + z3) / 2) ^ 2 +
     ((x1 + x4) / 2) ^ 2 + ((y1 + y4) / 2) ^ 2 + ((z1 + z4) / 2) ^ 2 = 1) := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have h2ne : (2 : F) ≠ 0 := by grind
  have hd14 : x1 * x4 + y1 * y4 + z1 * z4 = x2 * x3 + y2 * y3 + z2 * z3 := by
    have hsq : (x1 + x4) ^ 2 + (y1 + y4) ^ 2 + (z1 + z4) ^ 2 =
               (x2 + x3) ^ 2 + (y2 + y3) ^ 2 + (z2 + z3) ^ 2 := by grind
    grind
  have hd13 : x1 * x3 + y1 * y3 + z1 * z3 = x2 * x4 + y2 * y4 + z2 * z4 := by
    have hsq : (x1 + x3) ^ 2 + (y1 + y3) ^ 2 + (z1 + z3) ^ 2 =
               (x2 + x4) ^ 2 + (y2 + y4) ^ 2 + (z2 + z4) ^ 2 := by grind
    grind
  have hd12 : x1 * x2 + y1 * y2 + z1 * z2 = x3 * x4 + y3 * y4 + z3 * z4 := by
    have hsq : (x1 + x2) ^ 2 + (y1 + y2) ^ 2 + (z1 + z2) ^ 2 =
               (x3 + x4) ^ 2 + (y3 + y4) ^ 2 + (z3 + z4) ^ 2 := by grind
    grind
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- Three-axis octahedron state rho(c1, c2, c3) = (I_8 + c1 XXX + c2 YYY + c3 ZZZ) / 8. -/
@[simp] def octahedronRho (c1 c2 c3 : F) : CMat 8 F :=
  cmScale8 ((1 : F) / 8)
    (cmAdd8 cmId8 (cmAdd8 (cmScale8 c1 cXXX) (cmAdd8 (cmScale8 c2 cYYY) (cmScale8 c3 cZZZ))))

/-- Three-axis octahedron witness W(s1, s2, s3) = I_8 - (s1 XXX + s2 YYY + s3 ZZZ). -/
@[simp] def octahedronWitness (s1 s2 s3 : F) : CMat 8 F :=
  cmSub8 cmId8 (cmAdd8 (cmScale8 s1 cXXX) (cmAdd8 (cmScale8 s2 cYYY) (cmScale8 s3 cZZZ)))

/-! ### Structural complex Pauli algebra for compact Type II proofs -/

private theorem cmTr2_cpI : cmTr2 (cpI (F := F)) = cOfReal 2 := by simp; grind
private theorem cmTr2_cpX : cmTr2 (cpX (F := F)) = cZero := by simp
private theorem cmTr2_cpY : cmTr2 (cpY (F := F)) = cZero := by simp
private theorem cmTr2_cpZ : cmTr2 (cpZ (F := F)) = cZero := by simp

private theorem cmMul2_cpI (A : CMat 2 F) : cmMul2 cpI A = A := by
  funext i j; revert i; refine fin2_all ?_ ?_ <;> simp
private theorem cmMul2_A_cpI (A : CMat 2 F) : cmMul2 A cpI = A := by
  funext i j; revert j; refine fin2_all ?_ ?_ <;> simp
private theorem cmMul2_cpX_sq : cmMul2 (cpX (F := F)) cpX = cpI := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
private theorem cmMul2_cpY_sq : cmMul2 (cpY (F := F)) cpY = cpI := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
private theorem cmMul2_cpZ_sq : cmMul2 (cpZ (F := F)) cpZ = cpI := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp

private theorem cmMul2_cpX_cpY : cmMul2 (cpX (F := F)) cpY = fun i j => cMul cI (cpZ i j) := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
private theorem cmMul2_cpY_cpX : cmMul2 (cpY (F := F)) cpX = fun i j => cNeg (cMul cI (cpZ i j)) := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
private theorem cmMul2_cpY_cpZ : cmMul2 (cpY (F := F)) cpZ = fun i j => cMul cI (cpX i j) := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
private theorem cmMul2_cpZ_cpY : cmMul2 (cpZ (F := F)) cpY = fun i j => cNeg (cMul cI (cpX i j)) := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
private theorem cmMul2_cpZ_cpX : cmMul2 (cpZ (F := F)) cpX = fun i j => cMul cI (cpY i j) := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
private theorem cmMul2_cpX_cpZ : cmMul2 (cpX (F := F)) cpZ = fun i j => cNeg (cMul cI (cpY i j)) := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp

private theorem cXXX_sq : cmMul8 (cXXX (F := F)) cXXX = cmId8 := by
  rw [cXXX, cmMul8_cKron3, cmMul2_cpX_sq, cmId8_eq_cKron3]
private theorem cYYY_sq : cmMul8 (cYYY (F := F)) cYYY = cmId8 := by
  rw [cYYY, cmMul8_cKron3, cmMul2_cpY_sq, cmId8_eq_cKron3]
private theorem cZZZ_sq : cmMul8 (cZZZ (F := F)) cZZZ = cmId8 := by
  rw [cZZZ, cmMul8_cKron3, cmMul2_cpZ_sq, cmId8_eq_cKron3]

omit [OrderedField F] in
private theorem cpx_ext {a b : Complex F} (hr : a.re = b.re) (hi : a.im = b.im) : a = b := by
  cases a; cases b; cases hr; cases hi; rfl

private theorem cXXX_cYYY_anti : cmAdd8 (cmMul8 (cXXX (F := F)) cYYY) (cmMul8 cYYY cXXX) = fun _ _ => cZero := by
  rw [cXXX, cYYY, cmMul8_cKron3, cmMul8_cKron3, cmMul2_cpX_cpY, cmMul2_cpY_cpX]
  funext i j; apply cpx_ext <;> (simp <;> grind)
private theorem cYYY_cZZZ_anti : cmAdd8 (cmMul8 (cYYY (F := F)) cZZZ) (cmMul8 cZZZ cYYY) = fun _ _ => cZero := by
  rw [cYYY, cZZZ, cmMul8_cKron3, cmMul8_cKron3, cmMul2_cpY_cpZ, cmMul2_cpZ_cpY]
  funext i j; apply cpx_ext <;> (simp <;> grind)
private theorem cZZZ_cXXX_anti : cmAdd8 (cmMul8 (cZZZ (F := F)) cXXX) (cmMul8 cXXX cZZZ) = fun _ _ => cZero := by
  rw [cZZZ, cXXX, cmMul8_cKron3, cmMul8_cKron3, cmMul2_cpZ_cpX, cmMul2_cpX_cpZ]
  funext i j; apply cpx_ext <;> (simp <;> grind)

theorem octahedronRho_trace (c1 c2 c3 : F) :
    cmTr8 (octahedronRho c1 c2 c3) = cOne := by
  simp only [octahedronRho, cmId8_eq_cKron3, cXXX, cYYY, cZZZ,
             cmTr8_scale, cmTr8_add, cmTr8_cKron3,
             cmTr2_cpI, cmTr2_cpX, cmTr2_cpY, cmTr2_cpZ]
  simp only [cOfReal, cZero, cOne, cMul, cAdd, cScale]
  congr 1 <;> grind

theorem octahedronRho_hermitian (c1 c2 c3 : F) :
    cmDagger8 (octahedronRho c1 c2 c3) = octahedronRho c1 c2 c3 := by
  have hd_kron : ∀ (A B C : CMat 2 F),
      cmDagger8 (cKron3 A B C) = cKron3 (cmDagger2 A) (cmDagger2 B) (cmDagger2 C) := by
    intro A B C; funext i j; apply cpx_ext <;> (simp <;> grind)
  have hdI : cmDagger2 (cpI (F := F)) = cpI := by
    funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
  have hdX : cmDagger2 (cpX (F := F)) = cpX := by
    funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
  have hdY : cmDagger2 (cpY (F := F)) = cpY := by
    funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
  have hdZ : cmDagger2 (cpZ (F := F)) = cpZ := by
    funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
  have hd_add : ∀ A B : CMat 8 F, cmDagger8 (cmAdd8 A B) = cmAdd8 (cmDagger8 A) (cmDagger8 B) := by
    intro A B; funext i j; simp; grind
  have hd_scale : ∀ (r : F) (A : CMat 8 F), cmDagger8 (cmScale8 r A) = cmScale8 r (cmDagger8 A) := by
    intro r A; funext i j; simp; grind
  simp only [octahedronRho, cmId8_eq_cKron3, cXXX, cYYY, cZZZ,
             hd_scale, hd_add, hd_kron, hdI, hdX, hdY, hdZ]

/-- Exact Lorentz invariant of the three-axis state (structural via cSpinBilin_cKron3!). -/
theorem octahedronRho_lorentzQ (c1 c2 c3 : F) :
    cLorentzQ (octahedronRho c1 c2 c3) = cOfReal ((1 - c1 ^ 2 - c2 ^ 2 - c3 ^ 2) / 8) := by
  rw [cLorentzQ_eq_neg_cSpinBilin]
  simp only [octahedronRho, cmId8_eq_cKron3, cXXX, cYYY, cZZZ,
             cSpinBilin_scale_left, cSpinBilin_scale_right,
             cSpinBilin_add_left, cSpinBilin_add_right, cSpinBilin_cKron3,
             cSpin2_II, cSpin2_XX, cSpin2_YY, cSpin2_ZZ,
             cSpin2_IX, cSpin2_IY, cSpin2_IZ, cSpin2_XI, cSpin2_XY, cSpin2_XZ,
             cSpin2_YI, cSpin2_YX, cSpin2_YZ, cSpin2_ZI, cSpin2_ZX, cSpin2_ZY]
  simp only [cOfReal, cZero, cNeg, cAdd, cMul, cScale, Complex.mk.injEq]
  constructor <;> grind

/-- Partial transpose across mask m preserves XXX and ZZZ and multiplies YYY by eSign m in {-1, +1}
    (structural proof via cmPtMask_cKron3 -- ZERO 512-entry blowup!). -/
theorem octahedronRho_ptMask (m : Fin 8) (c1 c2 c3 : F) :
    cmPtMask m (octahedronRho c1 c2 c3) = octahedronRho c1 (eSign m * c2) c3 := by
  have hY : cmPtMask m (cYYY (F := F)) = cmScale8 (eSign m) cYYY := by
    rw [cYYY, cmPtMask_cKron3, cmTrans2_cpY]
    revert m
    refine fin8_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (funext i j; apply cpx_ext <;> (simp [eSign, cKron3, cKron2, cmScale8] <;> grind))
  have hI : cmPtMask m (cmId8 (F := F)) = cmId8 := by
    rw [cmId8_eq_cKron3, cmPtMask_cKron3, cmTrans2_cpI]; simp
  have hX : cmPtMask m (cXXX (F := F)) = cXXX := by
    rw [cXXX, cmPtMask_cKron3, cmTrans2_cpX]; simp
  have hZ : cmPtMask m (cZZZ (F := F)) = cZZZ := by
    rw [cZZZ, cmPtMask_cKron3, cmTrans2_cpZ]; simp
  simp only [octahedronRho, cmPtMask_scale, cmPtMask_add, hI, hX, hY, hZ]
  funext i j; simp only [cmScale8, cmAdd8, cScale, cAdd, Complex.mk.injEq]; constructor <;> grind

/-- On c1^2 + c2^2 + c3^2 = 1, octahedronRho is a normalized rank-4 projector (4 * rho^2 = rho),
    proved structurally via cXXX^2 = cYYY^2 = cZZZ^2 = I and pairwise anticommutation! -/
theorem octahedronRho_projector (c1 c2 c3 : F)
    (hnorm : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 1) :
    cmScale8 4 (cmMul8 (octahedronRho c1 c2 c3) (octahedronRho c1 c2 c3)) = octahedronRho c1 c2 c3 := by
  have hidL : ∀ A : CMat 8 F, cmMul8 cmId8 A = A := by
    intro A; funext i j; revert i; refine fin8_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
  have hidR : ∀ A : CMat 8 F, cmMul8 A cmId8 = A := by
    intro A; funext i j; revert j; refine fin8_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
  have eXY : ∀ i j, cAdd (cmMul8 (cXXX (F := F)) cYYY i j) (cmMul8 cYYY cXXX i j) = cZero :=
    fun i j => congrFun (congrFun cXXX_cYYY_anti i) j
  have eYZ : ∀ i j, cAdd (cmMul8 (cYYY (F := F)) cZZZ i j) (cmMul8 cZZZ cYYY i j) = cZero :=
    fun i j => congrFun (congrFun cYYY_cZZZ_anti i) j
  have eZX : ∀ i j, cAdd (cmMul8 (cZZZ (F := F)) cXXX i j) (cmMul8 cXXX cZZZ i j) = cZero :=
    fun i j => congrFun (congrFun cZZZ_cXXX_anti i) j
  simp only [octahedronRho, cmMul8_scale_left, cmMul8_scale_right,
             cmMul8_add_left, cmMul8_add_right, hidL, hidR,
             cXXX_sq, cYYY_sq, cZZZ_sq]
  funext i j
  have hxy := eXY i j; have hyz := eYZ i j; have hzx := eZX i j
  simp only [cAdd, cZero, Complex.mk.injEq] at hxy hyz hzx
  simp only [cmScale8, cmAdd8, cScale, cAdd, Complex.mk.injEq]
  constructor <;> grind

/-- On c1^2 + c2^2 + c3^2 = 1, octahedronRho and ALL 8 of its partial transposes
    satisfy 4 * M^2 = M (PPT across all 8 masks!). -/
theorem octahedronRho_all_pt_projector (m : Fin 8) (c1 c2 c3 : F)
    (hnorm : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 1) :
    let M := cmPtMask m (octahedronRho c1 c2 c3)
    cmScale8 4 (cmMul8 M M) = M := by
  dsimp only
  rw [octahedronRho_ptMask]
  have he : (eSign (F := F) m) ^ 2 = 1 := by
    revert m
    refine fin8_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp <;> grind)
  exact octahedronRho_projector c1 (eSign m * c2) c3 (by
    have : (eSign m * c2) ^ 2 = (eSign m) ^ 2 * c2 ^ 2 := by grind
    rw [this, he]; grind)

/-- On c1^2 + c2^2 + c3^2 = 1, octahedronRho is PPT across all single-qubit cuts. -/
theorem octahedronRho_isPPT (c1 c2 c3 : F)
    (hnorm : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 1) :
    IsPPT (octahedronRho c1 c2 c3) :=
  isPPT_of_hermitian_all_pt_projector _
    (octahedronRho_hermitian c1 c2 c3)
    (fun m => octahedronRho_all_pt_projector m c1 c2 c3 hnorm)

/-- Every three-axis octahedron state is locally maximally mixed (IsLMM). -/
theorem octahedronRho_isLMM (c1 c2 c3 : F) :
    IsLMM (octahedronRho c1 c2 c3) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [octahedronRho, cmId8_eq_cKron3, cXXX, cYYY, cZZZ,
               trBC_scale, trBC_add, trBC_cKron3,
               cmTr2_cpI_pub, cmTr2_cpX_pub, cmTr2_cpY_pub, cmTr2_cpZ_pub]
    funext i j; revert i j
    refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (apply cpx_ext_eq <;> (simp <;> grind))
  · simp only [octahedronRho, cmId8_eq_cKron3, cXXX, cYYY, cZZZ,
               trAC_scale, trAC_add, trAC_cKron3,
               cmTr2_cpI_pub, cmTr2_cpX_pub, cmTr2_cpY_pub, cmTr2_cpZ_pub]
    funext i j; revert i j
    refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (apply cpx_ext_eq <;> (simp <;> grind))
  · simp only [octahedronRho, cmId8_eq_cKron3, cXXX, cYYY, cZZZ,
               trAB_scale, trAB_add, trAB_cKron3,
               cmTr2_cpI_pub, cmTr2_cpX_pub, cmTr2_cpY_pub, cmTr2_cpZ_pub]
    funext i j; revert i j
    refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (apply cpx_ext_eq <;> (simp <;> grind))

theorem octahedron_product_bound (a1 a2 a3 b1 b2 b3 c1 c2 c3 s1 s2 s3 : F)
    (ha : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 ≤ 1)
    (hb : b1 ^ 2 + b2 ^ 2 + b3 ^ 2 ≤ 1)
    (hc : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 ≤ 1)
    (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) (hs3 : s3 ^ 2 = 1) :
    fAbs (s1 * a1 * b1 * c1 + s2 * a2 * b2 * c2 + s3 * a3 * b3 * c3) ≤ 1 := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hc1_le : fAbs c1 ≤ 1 := le_of_sq_le_sq (by grind) (by rw [fAbs_sq]; have := sq_nonneg c2; have := sq_nonneg c3; grind)
  have hc2_le : fAbs c2 ≤ 1 := le_of_sq_le_sq (by grind) (by rw [fAbs_sq]; have := sq_nonneg c1; have := sq_nonneg c3; grind)
  have hc3_le : fAbs c3 ≤ 1 := le_of_sq_le_sq (by grind) (by rw [fAbs_sq]; have := sq_nonneg c1; have := sq_nonneg c2; grind)
  have hs1_abs : fAbs s1 = 1 := by
    have h1 : fAbs s1 ≤ 1 := le_of_sq_le_sq (by grind : (0 : F) ≤ 1) (by rw [fAbs_sq, hs1]; grind)
    have h2 : (1 : F) ≤ fAbs s1 := le_of_sq_le_sq (fAbs_nonneg s1) (by rw [fAbs_sq, hs1]; grind)
    exact Std.IsPartialOrder.le_antisymm _ _ h1 h2
  have hs2_abs : fAbs s2 = 1 := by
    have h1 : fAbs s2 ≤ 1 := le_of_sq_le_sq (by grind : (0 : F) ≤ 1) (by rw [fAbs_sq, hs2]; grind)
    have h2 : (1 : F) ≤ fAbs s2 := le_of_sq_le_sq (fAbs_nonneg s2) (by rw [fAbs_sq, hs2]; grind)
    exact Std.IsPartialOrder.le_antisymm _ _ h1 h2
  have hs3_abs : fAbs s3 = 1 := by
    have h1 : fAbs s3 ≤ 1 := le_of_sq_le_sq (by grind : (0 : F) ≤ 1) (by rw [fAbs_sq, hs3]; grind)
    have h2 : (1 : F) ≤ fAbs s3 := le_of_sq_le_sq (fAbs_nonneg s3) (by rw [fAbs_sq, hs3]; grind)
    exact Std.IsPartialOrder.le_antisymm _ _ h1 h2
  have ht12 := fAbs_add_le (s1 * a1 * b1 * c1 + s2 * a2 * b2 * c2) (s3 * a3 * b3 * c3)
  have ht1 := fAbs_add_le (s1 * a1 * b1 * c1) (s2 * a2 * b2 * c2)
  have hm1 : fAbs (s1 * a1 * b1 * c1) ≤ fAbs (a1 * b1) := by
    have heq : s1 * a1 * b1 * c1 = s1 * ((a1 * b1) * c1) := by grind
    rw [heq, fAbs_mul, hs1_abs, fAbs_mul]
    have := mul_le_mul_of_nonneg_left hc1_le (fAbs_nonneg (a1 * b1))
    grind
  have hm2 : fAbs (s2 * a2 * b2 * c2) ≤ fAbs (a2 * b2) := by
    have heq : s2 * a2 * b2 * c2 = s2 * ((a2 * b2) * c2) := by grind
    rw [heq, fAbs_mul, hs2_abs, fAbs_mul]
    have := mul_le_mul_of_nonneg_left hc2_le (fAbs_nonneg (a2 * b2))
    grind
  have hm3 : fAbs (s3 * a3 * b3 * c3) ≤ fAbs (a3 * b3) := by
    have heq : s3 * a3 * b3 * c3 = s3 * ((a3 * b3) * c3) := by grind
    rw [heq, fAbs_mul, hs3_abs, fAbs_mul]
    have := mul_le_mul_of_nonneg_left hc3_le (fAbs_nonneg (a3 * b3))
    grind
  have ham1 := two_mul_fAbs_le_add_sq a1 b1
  have ham2 := two_mul_fAbs_le_add_sq a2 b2
  have ham3 := two_mul_fAbs_le_add_sq a3 b3
  grind

private theorem cmTr2_cpI_cBloch (z x y : F) :
    cmTr2 (cmMul2 (cpI (F := F)) (cBloch2 z x y)) = cOfReal 2 := by simp; grind
private theorem cmTr2_cpX_cBloch (z x y : F) :
    cmTr2 (cmMul2 (cpX (F := F)) (cBloch2 z x y)) = cOfReal (2 * x) := by simp; grind
private theorem cmTr2_cpY_cBloch (z x y : F) :
    cmTr2 (cmMul2 (cpY (F := F)) (cBloch2 z x y)) = cOfReal (2 * y) := by simp; grind
private theorem cmTr2_cpZ_cBloch (z x y : F) :
    cmTr2 (cmMul2 (cpZ (F := F)) (cBloch2 z x y)) = cOfReal (2 * z) := by simp; grind

/-- Octahedron dual witness nonnegativity on ALL complex 3-qubit product states
    and exact evaluation on rho_t (structural via cmMul8_cKron3 & cmTr8_cKron3!). -/
theorem octahedron_witness_necessity (s1 s2 s3 c1 c2 c3 t az ax ay bz bx by_ cz cx cy : F)
    (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) (hs3 : s3 ^ 2 = 1)
    (ha : az ^ 2 + ax ^ 2 + ay ^ 2 ≤ 1)
    (hb : bz ^ 2 + bx ^ 2 + by_ ^ 2 ≤ 1)
    (hc : cz ^ 2 + cx ^ 2 + cy ^ 2 ≤ 1) :
    let W := octahedronWitness s1 s2 s3
    let prod := prodRhoComplex az ax ay bz bx by_ cz cx cy
    (0 : F) ≤ (cmTr8 (cmMul8 W prod)).re ∧
    (cmTr8 (cmMul8 W prod)).im = 0 ∧
    cmTr8 (cmMul8 W (octahedronRho (t * c1) (t * c2) (t * c3))) =
      cOfReal (1 - t * (s1 * c1 + s2 * c2 + s3 * c3)) := by
  have hprod_eval : cmTr8 (cmMul8 (octahedronWitness s1 s2 s3)
      (prodRhoComplex az ax ay bz bx by_ cz cx cy)) =
      cOfReal (1 - (s1 * ax * bx * cx + s2 * ay * by_ * cy + s3 * az * bz * cz)) := by
    simp only [octahedronWitness, prodRhoComplex, cmId8_eq_cKron3, cXXX, cYYY, cZZZ,
               cmMul8_scale_right, cmMul8_sub_left, cmMul8_add_left, cmMul8_scale_left,
               cmMul8_cKron3, cmTr8_scale, cmTr8_sub, cmTr8_add, cmTr8_cKron3,
               cmTr2_cpI_cBloch, cmTr2_cpX_cBloch, cmTr2_cpY_cBloch, cmTr2_cpZ_cBloch]
    simp only [cOfReal, cMul, cAdd, cSub, cScale, Complex.mk.injEq]
    constructor <;> grind
  have hrho_eval : cmTr8 (cmMul8 (octahedronWitness s1 s2 s3)
      (octahedronRho (t * c1) (t * c2) (t * c3))) =
      cOfReal (1 - t * (s1 * c1 + s2 * c2 + s3 * c3)) := by
    have htr_XY : cmTr8 (cmMul8 (cXXX (F := F)) cYYY) = cZero := by
      rw [cXXX, cYYY, cmMul8_cKron3, cmMul2_cpX_cpY, cmTr8_cKron3]; simp
    have htr_YX : cmTr8 (cmMul8 (cYYY (F := F)) cXXX) = cZero := by
      rw [cYYY, cXXX, cmMul8_cKron3, cmMul2_cpY_cpX, cmTr8_cKron3]; simp
    have htr_YZ : cmTr8 (cmMul8 (cYYY (F := F)) cZZZ) = cZero := by
      rw [cYYY, cZZZ, cmMul8_cKron3, cmMul2_cpY_cpZ, cmTr8_cKron3]; simp
    have htr_ZY : cmTr8 (cmMul8 (cZZZ (F := F)) cYYY) = cZero := by
      rw [cZZZ, cYYY, cmMul8_cKron3, cmMul2_cpZ_cpY, cmTr8_cKron3]; simp
    have htr_ZX : cmTr8 (cmMul8 (cZZZ (F := F)) cXXX) = cZero := by
      rw [cZZZ, cXXX, cmMul8_cKron3, cmMul2_cpZ_cpX, cmTr8_cKron3]; simp
    have htr_XZ : cmTr8 (cmMul8 (cXXX (F := F)) cZZZ) = cZero := by
      rw [cXXX, cZZZ, cmMul8_cKron3, cmMul2_cpX_cpZ, cmTr8_cKron3]; simp
    have hidL : ∀ A : CMat 8 F, cmMul8 cmId8 A = A := by
      intro A; funext i j; revert i; refine fin8_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
    have hidR : ∀ A : CMat 8 F, cmMul8 A cmId8 = A := by
      intro A; funext i j; revert j; refine fin8_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
    have htrI : cmTr8 (cmId8 (F := F)) = cOfReal 8 := by
      rw [cmId8_eq_cKron3, cmTr8_cKron3, cmTr2_cpI]; simp; grind
    have htrX : cmTr8 (cXXX (F := F)) = cZero := by rw [cXXX, cmTr8_cKron3, cmTr2_cpX]; simp
    have htrY : cmTr8 (cYYY (F := F)) = cZero := by rw [cYYY, cmTr8_cKron3, cmTr2_cpY]; simp
    have htrZ : cmTr8 (cZZZ (F := F)) = cZero := by rw [cZZZ, cmTr8_cKron3, cmTr2_cpZ]; simp
    simp only [octahedronWitness, octahedronRho, cmMul8_scale_right, cmMul8_add_right,
               cmMul8_sub_left, cmMul8_add_left, cmMul8_scale_left, hidL, hidR,
               cXXX_sq, cYYY_sq, cZZZ_sq, cmTr8_scale, cmTr8_sub, cmTr8_add,
               htrI, htrX, htrY, htrZ, htr_XY, htr_YX, htr_YZ, htr_ZY, htr_ZX, htr_XZ]
    simp only [cOfReal, cZero, cAdd, cSub, cScale, Complex.mk.injEq]
    constructor <;> grind
  dsimp only
  rw [hprod_eval, hrho_eval]
  refine ⟨?_, rfl, rfl⟩
  simp only [cOfReal]
  have hbd := octahedron_product_bound ax ay az bx by_ bz cx cy cz s1 s2 s3
    (by grind) (by grind) (by grind) hs1 hs2 hs3
  have hle := le_fAbs (s1 * ax * bx * cx + s2 * ay * by_ * cy + s3 * az * bz * cz)
  grind

/-- Exact 12-product complex primal mixture for the three-axis octahedron. -/
@[simp] def octahedron12Mixture (p1 p2 p3 : F) : CMat 8 F :=
  let xMix := cmScale8 (p1 / 4)
    (cmAdd8 (cmAdd8 (prodRhoComplex 0 1 0 0 1 0 0 1 0) (prodRhoComplex 0 1 0 0 (-1) 0 0 (-1) 0))
            (cmAdd8 (prodRhoComplex 0 (-1) 0 0 1 0 0 (-1) 0) (prodRhoComplex 0 (-1) 0 0 (-1) 0 0 1 0)))
  let yMix := cmScale8 (p2 / 4)
    (cmAdd8 (cmAdd8 (prodRhoComplex 0 0 1 0 0 1 0 0 1) (prodRhoComplex 0 0 1 0 0 (-1) 0 0 (-1)))
            (cmAdd8 (prodRhoComplex 0 0 (-1) 0 0 1 0 0 (-1)) (prodRhoComplex 0 0 (-1) 0 0 (-1) 0 0 1)))
  let zMix := cmScale8 (p3 / 4)
    (cmAdd8 (cmAdd8 (prodRhoComplex 1 0 0 1 0 0 1 0 0) (prodRhoComplex 1 0 0 (-1) 0 0 (-1) 0 0))
            (cmAdd8 (prodRhoComplex (-1) 0 0 1 0 0 (-1) 0 0) (prodRhoComplex (-1) 0 0 (-1) 0 0 1 0 0)))
  cmAdd8 xMix (cmAdd8 yMix zMix)

/-- Structural 4-product parity-averaging identity: for any 2x2 matrices I, P,
    (1/4) sum_{x*y*z = 1} (I+xP) x (I+yP) x (I+zP) = I x I x I + P x P x P. -/
private theorem parity4_cKron3 (I P : CMat 2 F) :
    let plus := fun i j => cAdd (I i j) (P i j)
    let minus := fun i j => cSub (I i j) (P i j)
    cmScale8 ((1 : F) / 4)
      (cmAdd8 (cmAdd8 (cKron3 plus plus plus) (cKron3 plus minus minus))
              (cmAdd8 (cKron3 minus plus minus) (cKron3 minus minus plus))) =
      cmAdd8 (cKron3 I I I) (cKron3 P P P) := by
  funext i j
  apply cpx_ext <;> (simp only [cmScale8, cmAdd8, cKron3, cKron2, cAdd, cSub, cMul, cScale] <;> grind)

/-- Structural signed 4-product parity-averaging identity: for any 2x2 matrices I, P and sign s,
    (1/4) sum_{x,y in {+1,-1}} (I+xP) x (I+yP) x (I+s*x*y*P) = I x I x I + s * (P x P x P). -/
private theorem parity4_cKron3_signed (I P : CMat 2 F) (s : F) :
    let plus := fun i j => cAdd (I i j) (P i j)
    let minus := fun i j => cSub (I i j) (P i j)
    let sPlus := fun i j => cAdd (I i j) (cScale s (P i j))
    let sMinus := fun i j => cSub (I i j) (cScale s (P i j))
    cmScale8 ((1 : F) / 4)
      (cmAdd8 (cmAdd8 (cKron3 plus plus sPlus) (cKron3 plus minus sMinus))
              (cmAdd8 (cKron3 minus plus sMinus) (cKron3 minus minus sPlus))) =
      cmAdd8 (cKron3 I I I) (cmScale8 s (cKron3 P P P)) := by
  funext i j
  apply cpx_ext <;> (simp only [cmScale8, cmAdd8, cKron3, cKron2, cAdd, cSub, cMul, cScale] <;> grind)

private theorem eval4_parity_signed (p s : F) (I P : CMat 2 F)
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
  have hp := parity4_cKron3_signed I P s
  funext i j
  have hpi := congrFun (congrFun hp i) j
  simp only [cmScale8, cmAdd8, cScale, cAdd, Complex.mk.injEq] at hpi ⊢
  constructor <;> grind

private theorem cmAdd8_assoc (A B C : CMat 8 F) :
    cmAdd8 (cmAdd8 A B) C = cmAdd8 A (cmAdd8 B C) := by
  funext i j; apply cpx_ext <;> (simp <;> grind)

private theorem cmAdd8_zero_right (A : CMat 8 F) :
    cmAdd8 A (fun _ _ => cZero) = A := by
  funext i j; apply cpx_ext <;> (simp <;> grind)

/-- Exact 12-product affine matrix identity for the positive-parity octahedron pool
    (valid as a nonnegative convex decomposition when c1, c2, c3 >= 0 and t >= 0). -/
theorem octahedron_12product_sufficiency (c1 c2 c3 t : F)
    (hsum : t * (c1 + c2 + c3) = 1) :
    octahedron12Mixture (t * c1) (t * c2) (t * c3) =
      octahedronRho (t * c1) (t * c2) (t * c3) := by
  have hxP : cBloch2 (0 : F) 1 0 = fun i j => cAdd (cpI i j) (cpX i j) := by
    funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
  have hxM : cBloch2 (0 : F) (-1) 0 = fun i j => cSub (cpI i j) (cpX i j) := by
    funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
  have hyP : cBloch2 (0 : F) 0 1 = fun i j => cAdd (cpI i j) (cpY i j) := by
    funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
  have hyM : cBloch2 (0 : F) 0 (-1) = fun i j => cSub (cpI i j) (cpY i j) := by
    funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
  have hzP : cBloch2 (1 : F) 0 0 = fun i j => cAdd (cpI i j) (cpZ i j) := by
    funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
  have hzM : cBloch2 (-1 : F) 0 0 = fun i j => cSub (cpI i j) (cpZ i j) := by
    funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
  have hpx := parity4_cKron3 (cpI (F := F)) cpX
  have hpy := parity4_cKron3 (cpI (F := F)) cpY
  have hpz := parity4_cKron3 (cpI (F := F)) cpZ
  funext i j
  have hxi := congrFun (congrFun hpx i) j
  have hyi := congrFun (congrFun hpy i) j
  have hzi := congrFun (congrFun hpz i) j
  have hid := congrFun (congrFun (cmId8_eq_cKron3 (F := F)) i) j
  simp only [octahedron12Mixture, prodRhoComplex, octahedronRho, cXXX, cYYY, cZZZ,
             hxP, hxM, hyP, hyM, hzP, hzM]
  simp only [cmScale8, cmAdd8, cScale, cAdd, Complex.mk.injEq] at hxi hyi hzi hid ⊢
  constructor <;> grind

/-- TRUE TWO-SIDED FULL SEPARABILITY IFF for the three-axis octahedron state
    for ALL c1, c2, c3 : F (arbitrary signs!) and ALL 0 <= t <= 1:
    IsSeparable (octahedronRho (t*c1) (t*c2) (t*c3)) <-> t * (|c1| + |c2| + |c3|) <= 1. -/
theorem octahedron_separable_iff (c1 c2 c3 t : F)
    (ht0 : (0 : F) ≤ t) (_ht1 : t ≤ 1) :
    IsSeparable (octahedronRho (t * c1) (t * c2) (t * c3)) ↔
      t * (fAbs c1 + fAbs c2 + fAbs c3) ≤ 1 := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  let s1 : F := by classical exact if (0 : F) ≤ c1 then 1 else -1
  let s2 : F := by classical exact if (0 : F) ≤ c2 then 1 else -1
  let s3 : F := by classical exact if (0 : F) ≤ c3 then 1 else -1
  have hs1 : s1 ^ 2 = 1 := by
    dsimp only [s1]; by_cases h : (0 : F) ≤ c1 <;> simp [h] <;> grind
  have hs2 : s2 ^ 2 = 1 := by
    dsimp only [s2]; by_cases h : (0 : F) ≤ c2 <;> simp [h] <;> grind
  have hs3 : s3 ^ 2 = 1 := by
    dsimp only [s3]; by_cases h : (0 : F) ≤ c3 <;> simp [h] <;> grind
  have hsc1 : s1 * c1 = fAbs c1 := by
    dsimp only [s1]; by_cases h : (0 : F) ≤ c1
    · simp only [h, ↓reduceIte, fAbs_of_nonneg h]; grind
    · simp only [h, ↓reduceIte, fAbs_of_neg h]; grind
  have hsc2 : s2 * c2 = fAbs c2 := by
    dsimp only [s2]; by_cases h : (0 : F) ≤ c2
    · simp only [h, ↓reduceIte, fAbs_of_nonneg h]; grind
    · simp only [h, ↓reduceIte, fAbs_of_neg h]; grind
  have hsc3 : s3 * c3 = fAbs c3 := by
    dsimp only [s3]; by_cases h : (0 : F) ≤ c3
    · simp only [h, ↓reduceIte, fAbs_of_nonneg h]; grind
    · simp only [h, ↓reduceIte, fAbs_of_neg h]; grind
  have hsabs1 : s1 * fAbs c1 = c1 := by
    have h : s1 * (s1 * c1) = c1 := by
      have : s1 * (s1 * c1) = s1 ^ 2 * c1 := by grind
      rw [this, hs1]; grind
    rw [hsc1] at h; exact h
  have hsabs2 : s2 * fAbs c2 = c2 := by
    have h : s2 * (s2 * c2) = c2 := by
      have : s2 * (s2 * c2) = s2 ^ 2 * c2 := by grind
      rw [this, hs2]; grind
    rw [hsc2] at h; exact h
  have hsabs3 : s3 * fAbs c3 = c3 := by
    have h : s3 * (s3 * c3) = c3 := by
      have : s3 * (s3 * c3) = s3 ^ 2 * c3 := by grind
      rw [this, hs3]; grind
    rw [hsc3] at h; exact h
  constructor
  · -- Necessity: witness_not_separable + octahedron_witness_necessity
    intro hsep
    by_cases hle : t * (fAbs c1 + fAbs c2 + fAbs c3) ≤ 1
    · exact hle
    · exfalso
      apply witness_not_separable (octahedronWitness s1 s2 s3)
        (octahedronRho (t * c1) (t * c2) (t * c3))
      · intro p
        exact (octahedron_witness_necessity s1 s2 s3 c1 c2 c3 t
          p.a.z p.a.x p.a.y p.b.z p.b.x p.b.y p.c.z p.c.x p.c.y
          hs1 hs2 hs3 p.a.norm_le p.b.norm_le p.c.norm_le).1
      · have hev := (octahedron_witness_necessity s1 s2 s3 c1 c2 c3 t
          0 0 0 0 0 0 0 0 0 hs1 hs2 hs3 (by grind) (by grind) (by grind)).2.2
        rw [hev, hsc1, hsc2, hsc3]
        simp only [cOfReal]
        grind
      · exact hsep
  · -- Sufficiency: explicit 13-term nonnegative ConvexMixture (12 signed parity + white noise)
    intro hle
    let p1 := t * fAbs c1
    let p2 := t * fAbs c2
    let p3 := t * fAbs c3
    let w0 := 1 - (p1 + p2 + p3)
    have hp1 : (0 : F) ≤ p1 := mul_nonneg_of_nonneg ht0 (fAbs_nonneg c1)
    have hp2 : (0 : F) ≤ p2 := mul_nonneg_of_nonneg ht0 (fAbs_nonneg c2)
    have hp3 : (0 : F) ≤ p3 := mul_nonneg_of_nonneg ht0 (fAbs_nonneg c3)
    have hw0 : (0 : F) ≤ w0 := by dsimp only [w0, p1, p2, p3]; grind
    have h4pos : (0 : F) < 4 := by grind
    have hp1q : (0 : F) ≤ p1 / 4 := div_nonneg_of_nonneg hp1 h4pos
    have hp2q : (0 : F) ≤ p2 / 4 := div_nonneg_of_nonneg hp2 h4pos
    have hp3q : (0 : F) ≤ p3 / 4 := div_nonneg_of_nonneg hp3 h4pos
    -- Single-qubit BlochBall constructors for signed axes and maximally mixed state
    let bX_p : BlochBall F := ⟨0, 1, 0, by grind⟩
    let bX_m : BlochBall F := ⟨0, -1, 0, by grind⟩
    let bX_sp : BlochBall F := ⟨0, s1, 0, by rw [show (0 : F) ^ 2 + s1 ^ 2 + 0 ^ 2 = s1 ^ 2 by grind, hs1]; grind⟩
    let bX_sm : BlochBall F := ⟨0, -s1, 0, by rw [show (0 : F) ^ 2 + (-s1) ^ 2 + 0 ^ 2 = s1 ^ 2 by grind, hs1]; grind⟩
    let bY_p : BlochBall F := ⟨0, 0, 1, by grind⟩
    let bY_m : BlochBall F := ⟨0, 0, -1, by grind⟩
    let bY_sp : BlochBall F := ⟨0, 0, s2, by rw [show (0 : F) ^ 2 + 0 ^ 2 + s2 ^ 2 = s2 ^ 2 by grind, hs2]; grind⟩
    let bY_sm : BlochBall F := ⟨0, 0, -s2, by rw [show (0 : F) ^ 2 + 0 ^ 2 + (-s2) ^ 2 = s2 ^ 2 by grind, hs2]; grind⟩
    let bZ_p : BlochBall F := ⟨1, 0, 0, by grind⟩
    let bZ_m : BlochBall F := ⟨-1, 0, 0, by grind⟩
    let bZ_sp : BlochBall F := ⟨s3, 0, 0, by rw [show s3 ^ 2 + (0 : F) ^ 2 + 0 ^ 2 = s3 ^ 2 by grind, hs3]; grind⟩
    let bZ_sm : BlochBall F := ⟨-s3, 0, 0, by rw [show (-s3) ^ 2 + (0 : F) ^ 2 + 0 ^ 2 = s3 ^ 2 by grind, hs3]; grind⟩
    let b0 : BlochBall F := ⟨0, 0, 0, by grind⟩
    let terms : List (F × ProdState F) :=
      [ (p1 / 4, ⟨bX_p, bX_p, bX_sp⟩), (p1 / 4, ⟨bX_p, bX_m, bX_sm⟩),
        (p1 / 4, ⟨bX_m, bX_p, bX_sm⟩), (p1 / 4, ⟨bX_m, bX_m, bX_sp⟩),
        (p2 / 4, ⟨bY_p, bY_p, bY_sp⟩), (p2 / 4, ⟨bY_p, bY_m, bY_sm⟩),
        (p2 / 4, ⟨bY_m, bY_p, bY_sm⟩), (p2 / 4, ⟨bY_m, bY_m, bY_sp⟩),
        (p3 / 4, ⟨bZ_p, bZ_p, bZ_sp⟩), (p3 / 4, ⟨bZ_p, bZ_m, bZ_sm⟩),
        (p3 / 4, ⟨bZ_m, bZ_p, bZ_sm⟩), (p3 / 4, ⟨bZ_m, bZ_m, bZ_sp⟩),
        (w0, ⟨b0, b0, b0⟩) ]
    have hnn : ∀ entry ∈ terms, (0 : F) ≤ entry.1 := by
      intro entry hentry
      simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hentry
      rcases hentry with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        assumption
    have hsumw : sumWeights terms = 1 := by
      simp only [terms, sumWeights, w0]
      grind
    refine ⟨⟨terms, hnn, hsumw⟩, ?_⟩
    -- Structural matrix equality via parity4_cKron3_signed!
    have hxP : cBloch2 (0 : F) 1 0 = fun i j => cAdd (cpI i j) (cpX i j) := by
      funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
    have hxM : cBloch2 (0 : F) (-1) 0 = fun i j => cSub (cpI i j) (cpX i j) := by
      funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
    have hxSP : cBloch2 (0 : F) s1 0 = fun i j => cAdd (cpI i j) (cScale s1 (cpX i j)) := by
      funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (simp <;> grind)
    have hxSM : cBloch2 (0 : F) (-s1) 0 = fun i j => cSub (cpI i j) (cScale s1 (cpX i j)) := by
      funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (simp <;> grind)
    have hyP : cBloch2 (0 : F) 0 1 = fun i j => cAdd (cpI i j) (cpY i j) := by
      funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
    have hyM : cBloch2 (0 : F) 0 (-1) = fun i j => cSub (cpI i j) (cpY i j) := by
      funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
    have hySP : cBloch2 (0 : F) 0 s2 = fun i j => cAdd (cpI i j) (cScale s2 (cpY i j)) := by
      funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (simp <;> grind)
    have hySM : cBloch2 (0 : F) 0 (-s2) = fun i j => cSub (cpI i j) (cScale s2 (cpY i j)) := by
      funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (simp <;> grind)
    have hzP : cBloch2 (1 : F) 0 0 = fun i j => cAdd (cpI i j) (cpZ i j) := by
      funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
    have hzM : cBloch2 (-1 : F) 0 0 = fun i j => cSub (cpI i j) (cpZ i j) := by
      funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
    have hzSP : cBloch2 s3 0 0 = fun i j => cAdd (cpI i j) (cScale s3 (cpZ i j)) := by
      funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (simp <;> grind)
    have hzSM : cBloch2 (-s3) 0 0 = fun i j => cSub (cpI i j) (cScale s3 (cpZ i j)) := by
      funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (simp <;> grind)
    have h0I : cBloch2 (0 : F) 0 0 = cpI := by
      funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
    have hXsum := eval4_parity_signed p1 s1 cpI cpX
      ⟨bX_p, bX_p, bX_sp⟩ ⟨bX_p, bX_m, bX_sm⟩ ⟨bX_m, bX_p, bX_sm⟩ ⟨bX_m, bX_m, bX_sp⟩
      (by simp only [ProdState.toMat, prodRhoComplex, bX_p, bX_sp, hxP, hxSP])
      (by simp only [ProdState.toMat, prodRhoComplex, bX_p, bX_m, bX_sm, hxP, hxM, hxSM])
      (by simp only [ProdState.toMat, prodRhoComplex, bX_m, bX_p, bX_sm, hxM, hxP, hxSM])
      (by simp only [ProdState.toMat, prodRhoComplex, bX_m, bX_sp, hxM, hxSP])
    have hYsum := eval4_parity_signed p2 s2 cpI cpY
      ⟨bY_p, bY_p, bY_sp⟩ ⟨bY_p, bY_m, bY_sm⟩ ⟨bY_m, bY_p, bY_sm⟩ ⟨bY_m, bY_m, bY_sp⟩
      (by simp only [ProdState.toMat, prodRhoComplex, bY_p, bY_sp, hyP, hySP])
      (by simp only [ProdState.toMat, prodRhoComplex, bY_p, bY_m, bY_sm, hyP, hyM, hySM])
      (by simp only [ProdState.toMat, prodRhoComplex, bY_m, bY_p, bY_sm, hyM, hyP, hySM])
      (by simp only [ProdState.toMat, prodRhoComplex, bY_m, bY_sp, hyM, hySP])
    have hZsum := eval4_parity_signed p3 s3 cpI cpZ
      ⟨bZ_p, bZ_p, bZ_sp⟩ ⟨bZ_p, bZ_m, bZ_sm⟩ ⟨bZ_m, bZ_p, bZ_sm⟩ ⟨bZ_m, bZ_m, bZ_sp⟩
      (by simp only [ProdState.toMat, prodRhoComplex, bZ_p, bZ_sp, hzP, hzSP])
      (by simp only [ProdState.toMat, prodRhoComplex, bZ_p, bZ_m, bZ_sm, hzP, hzM, hzSM])
      (by simp only [ProdState.toMat, prodRhoComplex, bZ_m, bZ_p, bZ_sm, hzM, hzP, hzSM])
      (by simp only [ProdState.toMat, prodRhoComplex, bZ_m, bZ_sp, hzM, hzSP])
    have hW0 : (ProdState.mk b0 b0 b0).toMat = cmScale8 ((1 : F) / 8) (cKron3 cpI cpI cpI) := by
      simp only [ProdState.toMat, prodRhoComplex, b0, h0I]
    have heval : evalWeightedList terms =
        cmAdd8 (cmScale8 (p1 / 8) (cmAdd8 (cKron3 cpI cpI cpI) (cmScale8 s1 (cKron3 cpX cpX cpX))))
          (cmAdd8 (cmScale8 (p2 / 8) (cmAdd8 (cKron3 cpI cpI cpI) (cmScale8 s2 (cKron3 cpY cpY cpY))))
            (cmAdd8 (cmScale8 (p3 / 8) (cmAdd8 (cKron3 cpI cpI cpI) (cmScale8 s3 (cKron3 cpZ cpZ cpZ))))
                    (cmScale8 w0 (cmScale8 ((1 : F) / 8) (cKron3 cpI cpI cpI))))) := by
      simp only [terms, evalWeightedList, cmAdd8_zero_right, hW0]
      rw [← hXsum, ← hYsum, ← hZsum]
      simp only [cmAdd8_assoc]
    change evalWeightedList terms = octahedronRho (t * c1) (t * c2) (t * c3)
    rw [heval]
    have hp1s : p1 * s1 = t * c1 := by dsimp only [p1]; rw [show t * fAbs c1 * s1 = t * (s1 * fAbs c1) by grind, hsabs1]
    have hp2s : p2 * s2 = t * c2 := by dsimp only [p2]; rw [show t * fAbs c2 * s2 = t * (s2 * fAbs c2) by grind, hsabs2]
    have hp3s : p3 * s3 = t * c3 := by dsimp only [p3]; rw [show t * fAbs c3 * s3 = t * (s3 * fAbs c3) by grind, hsabs3]
    have hsum_p : p1 + p2 + p3 + w0 = 1 := by dsimp only [w0]; grind
    simp only [octahedronRho, cXXX, cYYY, cZZZ, cmId8_eq_cKron3]
    funext i j
    simp only [cmScale8, cmAdd8, cScale, cAdd, Complex.mk.injEq]
    constructor <;> grind

theorem octahedron_visibility_lower_bound (c1 c2 c3 t : F)
    (hnorm : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 1)
    (hthresh : t * (fAbs c1 + fAbs c2 + fAbs c3) = 1) :
    (fAbs c1 + fAbs c2 + fAbs c3) ^ 2 ≤ 3 ∧ (1 : F) / 3 ≤ t ^ 2 := by
  have hcs : (fAbs c1 + fAbs c2 + fAbs c3) ^ 2 ≤ 3 := by
    have h := sum_sq_three_cs (fAbs c1) (fAbs c2) (fAbs c3)
    rw [fAbs_sq, fAbs_sq, fAbs_sq, hnorm] at h
    grind
  refine ⟨hcs, ?_⟩
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have ht2_nn : (0 : F) ≤ t ^ 2 := sq_nonneg t
  have hmul : t ^ 2 * (fAbs c1 + fAbs c2 + fAbs c3) ^ 2 = 1 := by
    have : t ^ 2 * (fAbs c1 + fAbs c2 + fAbs c3) ^ 2 = (t * (fAbs c1 + fAbs c2 + fAbs c3)) ^ 2 := by grind
    rw [this, hthresh]; grind
  have h3t2 : (1 : F) ≤ 3 * t ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hcs ht2_nn
    grind
  have h3pos : (0 : F) < (3 : F) := by grind
  have hinv := inv_pos_of_pos h3pos
  have hm := mul_le_mul_of_nonneg_right h3t2 (by grind : (0 : F) ≤ (3 : F)⁻¹)
  have h3ne : (3 : F) ≠ 0 := by grind
  grind

theorem octahedron_equal_axis_extremizer (c0 t : F)
    (hc0 : (0 : F) < c0) (hnorm : 3 * c0 ^ 2 = 1) (ht : (0 : F) ≤ t)
    (hsep : t * (3 * c0) ≤ 1) :
    t ^ 2 ≤ (1 : F) / 3 := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hnn : (0 : F) ≤ t * (3 * c0) := mul_nonneg_of_nonneg ht (by grind)
  have hsq : (t * (3 * c0)) ^ 2 ≤ 1 ^ 2 := sq_le_sq_of_nonneg hnn hsep
  have hid : (t * (3 * c0)) ^ 2 = 3 * t ^ 2 := by
    have : (t * (3 * c0)) ^ 2 = 3 * t ^ 2 * (3 * c0 ^ 2) := by grind
    rw [this, hnorm]; grind
  rw [hid] at hsq
  have h3pos : (0 : F) < (3 : F) := by grind
  have hinv := inv_pos_of_pos h3pos
  have hm := mul_le_mul_of_nonneg_right hsq (by grind : (0 : F) ≤ (3 : F)⁻¹)
  have h3ne : (3 : F) ≠ 0 := by grind
  grind

end ClassificationLMM

end Rank4PPT
