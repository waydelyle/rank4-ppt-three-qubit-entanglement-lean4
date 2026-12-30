/-
  OrderedField.lean
  Pure Init-only abstraction of a linearly ordered field built on Lean 4.36's
  built-in `Lean.Grind.Field`, `Std.IsLinearOrder`, `Std.LawfulOrderLT`, and
  `Lean.Grind.OrderedRing`, together with the concrete `Rat` instance and core
  algebraic inequalities (square nonnegativity, AM-GM, 3-variable AM-GM,
  Cauchy-Schwarz, and absolute value).
-/

namespace Rank4PPT

class OrderedField (F : Type u) extends
    Lean.Grind.Field F, LE F, LT F,
    Std.IsLinearOrder F, Std.LawfulOrderLT F, Lean.Grind.OrderedRing F

instance : OrderedField Rat where

section OrderedFieldLemmas

variable {F : Type u} [OrderedField F]

@[simp] theorem of_add_zero (a : F) : a + 0 = a := Lean.Grind.Semiring.add_zero a
@[simp] theorem of_zero_add (a : F) : 0 + a = a := by
  rw [Lean.Grind.Semiring.add_comm, Lean.Grind.Semiring.add_zero]
@[simp] theorem of_mul_zero (a : F) : a * 0 = 0 := Lean.Grind.Semiring.mul_zero a
@[simp] theorem of_zero_mul (a : F) : 0 * a = 0 := Lean.Grind.Semiring.zero_mul a
@[simp] theorem of_mul_one (a : F) : a * 1 = a := Lean.Grind.Semiring.mul_one a
@[simp] theorem of_one_mul (a : F) : 1 * a = a := Lean.Grind.Semiring.one_mul a
@[simp] theorem of_neg_zero : -(0 : F) = 0 := by grind
@[simp] theorem of_sub_zero (a : F) : a - 0 = a := by grind
@[simp] theorem of_zero_sub (a : F) : 0 - a = -a := by grind
@[simp] theorem of_neg_neg (a : F) : -(-a) = a := by grind
@[simp] theorem of_mul_neg_one (a : F) : a * (-1) = -a := by grind
@[simp] theorem of_neg_one_mul (a : F) : (-1) * a = -a := by grind
@[simp] theorem of_sub_self (a : F) : a - a = 0 := by grind
@[simp] theorem of_add_neg_self (a : F) : a + (-a) = 0 := by grind
@[simp] theorem of_neg_add_self (a : F) : (-a) + a = 0 := Lean.Grind.Ring.neg_add_cancel a
@[simp] theorem of_zero_div (a : F) : (0 : F) / a = 0 := by
  rw [Lean.Grind.Field.div_eq_mul_inv, of_zero_mul]

theorem mul_pos_of_pos {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a * b := by
  have h := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right ha hb
  have h0 : (0 : F) * b = 0 := by grind
  rw [h0] at h
  exact h

theorem mul_nonneg_of_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : (0 : F) ≤ a * b := by
  by_cases ha0 : a = 0
  · subst ha0
    have h0 : (0 : F) * b = 0 := by grind
    rw [h0]
    exact Std.IsPreorder.le_refl 0
  · by_cases hb0 : b = 0
    · subst hb0
      have h0 : a * (0 : F) = 0 := by grind
      rw [h0]
      exact Std.IsPreorder.le_refl 0
    · have ha' : (0 : F) < a := by grind
      have hb' : (0 : F) < b := by grind
      have hp : (0 : F) < a * b := mul_pos_of_pos ha' hb'
      grind

theorem sq_nonneg (a : F) : (0 : F) ≤ a ^ 2 := by
  have hsq : a ^ 2 = a * a := by grind
  rw [hsq]
  rcases Std.IsLinearPreorder.le_total (0 : F) a with ha | ha
  · exact mul_nonneg_of_nonneg ha ha
  · have hna : (0 : F) ≤ -a := by grind
    have hmul : (0 : F) ≤ (-a) * (-a) := mul_nonneg_of_nonneg hna hna
    have heq : (-a) * (-a) = a * a := by grind
    rw [heq] at hmul
    exact hmul

theorem sq_pos_of_ne_zero {a : F} (ha : a ≠ 0) : (0 : F) < a ^ 2 := by
  have hsq : a ^ 2 = a * a := by grind
  rw [hsq]
  rcases Std.IsLinearPreorder.le_total (0 : F) a with h | h
  · have hpos : (0 : F) < a := by grind
    exact mul_pos_of_pos hpos hpos
  · have hpos : (0 : F) < -a := by grind
    have hp : (0 : F) < (-a) * (-a) := mul_pos_of_pos hpos hpos
    have heq : (-a) * (-a) = a * a := by grind
    rw [heq] at hp
    exact hp

theorem inv_pos_of_pos {a : F} (ha : (0 : F) < a) : (0 : F) < a⁻¹ := by
  have hne : a ≠ 0 := by grind
  have hmul : a * a⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hne
  have h1 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  rcases Std.IsLinearPreorder.le_total (0 : F) a⁻¹ with h | h
  · by_cases hi : a⁻¹ = 0
    · rw [hi] at hmul; grind
    · grind
  · have hneg : (0 : F) ≤ -a⁻¹ := by grind
    have hp : (0 : F) ≤ a * (-a⁻¹) := mul_nonneg_of_nonneg (by grind) hneg
    have heq : a * (-a⁻¹) = -(a * a⁻¹) := by grind
    rw [heq, hmul] at hp
    grind

theorem div_pos_of_pos {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a / b := by
  rw [Lean.Grind.Field.div_eq_mul_inv]
  exact mul_pos_of_pos ha (inv_pos_of_pos hb)

theorem div_nonneg_of_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [Lean.Grind.Field.div_eq_mul_inv]
  have hi : (0 : F) < b⁻¹ := inv_pos_of_pos hb
  exact mul_nonneg_of_nonneg ha (by grind)

theorem mul_le_mul_of_nonneg_left {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) : c * a ≤ c * b := by
  have h : (0 : F) ≤ c * (b - a) := mul_nonneg_of_nonneg hc (by grind)
  have heq : c * (b - a) = c * b - c * a := by grind
  rw [heq] at h
  grind

theorem mul_le_mul_of_nonneg_right {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) : a * c ≤ b * c := by
  have h := mul_le_mul_of_nonneg_left hab hc
  have h1 : c * a = a * c := by grind
  have h2 : c * b = b * c := by grind
  rw [h1, h2] at h
  exact h

theorem mul_le_mul_nonneg {a b c d : F}
    (ha : (0 : F) ≤ a) (hab : a ≤ b) (hc : (0 : F) ≤ c) (hcd : c ≤ d) : a * c ≤ b * d := by
  have h1 : a * c ≤ b * c := mul_le_mul_of_nonneg_right hab hc
  have hb : (0 : F) ≤ b := by grind
  have h2 : b * c ≤ b * d := mul_le_mul_of_nonneg_left hcd hb
  grind

theorem sq_le_sq_of_nonneg {a b : F} (ha : (0 : F) ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  have h1 : a ^ 2 = a * a := by grind
  have h2 : b ^ 2 = b * b := by grind
  rw [h1, h2]
  exact mul_le_mul_nonneg ha hab ha hab

theorem le_of_sq_le_sq {a b : F} (hb : (0 : F) ≤ b) (hsq : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_cases h : a ≤ b
  · exact h
  · have hlt : b < a := by grind
    have hpos : (0 : F) < a + b := by grind
    have hdiff : (0 : F) < a - b := by grind
    have hprod : (0 : F) < (a + b) * (a - b) := mul_pos_of_pos hpos hdiff
    have heq : (a + b) * (a - b) = a ^ 2 - b ^ 2 := by grind
    rw [heq] at hprod
    grind

theorem lt_of_sq_lt_sq {a b : F} (hb : (0 : F) ≤ b) (hsq : a ^ 2 < b ^ 2) : a < b := by
  by_cases h : a < b
  · exact h
  · have hle : b ≤ a := by grind
    have hsq2 : b ^ 2 ≤ a ^ 2 := sq_le_sq_of_nonneg hb hle
    grind

theorem two_mul_le_add_sq (a b : F) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  have h := sq_nonneg (a - b)
  have heq : (a - b) ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b := by grind
  rw [heq] at h
  grind

theorem cauchy_schwarz_2d (x1 x2 y1 y2 : F) :
    (x1 * y1 + x2 * y2) ^ 2 ≤ (x1 ^ 2 + x2 ^ 2) * (y1 ^ 2 + y2 ^ 2) := by
  have h := sq_nonneg (x1 * y2 - x2 * y1)
  have heq : (x1 ^ 2 + x2 ^ 2) * (y1 ^ 2 + y2 ^ 2) - (x1 * y1 + x2 * y2) ^ 2 =
      (x1 * y2 - x2 * y1) ^ 2 := by grind
  grind

theorem det_sq_le_norm_sq_prod (x1 x2 y1 y2 : F) :
    (x1 * y2 - x2 * y1) ^ 2 ≤ (x1 ^ 2 + x2 ^ 2) * (y1 ^ 2 + y2 ^ 2) := by
  have h := sq_nonneg (x1 * y1 + x2 * y2)
  have heq : (x1 ^ 2 + x2 ^ 2) * (y1 ^ 2 + y2 ^ 2) - (x1 * y2 - x2 * y1) ^ 2 =
      (x1 * y1 + x2 * y2) ^ 2 := by grind
  grind

theorem amgm3_cube {x y z : F} (hx : (0 : F) ≤ x) (hy : (0 : F) ≤ y) (hz : (0 : F) ≤ z) :
    27 * x * y * z ≤ (x + y + z) ^ 3 := by
  have h1 : (0 : F) ≤ (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by
    have hs1 : (0 : F) ≤ x + y + z := by grind
    have hs2 : (0 : F) ≤ (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 := by
      have a := sq_nonneg (x - y)
      have b := sq_nonneg (y - z)
      have c := sq_nonneg (z - x)
      grind
    exact mul_nonneg_of_nonneg hs1 hs2
  have h2 : (0 : F) ≤ x * (y - z) ^ 2 := mul_nonneg_of_nonneg hx (sq_nonneg (y - z))
  have h3 : (0 : F) ≤ y * (z - x) ^ 2 := mul_nonneg_of_nonneg hy (sq_nonneg (z - x))
  have h4 : (0 : F) ≤ z * (x - y) ^ 2 := mul_nonneg_of_nonneg hz (sq_nonneg (x - y))
  have hid : 2 * ((x + y + z) ^ 3 - 27 * x * y * z) =
      (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) +
      6 * (x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2) := by grind
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  grind

theorem sum_sq_three_cs (a b c : F) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  have h1 := sq_nonneg (a - b)
  have h2 := sq_nonneg (b - c)
  have h3 := sq_nonneg (c - a)
  have hid : 3 * (a ^ 2 + b ^ 2 + c ^ 2) - (a + b + c) ^ 2 =
      (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by grind
  grind

/-- Classical absolute value on any linearly ordered field. -/
noncomputable def fAbs (a : F) : F := by
  classical exact if (0 : F) ≤ a then a else -a

theorem fAbs_of_nonneg {a : F} (ha : (0 : F) ≤ a) : fAbs a = a := by
  unfold fAbs; simp [ha]

theorem fAbs_of_neg {a : F} (ha : ¬ (0 : F) ≤ a) : fAbs a = -a := by
  unfold fAbs; simp [ha]

theorem fAbs_nonneg (a : F) : (0 : F) ≤ fAbs a := by
  unfold fAbs
  by_cases h : (0 : F) ≤ a
  · simp [h]
  · simp [h]; grind

theorem fAbs_sq (a : F) : (fAbs a) ^ 2 = a ^ 2 := by
  unfold fAbs
  by_cases h : (0 : F) ≤ a
  · simp [h]
  · simp [h]; grind

theorem le_fAbs (a : F) : a ≤ fAbs a := by
  unfold fAbs
  by_cases h : (0 : F) ≤ a
  · simp [h]
  · simp [h]; grind

theorem neg_le_fAbs (a : F) : -a ≤ fAbs a := by
  unfold fAbs
  by_cases h : (0 : F) ≤ a
  · simp [h]; grind
  · simp [h]

theorem fAbs_le_of_bounds {a b : F} (h1 : a ≤ b) (h2 : -a ≤ b) : fAbs a ≤ b := by
  unfold fAbs
  by_cases h : (0 : F) ≤ a
  · simp [h]; exact h1
  · simp [h]; exact h2

theorem fAbs_neg (a : F) : fAbs (-a) = fAbs a := by
  unfold fAbs
  by_cases h1 : (0 : F) ≤ a <;> by_cases h2 : (0 : F) ≤ -a <;> simp [h1, h2] <;> grind

theorem fAbs_add_le (a b : F) : fAbs (a + b) ≤ fAbs a + fAbs b := by
  have ha1 := le_fAbs a
  have ha2 := neg_le_fAbs a
  have hb1 := le_fAbs b
  have hb2 := neg_le_fAbs b
  exact fAbs_le_of_bounds (by grind) (by grind)

theorem fAbs_sub_le (a b : F) : fAbs (a - b) ≤ fAbs a + fAbs b := by
  have h := fAbs_add_le a (-b)
  rw [fAbs_neg] at h
  have heq : a + -b = a - b := by grind
  rw [heq] at h
  exact h

theorem fAbs_mul (a b : F) : fAbs (a * b) = fAbs a * fAbs b := by
  have h1 : (fAbs (a * b)) ^ 2 = (fAbs a * fAbs b) ^ 2 := by
    rw [fAbs_sq]
    have ha := fAbs_sq a
    have hb := fAbs_sq b
    have heq : (fAbs a * fAbs b) ^ 2 = (fAbs a) ^ 2 * (fAbs b) ^ 2 := by grind
    rw [heq, ha, hb]
    grind
  have hn1 := fAbs_nonneg (a * b)
  have hn2 := mul_nonneg_of_nonneg (fAbs_nonneg a) (fAbs_nonneg b)
  have hle1 : fAbs (a * b) ≤ fAbs a * fAbs b := le_of_sq_le_sq hn2 (by rw [h1]; exact Std.IsPreorder.le_refl _)
  have hle2 : fAbs a * fAbs b ≤ fAbs (a * b) := le_of_sq_le_sq hn1 (by rw [h1]; exact Std.IsPreorder.le_refl _)
  exact Std.IsPartialOrder.le_antisymm _ _ hle1 hle2

theorem two_mul_fAbs_le_add_sq (a b : F) : 2 * fAbs (a * b) ≤ a ^ 2 + b ^ 2 := by
  have h1 : 2 * a * b ≤ a ^ 2 + b ^ 2 := two_mul_le_add_sq a b
  have h2 : 2 * (-a) * b ≤ (-a) ^ 2 + b ^ 2 := two_mul_le_add_sq (-a) b
  have h3 : fAbs (a * b) ≤ (a ^ 2 + b ^ 2) / 2 := by
    have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    have h2pos : (0 : F) < (2 : F) := by grind
    have hmul : (2 : F) * ((a ^ 2 + b ^ 2) / 2) = a ^ 2 + b ^ 2 := by
      have hne : (2 : F) ≠ 0 := by grind
      grind
    apply fAbs_le_of_bounds
    · have : 2 * (a * b) ≤ 2 * ((a ^ 2 + b ^ 2) / 2) := by grind
      have hinv := inv_pos_of_pos h2pos
      have hm := mul_le_mul_of_nonneg_left this (by grind : (0 : F) ≤ (2 : F)⁻¹)
      have hne : (2 : F) ≠ 0 := by grind
      grind
    · have : 2 * (-(a * b)) ≤ 2 * ((a ^ 2 + b ^ 2) / 2) := by grind
      have hinv := inv_pos_of_pos h2pos
      have hm := mul_le_mul_of_nonneg_left this (by grind : (0 : F) ≤ (2 : F)⁻¹)
      have hne : (2 : F) ≠ 0 := by grind
      grind
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have h2pos : (0 : F) < (2 : F) := by grind
  have hm := mul_le_mul_of_nonneg_left h3 (by grind : (0 : F) ≤ (2 : F))
  have hne : (2 : F) ≠ 0 := by grind
  grind

end OrderedFieldLemmas

end Rank4PPT
