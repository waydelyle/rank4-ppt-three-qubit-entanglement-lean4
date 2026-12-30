/-
  Separability.lean
  Pure Init-only semantic foundations for 3-qubit quantum states over any OrderedField F:
  - BlochBall F, ProdState F, ConvexMixture F, and IsSeparable
  - Real-to-complex matrix embedding cOfRealMat
  - IsHermitian, quadratic form quadForm, IsPSD, and spectral-free scaled-projector PSD proof
  - IsPPT (all 3 single-site partial transposes + original state PSD)
  - One-body partial traces trBC, trAC, trAB and IsLMM
  - Finite-mixture trace linearity, weighted real-sum Cauchy-Schwarz, and witness_not_separable
  - IsPPT and IsLMM certificates for the 6D section states
-/

import Rank4PPT.SixDimSection

namespace Rank4PPT

section Separability

variable {F : Type u} [OrderedField F]

/-! ### 1. Basic Complex & 2x2/8x8 Algebraic Helpers -/

omit [OrderedField F] in
theorem cpx_ext_eq {a b : Complex F} (hr : a.re = b.re) (hi : a.im = b.im) : a = b := by
  cases a; cases b; cases hr; cases hi; rfl

theorem cMul_conj_self (z : Complex F) :
    cMul (cConj z) z = cOfReal (z.re ^ 2 + z.im ^ 2) := by
  apply cpx_ext_eq <;> (simp <;> grind)

theorem cConj_mul (z w : Complex F) :
    cConj (cMul z w) = cMul (cConj z) (cConj w) := by
  apply cpx_ext_eq <;> (simp <;> grind)

theorem cConj_add (z w : Complex F) :
    cConj (cAdd z w) = cAdd (cConj z) (cConj w) := by
  apply cpx_ext_eq <;> (simp <;> grind)

theorem cMul_assoc (a b c : Complex F) :
    cMul (cMul a b) c = cMul a (cMul b c) := by
  apply cpx_ext_eq <;> (simp <;> grind)

theorem cMul_comm (a b : Complex F) :
    cMul a b = cMul b a := by
  apply cpx_ext_eq <;> (simp <;> grind)

theorem cMul_scale_left (r : F) (z w : Complex F) :
    cMul (cScale r z) w = cScale r (cMul z w) := by
  apply cpx_ext_eq <;> (simp <;> grind)

theorem cMul_scale_right (r : F) (z w : Complex F) :
    cMul z (cScale r w) = cScale r (cMul z w) := by
  apply cpx_ext_eq <;> (simp <;> grind)

theorem cSum8_add (f g : Fin 8 → Complex F) :
    cSum8 (fun i => cAdd (f i) (g i)) = cAdd (cSum8 f) (cSum8 g) := by
  apply cpx_ext_eq <;> (simp <;> grind)

theorem cSum8_mul_left (c : Complex F) (f : Fin 8 → Complex F) :
    cSum8 (fun i => cMul c (f i)) = cMul c (cSum8 f) := by
  apply cpx_ext_eq <;> (simp <;> grind)

theorem cSum8_mul_right (f : Fin 8 → Complex F) (c : Complex F) :
    cSum8 (fun i => cMul (f i) c) = cMul (cSum8 f) c := by
  apply cpx_ext_eq <;> (simp <;> grind)

theorem cSum8_scale (r : F) (f : Fin 8 → Complex F) :
    cSum8 (fun i => cScale r (f i)) = cScale r (cSum8 f) := by
  apply cpx_ext_eq <;> (simp <;> grind)

theorem cSum8_conj (f : Fin 8 → Complex F) :
    cConj (cSum8 f) = cSum8 (fun i => cConj (f i)) := by
  apply cpx_ext_eq <;> (simp <;> grind)

theorem cSum8_swap (f : Fin 8 → Fin 8 → Complex F) :
    cSum8 (fun i => cSum8 (fun j => f i j)) = cSum8 (fun j => cSum8 (fun i => f i j)) := by
  have h1 : cSum8 (fun i => cSum8 (fun j => f i j)) =
      cAdd (cAdd (cAdd (cSum8 (f f8_0)) (cSum8 (f f8_1))) (cAdd (cSum8 (f f8_2)) (cSum8 (f f8_3))))
           (cAdd (cAdd (cSum8 (f f8_4)) (cSum8 (f f8_5))) (cAdd (cSum8 (f f8_6)) (cSum8 (f f8_7)))) := rfl
  rw [h1]
  simp only [← cSum8_add]
  rfl

theorem cSum8_nonneg_real (f : Fin 8 → Complex F)
    (h : ∀ i : Fin 8, (0 : F) ≤ (f i).re ∧ (f i).im = 0) :
    (0 : F) ≤ (cSum8 f).re ∧ (cSum8 f).im = 0 := by
  have h0 := h f8_0; have h1 := h f8_1; have h2 := h f8_2; have h3 := h f8_3
  have h4 := h f8_4; have h5 := h f8_5; have h6 := h f8_6; have h7 := h f8_7
  simp only [cSum8, cAdd]
  constructor <;> grind

theorem cmTr8_zero : cmTr8 (fun _ _ => (cZero : Complex F)) = cZero := by
  apply cpx_ext_eq <;> (simp <;> grind)

theorem cmMul8_zero_right (A : CMat 8 F) :
    cmMul8 A (fun _ _ => cZero) = fun _ _ => cZero := by
  funext i j; apply cpx_ext_eq <;> (simp <;> grind)

theorem cmMul8_id_left (A : CMat 8 F) : cmMul8 cmId8 A = A := by
  funext i j; revert i; refine fin8_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

theorem cmMul8_id_right (A : CMat 8 F) : cmMul8 A cmId8 = A := by
  funext i j; revert j; refine fin8_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

theorem cmTr2_cpI_pub : cmTr2 (cpI (F := F)) = cOfReal 2 := by simp; grind
theorem cmTr2_cpX_pub : cmTr2 (cpX (F := F)) = cZero := by simp
theorem cmTr2_cpY_pub : cmTr2 (cpY (F := F)) = cZero := by simp
theorem cmTr2_cpZ_pub : cmTr2 (cpZ (F := F)) = cZero := by simp

theorem cmTr2_cpI_cBloch_pub (z x y : F) :
    cmTr2 (cmMul2 (cpI (F := F)) (cBloch2 z x y)) = cOfReal 2 := by simp; grind
theorem cmTr2_cpX_cBloch_pub (z x y : F) :
    cmTr2 (cmMul2 (cpX (F := F)) (cBloch2 z x y)) = cOfReal (2 * x) := by simp; grind
theorem cmTr2_cpY_cBloch_pub (z x y : F) :
    cmTr2 (cmMul2 (cpY (F := F)) (cBloch2 z x y)) = cOfReal (2 * y) := by simp; grind
theorem cmTr2_cpZ_cBloch_pub (z x y : F) :
    cmTr2 (cmMul2 (cpZ (F := F)) (cBloch2 z x y)) = cOfReal (2 * z) := by simp; grind

theorem cmDagger2_cpI : cmDagger2 (cpI (F := F)) = cpI := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
theorem cmDagger2_cpX : cmDagger2 (cpX (F := F)) = cpX := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
theorem cmDagger2_cpY : cmDagger2 (cpY (F := F)) = cpY := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
theorem cmDagger2_cpZ : cmDagger2 (cpZ (F := F)) = cpZ := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp

theorem cmDagger8_add (A B : CMat 8 F) :
    cmDagger8 (cmAdd8 A B) = cmAdd8 (cmDagger8 A) (cmDagger8 B) := by
  funext i j; apply cpx_ext_eq <;> (simp <;> grind)

theorem cmDagger8_sub (A B : CMat 8 F) :
    cmDagger8 (cmSub8 A B) = cmSub8 (cmDagger8 A) (cmDagger8 B) := by
  funext i j; apply cpx_ext_eq <;> (simp <;> grind)

theorem cmDagger8_scale (r : F) (A : CMat 8 F) :
    cmDagger8 (cmScale8 r A) = cmScale8 r (cmDagger8 A) := by
  funext i j; apply cpx_ext_eq <;> (simp <;> grind)

theorem cmDagger8_cKron3 (A B C : CMat 2 F) :
    cmDagger8 (cKron3 A B C) = cKron3 (cmDagger2 A) (cmDagger2 B) (cmDagger2 C) := by
  funext i j; apply cpx_ext_eq <;> (simp <;> grind)

/-- Real-to-complex embedding of an 8x8 matrix. -/
@[simp] def cOfRealMat (M : Mat 8 F) : CMat 8 F :=
  fun i j => cOfReal (M i j)

theorem cOfRealMat_mul (A B : Mat 8 F) :
    cmMul8 (cOfRealMat A) (cOfRealMat B) = cOfRealMat (mMul8 A B) := by
  funext i j; apply cpx_ext_eq <;> (simp [cOfRealMat, mMul8, cmMul8, sum8, cSum8] <;> grind)

theorem cOfRealMat_scale (r : F) (A : Mat 8 F) :
    cmScale8 r (cOfRealMat A) = cOfRealMat (mScale r A) := by
  funext i j; apply cpx_ext_eq <;> (simp [cOfRealMat, mScale, cmScale8] <;> grind)

theorem cOfRealMat_tr (A : Mat 8 F) :
    cmTr8 (cOfRealMat A) = cOfReal (mTr8 A) := by
  apply cpx_ext_eq <;> (simp [cOfRealMat, mTr8, cmTr8, sum8, cSum8] <;> grind)

theorem cOfRealMat_ptMask (m : Fin 8) (A : Mat 8 F) :
    cmPtMask m (cOfRealMat A) = cOfRealMat (ptMask m A) := rfl

theorem cOfRealMat_dagger_of_symm (A : Mat 8 F) (hS : mTrans A = A) :
    cmDagger8 (cOfRealMat A) = cOfRealMat A := by
  funext i j
  have hij := congrFun (congrFun hS i) j
  simp only [mTrans] at hij
  apply cpx_ext_eq <;> simp [cOfRealMat, cmDagger8, hij]

/-! ### 2. BlochBall, ProdState, ConvexMixture, and IsSeparable -/

/-- A single-qubit Bloch vector (z, x, y) in the closed unit ball. -/
structure BlochBall (F : Type u) [OrderedField F] where
  z : F
  x : F
  y : F
  norm_le : z ^ 2 + x ^ 2 + y ^ 2 ≤ 1

/-- A 3-qubit product state specified by three single-qubit Bloch vectors. -/
structure ProdState (F : Type u) [OrderedField F] where
  a : BlochBall F
  b : BlochBall F
  c : BlochBall F

/-- Density matrix of a 3-qubit product state in CMat 8 F. -/
@[simp] def ProdState.toMat (p : ProdState F) : CMat 8 F :=
  prodRhoComplex p.a.z p.a.x p.a.y p.b.z p.b.x p.b.y p.c.z p.c.x p.c.y

/-- Sum of weights in a finite weighted list of product states. -/
@[simp] def sumWeights : List (F × ProdState F) → F
  | [] => 0
  | (w, _) :: rest => w + sumWeights rest

/-- Matrix evaluation of a finite weighted list of product states. -/
@[simp] def evalWeightedList : List (F × ProdState F) → CMat 8 F
  | [] => fun _ _ => cZero
  | (w, p) :: rest => cmAdd8 (cmScale8 w p.toMat) (evalWeightedList rest)

/-- A finite convex mixture of 3-qubit product states (nonnegative weights summing to 1). -/
structure ConvexMixture (F : Type u) [OrderedField F] where
  terms : List (F × ProdState F)
  weights_nonneg : ∀ entry ∈ terms, (0 : F) ≤ entry.1
  sum_weights_eq_one : sumWeights terms = 1

/-- Density matrix evaluated from a ConvexMixture. -/
@[simp] def ConvexMixture.eval (mix : ConvexMixture F) : CMat 8 F :=
  evalWeightedList mix.terms

/-- Full 3-qubit separability: existence of a finite convex mixture of product states. -/
def IsSeparable (rho : CMat 8 F) : Prop :=
  ∃ mix : ConvexMixture F, mix.eval = rho

/-! ### 3. Hermitian, Quadratic Form, PSD (Spectral-Free), and PPT -/

/-- Hermiticity of an 8x8 complex matrix. -/
def IsHermitian (M : CMat 8 F) : Prop :=
  cmDagger8 M = M

/-- Quadratic form v^dagger M v for an 8x8 complex matrix M and vector v : Fin 8 -> Complex F. -/
@[simp] def quadForm (M : CMat 8 F) (v : Fin 8 → Complex F) : Complex F :=
  cSum8 (fun i => cMul (cConj (v i)) (cSum8 (fun j => cMul (M i j) (v j))))

/-- Positive semidefiniteness via Hermitian + nonnegative real quadratic form on all vectors. -/
def IsPSD (M : CMat 8 F) : Prop :=
  IsHermitian M ∧ ∀ v : Fin 8 → Complex F, (0 : F) ≤ (quadForm M v).re ∧ (quadForm M v).im = 0

/-- Spectral-free PSD certificate for any Hermitian scaled rank-4 projector (4 * M^2 = M):
    proves v^dagger M v = 4 * sum_k |(M v)_k|^2 >= 0 with zero imaginary part! -/
theorem hermitian_scaled_projector_isPSD (M : CMat 8 F)
    (hH : IsHermitian M) (hP : cmScale8 (4 : F) (cmMul8 M M) = M) :
    IsPSD M := by
  refine ⟨hH, fun v => ?_⟩
  let u : Fin 8 → Complex F := fun k => cSum8 (fun j => cMul (M k j) (v j))
  have hMij : ∀ i j, M i j = cScale (4 : F) (cSum8 (fun k => cMul (M i k) (M k j))) := fun i j =>
    (congrFun (congrFun hP i) j).symm
  have hHerm : ∀ i k, M i k = cConj (M k i) := fun i k =>
    (congrFun (congrFun hH i) k).symm
  have hquad : quadForm M v = cScale (4 : F) (cSum8 (fun k => cMul (cConj (u k)) (u k))) := by
    dsimp only [quadForm]
    have hstep1 : (fun i => cMul (cConj (v i)) (cSum8 (fun j => cMul (M i j) (v j)))) =
        (fun i => cScale (4 : F) (cSum8 (fun k => cMul (cMul (cConj (v i)) (M i k)) (u k)))) := by
      funext i
      have hinner : cSum8 (fun j => cMul (M i j) (v j)) =
          cScale (4 : F) (cSum8 (fun k => cMul (M i k) (u k))) := by
        calc cSum8 (fun j => cMul (M i j) (v j))
            = cSum8 (fun j => cScale (4 : F) (cMul (cSum8 (fun k => cMul (M i k) (M k j))) (v j))) := by
                congr 1; funext j; rw [hMij i j, cMul_scale_left]
          _ = cScale (4 : F) (cSum8 (fun j => cMul (cSum8 (fun k => cMul (M i k) (M k j))) (v j))) :=
                cSum8_scale _ _
          _ = cScale (4 : F) (cSum8 (fun j => cSum8 (fun k => cMul (M i k) (cMul (M k j) (v j))))) := by
                congr 1; congr 1; funext j
                rw [← cSum8_mul_right]
                congr 1; funext k; exact cMul_assoc _ _ _
          _ = cScale (4 : F) (cSum8 (fun k => cSum8 (fun j => cMul (M i k) (cMul (M k j) (v j))))) := by
                rw [cSum8_swap]
          _ = cScale (4 : F) (cSum8 (fun k => cMul (M i k) (u k))) := by
                congr 1; congr 1; funext k; exact cSum8_mul_left _ _
      rw [hinner, cMul_scale_right, ← cSum8_mul_left]
      congr 1; congr 1; funext k; exact (cMul_assoc _ _ _).symm
    rw [hstep1, cSum8_scale, cSum8_swap]
    congr 1; congr 1; funext k
    rw [cSum8_mul_right]
    congr 1
    calc cSum8 (fun i => cMul (cConj (v i)) (M i k))
        = cSum8 (fun i => cConj (cMul (M k i) (v i))) := by
            congr 1; funext i; rw [hHerm i k, cConj_mul, cMul_comm]
      _ = cConj (u k) := (cSum8_conj _).symm
  rw [hquad]
  have hsum : (0 : F) ≤ (cSum8 (fun k => cMul (cConj (u k)) (u k))).re ∧
              (cSum8 (fun k => cMul (cConj (u k)) (u k))).im = 0 := by
    apply cSum8_nonneg_real
    intro k
    rw [cMul_conj_self]
    have h1 := sq_nonneg (u k).re
    have h2 := sq_nonneg (u k).im
    exact ⟨by simp only [cOfReal]; grind, rfl⟩
  simp only [cScale]
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  exact ⟨mul_nonneg_of_nonneg (by grind : (0 : F) ≤ 4) hsum.1, by rw [hsum.2]; grind⟩

omit [OrderedField F] in
theorem cmPtMask_zero (M : CMat 8 F) : cmPtMask 0 M = M := by
  funext i j
  dsimp only [cmPtMask]
  have h0 : (0 : Fin 8).val = 0 := rfl
  have h1 : (i.val ^^^ j.val) &&& 0 = 0 := Nat.and_zero _
  have h2 : i.val ^^^ 0 = i.val := Nat.xor_zero _
  have h3 : j.val ^^^ 0 = j.val := Nat.xor_zero _
  have hi : ⟨(i.val ^^^ ((i.val ^^^ j.val) &&& (0 : Fin 8).val)) % 8, Nat.mod_lt _ (by decide)⟩ = i := by
    apply Fin.ext; dsimp only; rw [h0, h1, h2, Nat.mod_eq_of_lt i.isLt]
  have hj : ⟨(j.val ^^^ ((i.val ^^^ j.val) &&& (0 : Fin 8).val)) % 8, Nat.mod_lt _ (by decide)⟩ = j := by
    apply Fin.ext; dsimp only; rw [h0, h1, h3, Nat.mod_eq_of_lt j.isLt]
  rw [hi, hj]

theorem cmPtMask_hermitian (m : Fin 8) (M : CMat 8 F) (hH : IsHermitian M) :
    IsHermitian (cmPtMask m M) := by
  funext i j
  dsimp only [cmDagger8, cmPtMask]
  have hcomm : j.val ^^^ i.val = i.val ^^^ j.val := Nat.xor_comm j.val i.val
  have hHerm := congrFun (congrFun hH
    ⟨(i.val ^^^ ((i.val ^^^ j.val) &&& m.val)) % 8, Nat.mod_lt _ (by decide)⟩)
    ⟨(j.val ^^^ ((i.val ^^^ j.val) &&& m.val)) % 8, Nat.mod_lt _ (by decide)⟩
  simp only [cmDagger8] at hHerm
  simpa only [hcomm] using hHerm

/-- Positive Partial Transpose across all three single-qubit cuts (A = mask 4, B = mask 2, C = mask 1). -/
def IsPPT (rho : CMat 8 F) : Prop :=
  IsPSD rho ∧ IsPSD (cmPtMask 4 rho) ∧ IsPSD (cmPtMask 2 rho) ∧ IsPSD (cmPtMask 1 rho)

/-- Any Hermitian matrix whose 8 partial transposes are scaled rank-4 projectors is PPT. -/
theorem isPPT_of_hermitian_all_pt_projector (rho : CMat 8 F)
    (hH : IsHermitian rho)
    (hP : ∀ m : Fin 8, let M := cmPtMask m rho; cmScale8 (4 : F) (cmMul8 M M) = M) :
    IsPPT rho := by
  have h0 := hP 0
  rw [cmPtMask_zero] at h0
  exact ⟨hermitian_scaled_projector_isPSD rho hH h0,
         hermitian_scaled_projector_isPSD _ (cmPtMask_hermitian 4 rho hH) (hP 4),
         hermitian_scaled_projector_isPSD _ (cmPtMask_hermitian 2 rho hH) (hP 2),
         hermitian_scaled_projector_isPSD _ (cmPtMask_hermitian 1 rho hH) (hP 1)⟩

/-! ### 4. One-Body Partial Traces and Local Maximally Mixed (IsLMM) -/

/-- Partial trace over qubits B and C (returns reduced density matrix on A). -/
@[simp] def trBC (rho : CMat 8 F) : CMat 2 F :=
  fun i j =>
    cSum2 (fun b => cSum2 (fun c =>
      rho ⟨4 * i.val + 2 * b.val + c.val, by omega⟩
          ⟨4 * j.val + 2 * b.val + c.val, by omega⟩))

/-- Partial trace over qubits A and C (returns reduced density matrix on B). -/
@[simp] def trAC (rho : CMat 8 F) : CMat 2 F :=
  fun i j =>
    cSum2 (fun a => cSum2 (fun c =>
      rho ⟨4 * a.val + 2 * i.val + c.val, by omega⟩
          ⟨4 * a.val + 2 * j.val + c.val, by omega⟩))

/-- Partial trace over qubits A and B (returns reduced density matrix on C). -/
@[simp] def trAB (rho : CMat 8 F) : CMat 2 F :=
  fun i j =>
    cSum2 (fun a => cSum2 (fun b =>
      rho ⟨4 * a.val + 2 * b.val + i.val, by omega⟩
          ⟨4 * a.val + 2 * b.val + j.val, by omega⟩))

/-- Maximally mixed single-qubit state I_2 / 2. -/
@[simp] def cmId2Half : CMat 2 F :=
  fun i j => cScale ((1 : F) / 2) (cpI i j)

/-- Locally maximally mixed (LMM): all three one-body marginals equal I_2 / 2. -/
def IsLMM (rho : CMat 8 F) : Prop :=
  trBC rho = cmId2Half ∧ trAC rho = cmId2Half ∧ trAB rho = cmId2Half

theorem trBC_add (A B : CMat 8 F) :
    trBC (cmAdd8 A B) = fun i j => cAdd (trBC A i j) (trBC B i j) := by
  funext i j; apply cpx_ext_eq <;> (simp <;> grind)

theorem trBC_scale (r : F) (A : CMat 8 F) :
    trBC (cmScale8 r A) = fun i j => cScale r (trBC A i j) := by
  funext i j; apply cpx_ext_eq <;> (simp <;> grind)

theorem trAC_add (A B : CMat 8 F) :
    trAC (cmAdd8 A B) = fun i j => cAdd (trAC A i j) (trAC B i j) := by
  funext i j; apply cpx_ext_eq <;> (simp <;> grind)

theorem trAC_scale (r : F) (A : CMat 8 F) :
    trAC (cmScale8 r A) = fun i j => cScale r (trAC A i j) := by
  funext i j; apply cpx_ext_eq <;> (simp <;> grind)

theorem trAB_add (A B : CMat 8 F) :
    trAB (cmAdd8 A B) = fun i j => cAdd (trAB A i j) (trAB B i j) := by
  funext i j; apply cpx_ext_eq <;> (simp <;> grind)

theorem trAB_scale (r : F) (A : CMat 8 F) :
    trAB (cmScale8 r A) = fun i j => cScale r (trAB A i j) := by
  funext i j; apply cpx_ext_eq <;> (simp <;> grind)

theorem trBC_cKron3 (A B C : CMat 2 F) :
    trBC (cKron3 A B C) = fun i j => cMul (A i j) (cMul (cmTr2 B) (cmTr2 C)) := by
  funext i j; revert i j
  refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (apply cpx_ext_eq <;> (simp <;> grind))

theorem trAC_cKron3 (A B C : CMat 2 F) :
    trAC (cKron3 A B C) = fun i j => cMul (cmTr2 A) (cMul (B i j) (cmTr2 C)) := by
  funext i j; revert i j
  refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (apply cpx_ext_eq <;> (simp <;> grind))

theorem trAB_cKron3 (A B C : CMat 2 F) :
    trAB (cKron3 A B C) = fun i j => cMul (cmTr2 A) (cMul (cmTr2 B) (C i j)) := by
  funext i j; revert i j
  refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (apply cpx_ext_eq <;> (simp <;> grind))

/-! ### 5. Finite-Mixture Trace Linearity, Weighted Sums, & Witness Theorem -/

/-- Weighted trace sum over a finite list of product states. -/
@[simp] def weightedTraceSum (W : CMat 8 F) : List (F × ProdState F) → Complex F
  | [] => cZero
  | (w, p) :: rest => cAdd (cScale w (cmTr8 (cmMul8 W p.toMat))) (weightedTraceSum W rest)

/-- Weighted real-valued functional sum over a finite list of product states. -/
@[simp] def weightedRealSum (f : ProdState F → F) : List (F × ProdState F) → F
  | [] => 0
  | (w, p) :: rest => w * f p + weightedRealSum f rest

theorem evalWeightedList_tr_mul (W : CMat 8 F) (terms : List (F × ProdState F)) :
    cmTr8 (cmMul8 W (evalWeightedList terms)) = weightedTraceSum W terms := by
  induction terms with
  | nil =>
    simp only [evalWeightedList, weightedTraceSum, cmMul8_zero_right, cmTr8_zero]
  | cons hd tl ih =>
    rcases hd with ⟨w, p⟩
    simp only [evalWeightedList, weightedTraceSum, cmMul8_add_right, cmMul8_scale_right,
               cmTr8_add, cmTr8_scale, ih]

/-- Finite-mixture trace linearity for any observable/witness W. -/
theorem convexMixture_tr_eval (W : CMat 8 F) (mix : ConvexMixture F) :
    cmTr8 (cmMul8 W mix.eval) = weightedTraceSum W mix.terms :=
  evalWeightedList_tr_mul W mix.terms

theorem weightedTraceSum_re_eq_realSum (W : CMat 8 F) (terms : List (F × ProdState F)) :
    (weightedTraceSum W terms).re =
      weightedRealSum (fun p => (cmTr8 (cmMul8 W p.toMat)).re) terms := by
  induction terms with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨w, p⟩
    simp only [weightedTraceSum, weightedRealSum, cAdd, cScale, ih]

theorem sumWeights_nonneg (terms : List (F × ProdState F))
    (hnn : ∀ entry ∈ terms, (0 : F) ≤ entry.1) :
    (0 : F) ≤ sumWeights terms := by
  induction terms with
  | nil => exact Std.IsPreorder.le_refl 0
  | cons hd tl ih =>
    rcases hd with ⟨w, p⟩
    have hw : (0 : F) ≤ w := hnn (w, p) (by simp)
    have htl : (0 : F) ≤ sumWeights tl := ih (fun e he => hnn e (by simp [he]))
    simp only [sumWeights]; grind

theorem weightedRealSum_nonneg (f : ProdState F → F) (terms : List (F × ProdState F))
    (hnn : ∀ entry ∈ terms, (0 : F) ≤ entry.1)
    (hf : ∀ entry ∈ terms, (0 : F) ≤ f entry.2) :
    (0 : F) ≤ weightedRealSum f terms := by
  induction terms with
  | nil => exact Std.IsPreorder.le_refl 0
  | cons hd tl ih =>
    rcases hd with ⟨w, p⟩
    have hw : (0 : F) ≤ w := hnn (w, p) (by simp)
    have hfp : (0 : F) ≤ f p := hf (w, p) (by simp)
    have htl := ih (fun e he => hnn e (by simp [he])) (fun e he => hf e (by simp [he]))
    have hmul := mul_nonneg_of_nonneg hw hfp
    simp only [weightedRealSum]; grind

theorem weightedRealSum_le (f g : ProdState F → F) (terms : List (F × ProdState F))
    (hnn : ∀ entry ∈ terms, (0 : F) ≤ entry.1)
    (hle : ∀ entry ∈ terms, f entry.2 ≤ g entry.2) :
    weightedRealSum f terms ≤ weightedRealSum g terms := by
  induction terms with
  | nil => exact Std.IsPreorder.le_refl 0
  | cons hd tl ih =>
    rcases hd with ⟨w, p⟩
    have hw : (0 : F) ≤ w := hnn (w, p) (by simp)
    have hfg : f p ≤ g p := hle (w, p) (by simp)
    have htl := ih (fun e he => hnn e (by simp [he])) (fun e he => hle e (by simp [he]))
    have hmul := mul_le_mul_of_nonneg_left hfg hw
    simp only [weightedRealSum]; grind

theorem weightedRealSum_add (f g : ProdState F → F) (terms : List (F × ProdState F)) :
    weightedRealSum (fun p => f p + g p) terms =
      weightedRealSum f terms + weightedRealSum g terms := by
  induction terms with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨w, p⟩
    simp only [weightedRealSum, ih]; grind

theorem weightedRealSum_const (c : F) (terms : List (F × ProdState F)) :
    weightedRealSum (fun _ => c) terms = c * sumWeights terms := by
  induction terms with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨w, p⟩
    simp only [weightedRealSum, sumWeights, ih]; grind

theorem weightedRealSum_scale (c : F) (f : ProdState F → F) (terms : List (F × ProdState F)) :
    weightedRealSum (fun p => c * f p) terms = c * weightedRealSum f terms := by
  induction terms with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨w, p⟩
    simp only [weightedRealSum, ih]; grind

theorem weightedRealSum_eq_zero_of_sumWeights_zero (f : ProdState F → F)
    (terms : List (F × ProdState F))
    (hnn : ∀ entry ∈ terms, (0 : F) ≤ entry.1)
    (hzero : sumWeights terms = 0) :
    weightedRealSum f terms = 0 := by
  induction terms with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨w, p⟩
    have hw : (0 : F) ≤ w := hnn (w, p) (by simp)
    have htl_nn : ∀ e ∈ tl, (0 : F) ≤ e.1 := fun e he => hnn e (by simp [he])
    have hS_nn : (0 : F) ≤ sumWeights tl := sumWeights_nonneg tl htl_nn
    simp only [sumWeights] at hzero
    have hw0 : w = 0 := by grind
    have hS0 : sumWeights tl = 0 := by grind
    simp only [weightedRealSum, hw0, of_zero_mul, of_zero_add]
    exact ih htl_nn hS0

/-- Finite-mixture Cauchy-Schwarz / Jensen inequality without square roots:
    (sum w_i f_i)^2 <= (sum w_i) * (sum w_i f_i^2). -/
theorem weightedRealSum_sq_le (f : ProdState F → F) (terms : List (F × ProdState F))
    (hnn : ∀ entry ∈ terms, (0 : F) ≤ entry.1) :
    (weightedRealSum f terms) ^ 2 ≤ sumWeights terms * weightedRealSum (fun p => (f p) ^ 2) terms := by
  induction terms with
  | nil => simp; grind
  | cons hd tl ih =>
    rcases hd with ⟨w, p⟩
    have hw : (0 : F) ≤ w := hnn (w, p) (by simp)
    have htl_nn : ∀ e ∈ tl, (0 : F) ≤ e.1 := fun e he => hnn e (by simp [he])
    have hih := ih htl_nn
    have hS_nn : (0 : F) ≤ sumWeights tl := sumWeights_nonneg tl htl_nn
    simp only [weightedRealSum, sumWeights]
    by_cases hS0 : sumWeights tl = 0
    · have hA0 := weightedRealSum_eq_zero_of_sumWeights_zero f tl htl_nn hS0
      have hB0 := weightedRealSum_eq_zero_of_sumWeights_zero (fun q => (f q) ^ 2) tl htl_nn hS0
      rw [hS0, hA0, hB0]; grind
    · have hSpos : (0 : F) < sumWeights tl := by grind
      let S := sumWeights tl
      let A := weightedRealSum f tl
      let B := weightedRealSum (fun q => (f q) ^ 2) tl
      let x := f p
      have hih' : A ^ 2 ≤ S * B := hih
      have hprod : (0 : F) ≤ S * (B + S * x ^ 2 - 2 * x * A) := by
        have hsq := sq_nonneg (S * x - A)
        have hid : S * (B + S * x ^ 2 - 2 * x * A) = (S * x - A) ^ 2 + (S * B - A ^ 2) := by grind
        grind
      have hbracket : (0 : F) ≤ B + S * x ^ 2 - 2 * x * A := by
        have hinv := inv_pos_of_pos hSpos
        have hm := mul_nonneg_of_nonneg (by grind : (0 : F) ≤ S⁻¹) hprod
        have hne : S ≠ 0 := by grind
        have hcancel : S⁻¹ * (S * (B + S * x ^ 2 - 2 * x * A)) = B + S * x ^ 2 - 2 * x * A := by
          have : S⁻¹ * (S * (B + S * x ^ 2 - 2 * x * A)) = (S⁻¹ * S) * (B + S * x ^ 2 - 2 * x * A) := by grind
          rw [this, Lean.Grind.CommRing.mul_comm S⁻¹ S, Lean.Grind.Field.mul_inv_cancel hne, of_one_mul]
        rw [hcancel] at hm
        exact hm
      have hterm1 := mul_nonneg_of_nonneg hw hbracket
      have hid : (w + S) * (w * x ^ 2 + B) - (w * x + A) ^ 2 =
          w * (B + S * x ^ 2 - 2 * x * A) + (S * B - A ^ 2) := by grind
      grind

/-- Strict positivity helper: if weightedRealSum f terms < weightedRealSum g terms
    with all weights nonnegative, then some positive-weight entry has f < g. -/
theorem exists_pos_lt_of_weightedRealSum_lt (f g : ProdState F → F)
    (terms : List (F × ProdState F))
    (hnn : ∀ entry ∈ terms, (0 : F) ≤ entry.1)
    (hlt : weightedRealSum f terms < weightedRealSum g terms) :
    ∃ entry ∈ terms, (0 : F) < entry.1 ∧ f entry.2 < g entry.2 := by
  induction terms with
  | nil => simp only [weightedRealSum] at hlt; grind
  | cons hd tl ih =>
    rcases hd with ⟨w, p⟩
    have hw : (0 : F) ≤ w := hnn (w, p) (by simp)
    have htl_nn : ∀ e ∈ tl, (0 : F) ≤ e.1 := fun e he => hnn e (by simp [he])
    simp only [weightedRealSum] at hlt
    by_cases hfp : f p < g p
    · by_cases hw0 : w = 0
      · rw [hw0, of_zero_mul, of_zero_mul, of_zero_add, of_zero_add] at hlt
        rcases ih htl_nn hlt with ⟨e, he, hwe, hfe⟩
        exact ⟨e, by simp [he], hwe, hfe⟩
      · exact ⟨(w, p), by simp, by grind, hfp⟩
    · have hle_hd : g p ≤ f p := by grind
      have hmul : w * g p ≤ w * f p := mul_le_mul_of_nonneg_left hle_hd hw
      have htl_lt : weightedRealSum f tl < weightedRealSum g tl := by grind
      rcases ih htl_nn htl_lt with ⟨e, he, hwe, hfe⟩
      exact ⟨e, by simp [he], hwe, hfe⟩

/-- Fundamental Entanglement Witness Theorem:
    if Re(Tr(W * p)) >= 0 on ALL 3-qubit product states p and Re(Tr(W * rho)) < 0,
    then rho is NOT separable! -/
theorem witness_not_separable (W rho : CMat 8 F)
    (hprod : ∀ p : ProdState F, (0 : F) ≤ (cmTr8 (cmMul8 W p.toMat)).re)
    (hneg : (cmTr8 (cmMul8 W rho)).re < 0) :
    ¬ IsSeparable rho := by
  intro ⟨mix, hmix⟩
  have hev := convexMixture_tr_eval W mix
  rw [hmix] at hev
  have hre : (cmTr8 (cmMul8 W rho)).re =
      weightedRealSum (fun p => (cmTr8 (cmMul8 W p.toMat)).re) mix.terms := by
    rw [hev, weightedTraceSum_re_eq_realSum]
  have hnn : (0 : F) ≤ weightedRealSum (fun p => (cmTr8 (cmMul8 W p.toMat)).re) mix.terms :=
    weightedRealSum_nonneg _ mix.terms mix.weights_nonneg (fun e _ => hprod e.2)
  rw [hre] at hneg
  grind

/-! ### 6. IsPPT and IsLMM for the 6D Section States -/

/-- Any boundary state in the 6D section (b^2 + |g|^2 = 1 and d^2 + |h|^2 = 1)
    embedded into CMat 8 F is PPT across all single-site cuts! -/
theorem rho6D_isPPT (b d g1 g2 h1 h2 : F)
    (hr1 : b ^ 2 + g1 ^ 2 + g2 ^ 2 = 1)
    (hr2 : d ^ 2 + h1 ^ 2 + h2 ^ 2 = 1) :
    IsPPT (cOfRealMat (rho6D b d g1 g2 h1 h2)) := by
  apply isPPT_of_hermitian_all_pt_projector
  · exact cOfRealMat_dagger_of_symm _ (rho6D_symm b d g1 g2 h1 h2)
  · intro m
    dsimp only
    rw [cOfRealMat_ptMask, rho6D_ptMask, cOfRealMat_mul, cOfRealMat_scale]
    rw [(rho6D_projector_iff b d g1 g2 h1 h2).mpr ⟨hr1, hr2⟩]

/-- Every state in the 6D section embedded into CMat 8 F is locally maximally mixed (IsLMM). -/
theorem rho6D_isLMM (b d g1 g2 h1 h2 : F) :
    IsLMM (cOfRealMat (rho6D b d g1 g2 h1 h2)) := by
  have hdecom : cOfRealMat (rho6D b d g1 g2 h1 h2) =
      cmScale8 ((1 : F) / 8)
        (cmAdd8 (cKron3 cpI cpI cpI)
          (cmScale8 ((1 : F) / 2)
            (cmAdd8
              (cmAdd8 (cmScale8 b (cmAdd8 (cKron3 cpI cpX cpZ) (cmScale8 (-1 : F) (cKron3 cpI cpZ cpX))))
                      (cmScale8 d (cmAdd8 (cKron3 cpI cpX cpZ) (cKron3 cpI cpZ cpX))))
              (cmAdd8
                (cmAdd8 (cmScale8 g1 (cmAdd8 (cKron3 cpZ cpZ cpZ) (cKron3 cpZ cpX cpX)))
                        (cmScale8 g2 (cmAdd8 (cKron3 cpX cpZ cpZ) (cKron3 cpX cpX cpX))))
                (cmAdd8 (cmScale8 h1 (cmAdd8 (cKron3 cpZ cpZ cpZ) (cmScale8 (-1 : F) (cKron3 cpZ cpX cpX))))
                        (cmScale8 h2 (cmAdd8 (cKron3 cpX cpZ cpZ) (cmScale8 (-1 : F) (cKron3 cpX cpX cpX))))))))) := by
    funext i j
    revert i j
    refine fin8_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin8_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (apply cpx_ext_eq <;> (simp [cOfRealMat, rho6D, dev6D, matV, matD, matU, matL,
        matXZ, matZX, matZZ, matXX, pAxis, kron12, kron2, cKron3, cKron2] <;> grind))
  rw [hdecom]
  refine ⟨?_, ?_, ?_⟩
  · simp only [trBC_scale, trBC_add, trBC_cKron3,
               cmTr2_cpI_pub, cmTr2_cpX_pub, cmTr2_cpZ_pub]
    funext i j; revert i j
    refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (apply cpx_ext_eq <;> (simp <;> grind))
  · simp only [trAC_scale, trAC_add, trAC_cKron3,
               cmTr2_cpI_pub, cmTr2_cpX_pub, cmTr2_cpZ_pub]
    funext i j; revert i j
    refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (apply cpx_ext_eq <;> (simp <;> grind))
  · simp only [trAB_scale, trAB_add, trAB_cKron3,
               cmTr2_cpI_pub, cmTr2_cpX_pub, cmTr2_cpZ_pub]
    funext i j; revert i j
    refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (apply cpx_ext_eq <;> (simp <;> grind))

end Separability

end Rank4PPT
