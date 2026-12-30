/-
  CertifiedInstances.lean
  Kernel-checked (zero sorry, zero native_decide) concrete certificates:
  1. Shifts UPB: all 6 pairs orthogonal + all 81 blocking assignments unextendible
  2. Concrete Type I Crossing (4, 0, 1, 1): b = 8/17, d = 0, g = (15/17, 0), h = (0, 1),
     exact rank-4 projector, all 8 PT masks, Q = 8/289 > 0, t^2 = 17/32 (< (1 - 0.2635)^2)
  3. Concrete Type II (2, 2, 1)/3: exact rank-4 PPT projector across all 8 PT masks,
     Q = 0, exact threshold t = 3/5 (lambda_* = 2/5) via BOTH primal 12-product
     decomposition AND dual entanglement witness!
-/

import Rank4PPT.ClassificationLMM

namespace Rank4PPT

/-! ### 1. Shifts UPB (Kernel-Checked Unextendibility over All 81 Assignments) -/

abbrev Vec2Z := Int × Int
abbrev Ray3Z := Vec2Z × Vec2Z × Vec2Z

def vec2Dot (u v : Vec2Z) : Int := u.1 * v.1 + u.2 * v.2
def vec2Det (u v : Vec2Z) : Int := u.1 * v.2 - u.2 * v.1

def shiftsRay : Fin 4 → Ray3Z
  | ⟨0, _⟩ => ((1, 0), (0, 1), (1, 1))
  | ⟨1, _⟩ => ((0, 1), (1, 1), (1, 0))
  | ⟨2, _⟩ => ((1, 1), (1, 0), (0, 1))
  | ⟨3, _⟩ => ((1, -1), (1, -1), (1, -1))

def rayAt (r : Ray3Z) : Fin 3 → Vec2Z
  | ⟨0, _⟩ => r.1
  | ⟨1, _⟩ => r.2.1
  | ⟨2, _⟩ => r.2.2

def raysOrthogonal (r1 r2 : Ray3Z) : Bool :=
  vec2Dot r1.1 r2.1 == 0 || vec2Dot r1.2.1 r2.2.1 == 0 || vec2Dot r1.2.2 r2.2.2 == 0

/-- Every local 2-vector in the 4 Shifts rays is nonzero. -/
theorem shifts_all_nonzero :
    let idxs4 : List (Fin 4) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
    let idxs3 : List (Fin 3) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
    idxs4.all (fun i => idxs3.all (fun k =>
      let v := rayAt (shiftsRay i) k
      decide (0 < vec2Dot v v))) = true := by
  decide

/-- All 6 unordered pairs of Shifts rays are mutually orthogonal. -/
theorem shifts_all_six_pairs_orthogonal :
    let pairs : List (Fin 4 × Fin 4) :=
      [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩),
       (⟨0, by decide⟩, ⟨3, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩),
       (⟨1, by decide⟩, ⟨3, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩)]
    pairs.all (fun p => raysOrthogonal (shiftsRay p.1) (shiftsRay p.2)) = true := by
  decide

/-- A blocking assignment (c0, c1, c2, c3) in Fin 3 ^ 4 assigns each of the 4 Shifts rays
    to a qubit site where a candidate orthogonal product state would be orthogonal to it.
    An assignment is blocked iff some qubit site k receives two linearly independent rays
    (det != 0), which span C^2 and force the local vector on site k to be zero. -/
def assignmentBlocked (c0 c1 c2 c3 : Fin 3) : Bool :=
  let assign : Fin 4 → Fin 3
    | ⟨0, _⟩ => c0 | ⟨1, _⟩ => c1 | ⟨2, _⟩ => c2 | ⟨3, _⟩ => c3
  let sites : List (Fin 3) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
  let idxs4 : List (Fin 4) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
  sites.any (fun k =>
    idxs4.any (fun i =>
      idxs4.any (fun j =>
        assign i == k && assign j == k &&
        vec2Det (rayAt (shiftsRay i) k) (rayAt (shiftsRay j) k) != 0)))

/-- All 81 = 3^4 blocking assignments for the Shifts UPB are blocked (kernel-checked!). -/
theorem shifts_all_81_unextendible :
    let sites : List (Fin 3) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
    sites.all (fun c0 => sites.all (fun c1 => sites.all (fun c2 => sites.all (fun c3 =>
      assignmentBlocked c0 c1 c2 c3)))) = true := by
  decide

/-! ### 2. Concrete Type I Crossing (4, 0, 1, 1) over Exact Rat -/

abbrev crossingB : Rat := (8 : Rat) / 17
abbrev crossingD : Rat := (0 : Rat)
abbrev crossingG1 : Rat := (15 : Rat) / 17
abbrev crossingG2 : Rat := (0 : Rat)
abbrev crossingH1 : Rat := (0 : Rat)
abbrev crossingH2 : Rat := (1 : Rat)

abbrev crossingRho : Mat 8 Rat :=
  rho6D crossingB crossingD crossingG1 crossingG2 crossingH1 crossingH2

theorem crossing_radii_unit :
    crossingB ^ 2 + crossingG1 ^ 2 + crossingG2 ^ 2 = 1 ∧
    crossingD ^ 2 + crossingH1 ^ 2 + crossingH2 ^ 2 = 1 := by
  constructor <;> grind

theorem crossing_trace : mTr8 crossingRho = 1 :=
  rho6D_trace crossingB crossingD crossingG1 crossingG2 crossingH1 crossingH2

theorem crossing_projector :
    mScale (4 : Rat) (mMul8 crossingRho crossingRho) = crossingRho :=
  (rho6D_projector_iff crossingB crossingD crossingG1 crossingG2 crossingH1 crossingH2).mpr
    crossing_radii_unit

theorem crossing_pt_all_masks (m : Fin 8) :
    ptMask m crossingRho = crossingRho :=
  rho6D_ptMask m crossingB crossingD crossingG1 crossingG2 crossingH1 crossingH2

/-- Exact Type I Lorentz invariant Q = 8 / 289 > 0. -/
theorem crossing_lorentzQ :
    lorentzQ crossingRho = (8 : Rat) / 289 ∧ (0 : Rat) < lorentzQ crossingRho := by
  have hQ := rho6D_lorentzQ_boundary crossingB crossingD crossingG1 crossingG2 crossingH1 crossingH2
    crossing_radii_unit.1 crossing_radii_unit.2
  have hval2 : (crossingB ^ 2 + crossingD ^ 2) / 8 = (8 : Rat) / 289 := by grind
  rw [hval2] at hQ
  exact ⟨hQ, by rw [hQ]; grind⟩

/-- Exact visibility threshold t^2 = 17/32 for (4, 0, 1, 1), strictly crossing 0.2635
    since 17/32 < (1 - 2635/10000)^2 = (7365/10000)^2. -/
theorem crossing_threshold_exact :
    ((17 : Rat) / 32) * (1 + fAbs (crossingG1 * crossingH2 - crossingG2 * crossingH1)) = 1 ∧
    (17 : Rat) / 32 < (1 - (2635 : Rat) / 10000) ^ 2 := by
  have hdet : fAbs (crossingG1 * crossingH2 - crossingG2 * crossingH1) = (15 : Rat) / 17 := by
    rw [fAbs_of_nonneg (by grind : (0 : Rat) ≤ crossingG1 * crossingH2 - crossingG2 * crossingH1)]
    grind
  rw [hdet]
  exact ⟨by grind, by grind⟩

/-- Universal contact certificate for (4, 0, 1, 1) over ANY OrderedField F containing t = sqrt(17/32). -/
theorem crossing_dual_contact_any_field {F : Type u} [OrderedField F] (t : F)
    (ht_sq : t ^ 2 = (17 : F) / 32) :
    let b : F := (8 : F) / 17
    let d : F := 0
    let g1 : F := (15 : F) / 17
    let g2 : F := 0
    let h1 : F := 0
    let h2 : F := 1
    let B0 := t * b
    let D0 := t * d
    let G1 := t * g1
    let G2 := t * g2
    let H1 := t * h1
    let H2 := t * h2
    let l := 1 - B0 ^ 2
    let r0 := 1 - D0 ^ 2
    let j0 := G1 * H1 + G2 * H2
    let Δ := l * r0 - j0 ^ 2
    let a1 := (r0 * G1 - j0 * H1) / Δ
    let a2 := (r0 * G2 - j0 * H2) / Δ
    let b1 := (l * H1 - j0 * G1) / Δ
    let b2 := (l * H2 - j0 * G2) / Δ
    (0 : F) < Δ ∧
    a1 * b1 + a2 * b2 = 0 ∧
    mTr8 (mMul8 (witness6D a1 a2 b1 b2 B0 D0) (rho6D B0 D0 G1 G2 H1 H2)) = 0 ∧
    (0 : F) < mTr8 (mMul8 (witness6D a1 a2 b1 b2 B0 D0) (rho6D 0 0 0 0 0 0)) := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hl : (t * ((15 : F) / 17)) ^ 2 + (t * (0 : F)) ^ 2 < 1 - (t * ((8 : F) / 17)) ^ 2 := by
    have h1 : (t * ((15 : F) / 17)) ^ 2 + (t * (0 : F)) ^ 2 + (t * ((8 : F) / 17)) ^ 2 = t ^ 2 := by grind
    rw [ht_sq] at h1
    grind
  have hr : (t * (0 : F)) ^ 2 + (t * (1 : F)) ^ 2 < 1 - (t * (0 : F)) ^ 2 := by
    have h1 : (t * (0 : F)) ^ 2 + (t * (1 : F)) ^ 2 = t ^ 2 := by grind
    rw [ht_sq] at h1
    grind
  have hsat : (1 - (t * ((8 : F) / 17)) ^ 2) * (1 - (t * (0 : F)) ^ 2) -
              (1 - (t * (0 : F)) ^ 2) * ((t * ((15 : F) / 17)) ^ 2 + (t * (0 : F)) ^ 2) -
              (1 - (t * ((8 : F) / 17)) ^ 2) * ((t * (0 : F)) ^ 2 + (t * (1 : F)) ^ 2) +
              ((t * ((15 : F) / 17)) * (t * (0 : F)) + (t * (0 : F)) * (t * (1 : F))) ^ 2 = 0 := by
    have h1 : (1 - t ^ 2 * ((8 : F) / 17) ^ 2) * (1 - t ^ 2) - t ^ 2 * ((15 : F) / 17) ^ 2 = 0 := by
      rw [ht_sq]; grind
    grind
  exact witness6D_universal_contact _ _ _ _ _ _ hl hr hsat

/-- Crossing state embedded in CMat 8 Rat is PPT and LMM. -/
theorem crossing_isPPT : IsPPT (cOfRealMat crossingRho) :=
  rho6D_isPPT crossingB crossingD crossingG1 crossingG2 crossingH1 crossingH2
    crossing_radii_unit.1 crossing_radii_unit.2

theorem crossing_isLMM : IsLMM (cOfRealMat crossingRho) :=
  rho6D_isLMM crossingB crossingD crossingG1 crossingG2 crossingH1 crossingH2

/-- Pure-Rat crossing witness affine line (ZERO irrational roots!). -/
theorem ratCrossLine (t : Rat) :
    mTr8 (mMul8 (witness6D ((3 : Rat) / 4) 0 0 ((3 : Rat) / 4) ((1 : Rat) / 3) 0)
      (rho6DNoisy t crossingB crossingD crossingG1 crossingG2 crossingH1 crossingH2)) =
      (35 : Rat) / 16 - 3 * t := by
  rw [rho6DNoisy_eq_scaled, witness6D_eval_rho6D]
  grind

/-- Pure-Rat crossing witness negativity at t = 1473/2000 = 1 - 0.2635. -/
theorem ratCrossNeg :
    mTr8 (mMul8 (witness6D ((3 : Rat) / 4) 0 0 ((3 : Rat) / 4) ((1 : Rat) / 3) 0)
      (rho6DNoisy ((1473 : Rat) / 2000) crossingB crossingD crossingG1 crossingG2 crossingH1 crossingH2)) =
      (-11 : Rat) / 500 := by
  rw [ratCrossLine]
  grind

/-- Pure-Rat kernel-checked non-separability of the crossing state at t = 1473/2000 (lambda = 0.2635)
    with ZERO irrational square roots! -/
theorem ratCross_not_separable :
    ¬ IsSeparable (cOfRealMat (rho6DNoisy ((1473 : Rat) / 2000)
      crossingB crossingD crossingG1 crossingG2 crossingH1 crossingH2)) := by
  let W : CMat 8 Rat := cOfRealMat (witness6D ((3 : Rat) / 4) 0 0 ((3 : Rat) / 4) ((1 : Rat) / 3) 0)
  apply witness_not_separable W
  · intro p
    exact (witness6D_nonneg_all_products ((3 : Rat) / 4) 0 0 ((3 : Rat) / 4) ((1 : Rat) / 3) 0
      p.a.z p.a.x p.a.y p.b.z p.b.x p.b.y p.c.z p.c.x p.c.y
      (by grind) p.a.norm_le p.b.norm_le p.c.norm_le).1
  · dsimp only [W]
    rw [cOfRealMat_mul, cOfRealMat_tr, ratCrossNeg]
    simp only [cOfReal]
    grind

/-! ### 3. Concrete Type II (2, 2, 1)/3 over Exact Rat and Complex Rat -/

abbrev typeII221Rho : CMat 8 Rat :=
  octahedronRho ((2 : Rat) / 3) ((2 : Rat) / 3) ((1 : Rat) / 3)

abbrev typeII221 : CMat 8 Rat := typeII221Rho

abbrev typeII221Noisy (t : Rat) : CMat 8 Rat :=
  octahedronRho (t * ((2 : Rat) / 3))
                (t * ((2 : Rat) / 3))
                (t * ((1 : Rat) / 3))

theorem typeII221_unit_sphere :
    ((2 : Rat) / 3) ^ 2 + ((2 : Rat) / 3) ^ 2 + ((1 : Rat) / 3) ^ 2 = 1 := by
  grind

theorem typeII221_trace : cmTr8 typeII221Rho = cOne :=
  octahedronRho_trace ((2 : Rat) / 3) ((2 : Rat) / 3) ((1 : Rat) / 3)

theorem typeII221_hermitian : cmDagger8 typeII221Rho = typeII221Rho :=
  octahedronRho_hermitian ((2 : Rat) / 3) ((2 : Rat) / 3) ((1 : Rat) / 3)

/-- Exact rank-4 PPT projector across all 8 partial-transpose masks. -/
theorem typeII221_all_pt_projector (m : Fin 8) :
    let M := cmPtMask m typeII221Rho
    cmScale8 (4 : Rat) (cmMul8 M M) = M :=
  octahedronRho_all_pt_projector m ((2 : Rat) / 3) ((2 : Rat) / 3) ((1 : Rat) / 3)
    typeII221_unit_sphere

theorem typeII221_isPPT : IsPPT typeII221 :=
  octahedronRho_isPPT ((2 : Rat) / 3) ((2 : Rat) / 3) ((1 : Rat) / 3) typeII221_unit_sphere

theorem typeII221_isLMM : IsLMM typeII221 :=
  octahedronRho_isLMM ((2 : Rat) / 3) ((2 : Rat) / 3) ((1 : Rat) / 3)

/-- Exact two-sided separability threshold for Type II (2, 2, 1)/3 over Rat:
    for all 0 <= t <= 1, IsSeparable (typeII221Noisy t) <-> t <= 3/5. -/
theorem typeII221_exact_threshold :
    ∀ t : Rat, (0 : Rat) ≤ t → t ≤ 1 → (IsSeparable (typeII221Noisy t) ↔ t ≤ (3 : Rat) / 5) := by
  intro t ht0 ht1
  rw [typeII221Noisy, octahedron_separable_iff _ _ _ t ht0 ht1]
  have ha1 : fAbs ((2 : Rat) / 3) = (2 : Rat) / 3 := fAbs_of_nonneg (by grind)
  have ha2 : fAbs ((1 : Rat) / 3) = (1 : Rat) / 3 := fAbs_of_nonneg (by grind)
  rw [ha1, ha2]
  constructor <;> grind

/-- Exact Type II invariant Q = 0. -/
theorem typeII221_lorentzQ_zero : cLorentzQ typeII221Rho = cZero := by
  rw [octahedronRho_lorentzQ]
  have h : (1 - ((2 : Rat) / 3) ^ 2 - ((2 : Rat) / 3) ^ 2 - ((1 : Rat) / 3) ^ 2) / 8 = 0 := by grind
  rw [h]; rfl

/-- Primal 12-product decomposition certificate at exact threshold t = 3/5 (lambda_* = 2/5):
    the 12 pure product states with weights (2/20 x4, 2/20 x4, 1/20 x4) reproduce
    (3/5) * rho + (2/5) * I_8/8 entry-by-entry. -/
theorem typeII221_primal_12product :
    octahedron12Mixture ((2 : Rat) / 5) ((2 : Rat) / 5) ((1 : Rat) / 5) =
      typeII221Noisy ((3 : Rat) / 5) := by
  have h := octahedron_12product_sufficiency ((2 : Rat) / 3) ((2 : Rat) / 3) ((1 : Rat) / 3) ((3 : Rat) / 5) (by grind)
  have h1 : (3 : Rat) / 5 * ((2 : Rat) / 3) = (2 : Rat) / 5 := by grind
  have h2 : (3 : Rat) / 5 * ((1 : Rat) / 3) = (1 : Rat) / 5 := by grind
  simpa [typeII221Noisy, h1, h2] using h

/-- Dual witness certificate for (2, 2, 1)/3 at t = 3/5 (lambda_* = 2/5):
    W = I_8 - XXX - YYY - ZZZ is >= 0 on ALL complex product states,
    has exact zero contact Tr(W * rho_{3/5}) = 0, and Tr(W * rho) = -2/3 < 0. -/
theorem typeII221_dual_certificate (az ax ay bz bx by_ cz cx cy : Rat)
    (ha : az ^ 2 + ax ^ 2 + ay ^ 2 ≤ 1)
    (hb : bz ^ 2 + bx ^ 2 + by_ ^ 2 ≤ 1)
    (hc : cz ^ 2 + cx ^ 2 + cy ^ 2 ≤ 1) :
    let W := octahedronWitness (1 : Rat) 1 1
    let prod := prodRhoComplex az ax ay bz bx by_ cz cx cy
    (0 : Rat) ≤ (cmTr8 (cmMul8 W prod)).re ∧
    (cmTr8 (cmMul8 W prod)).im = 0 ∧
    cmTr8 (cmMul8 W (typeII221Noisy ((3 : Rat) / 5))) = cZero ∧
    cmTr8 (cmMul8 W typeII221Rho) = cOfReal ((-2 : Rat) / 3) := by
  have h1 := octahedron_witness_necessity (1 : Rat) 1 1 ((2 : Rat) / 3) ((2 : Rat) / 3) ((1 : Rat) / 3) ((3 : Rat) / 5)
    az ax ay bz bx by_ cz cx cy (by grind) (by grind) (by grind) ha hb hc
  have h2 := octahedron_witness_necessity (1 : Rat) 1 1 ((2 : Rat) / 3) ((2 : Rat) / 3) ((1 : Rat) / 3) (1 : Rat)
    az ax ay bz bx by_ cz cx cy (by grind) (by grind) (by grind) ha hb hc
  refine ⟨h1.1, h1.2.1, ?_, ?_⟩
  · have hzero : 1 - (3 : Rat) / 5 * (1 * ((2 : Rat) / 3) + 1 * ((2 : Rat) / 3) + 1 * ((1 : Rat) / 3)) = 0 := by grind
    have hc := h1.2.2
    rw [hzero] at hc
    exact hc
  · have hneg : 1 - (1 : Rat) * (1 * ((2 : Rat) / 3) + 1 * ((2 : Rat) / 3) + 1 * ((1 : Rat) / 3)) = (-2 : Rat) / 3 := by grind
    have hr : octahedronRho ((1 : Rat) * ((2 : Rat) / 3)) ((1 : Rat) * ((2 : Rat) / 3)) ((1 : Rat) * ((1 : Rat) / 3)) =
        typeII221Rho := by
      funext i j; simp [typeII221Rho]
    have hc := h2.2.2
    rw [hneg, hr] at hc
    exact hc

end Rank4PPT
