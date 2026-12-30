/-
  SixDimSection.lean
  Complete pure Init-only formalization of the 6-dimensional three-qubit section,
  using structural Kronecker-product and partial-transpose proofs for compact
  kernel terms and fast builds.
-/

import Rank4PPT.PauliAlgebra

namespace Rank4PPT

section SixDim

variable {F : Type u} [OrderedField F]

/-- Real XZ-plane Pauli combination P(a1, a2) = a1 Z + a2 X. -/
@[simp] def pAxis (a1 a2 : F) : Mat 2 F :=
  mAdd (mScale a1 pZ) (mScale a2 pX)

/-- Unnormalized Bloch matrix I + z Z + x X for a real qubit in the XZ disk. -/
@[simp] def bloch2 (z x : F) : Mat 2 F :=
  mAdd pI (pAxis z x)

/-- Real product state density matrix with XZ-projected Bloch vectors (az,ax), (bz,bx), (cz,cx). -/
@[simp] def prodRhoReal (az ax bz bx cz cx : F) : Mat 8 F :=
  mScale ((1 : F) / 8) (kron3 (bloch2 az ax) (bloch2 bz bx) (bloch2 cz cx))

/-- General complex 3-qubit product state density matrix with full 3D Bloch vectors. -/
@[simp] def cBloch2 (z x y : F) : CMat 2 F :=
  fun i j =>
    if i.val = j.val then (if i.val = 0 then ⟨1 + z, 0⟩ else ⟨1 - z, 0⟩)
    else (if i.val = 0 then ⟨x, -y⟩ else ⟨x, y⟩)

@[simp] def prodRhoComplex (az ax ay bz bx by_ cz cx cy : F) : CMat 8 F :=
  cmScale8 ((1 : F) / 8) (cKron3 (cBloch2 az ax ay) (cBloch2 bz bx by_) (cBloch2 cz cx cy))

/-- Deviation operator F = 8*rho - I_8 for the 6D section. -/
@[simp] def dev6D (b d g1 g2 h1 h2 : F) : Mat 8 F :=
  mScale ((1 : F) / 2)
    (mAdd (kron12 pI (mAdd (mScale b matV) (mScale d matD)))
          (mAdd (kron12 (pAxis g1 g2) matU) (kron12 (pAxis h1 h2) matL)))

/-- The 6D section 3-qubit state rho(b, d, g, h). -/
@[simp] def rho6D (b d g1 g2 h1 h2 : F) : Mat 8 F :=
  mScale ((1 : F) / 8) (mAdd (mId 8) (dev6D b d g1 g2 h1 h2))

/-- White-noise mixture t * rho + (1 - t) * I_8 / 8. -/
@[simp] def rho6DNoisy (t b d g1 g2 h1 h2 : F) : Mat 8 F :=
  mAdd (mScale t (rho6D b d g1 g2 h1 h2)) (mScale ((1 - t) / 8) (mId 8))

/-! ### Structural 2x2 and 4x4 helpers for compact 8x8 proofs -/

theorem mTrans_pAxis (a1 a2 : F) : mTrans (pAxis a1 a2) = pAxis a1 a2 := by
  simp only [pAxis, mTrans_add, mTrans_scale, mTrans_pZ, mTrans_pX]

theorem pAxis_sq (a1 a2 : F) : mMul2 (pAxis a1 a2) (pAxis a1 a2) = mScale (a1 ^ 2 + a2 ^ 2) pI := by
  funext i j; revert i j
  refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> (simp <;> grind)

theorem kron12_sub_right (A : Mat 2 F) (B1 B2 : Mat 4 F) :
    kron12 A (mSub B1 B2) = mSub (kron12 A B1) (kron12 A B2) := by
  funext i j; simp; grind

theorem ptMask_kron12_matU (m : Fin 8) (A : Mat 2 F) (hA : mTrans A = A) :
    ptMask m (kron12 A matU) = kron12 A matU := by
  simp only [matU, matZZ, matXX, kron12_add_right, ptMask_add]
  change mAdd (ptMask m (kron3 A pZ pZ)) (ptMask m (kron3 A pX pX)) = _
  rw [ptMask_kron3_symm m A pZ pZ hA mTrans_pZ mTrans_pZ,
      ptMask_kron3_symm m A pX pX hA mTrans_pX mTrans_pX]
  rfl

theorem ptMask_kron12_matL (m : Fin 8) (A : Mat 2 F) (hA : mTrans A = A) :
    ptMask m (kron12 A matL) = kron12 A matL := by
  simp only [matL, matZZ, matXX, kron12_sub_right, ptMask_sub]
  change mSub (ptMask m (kron3 A pZ pZ)) (ptMask m (kron3 A pX pX)) = _
  rw [ptMask_kron3_symm m A pZ pZ hA mTrans_pZ mTrans_pZ,
      ptMask_kron3_symm m A pX pX hA mTrans_pX mTrans_pX]
  rfl

theorem ptMask_kron12_matV (m : Fin 8) (A : Mat 2 F) (hA : mTrans A = A) :
    ptMask m (kron12 A matV) = kron12 A matV := by
  simp only [matV, matXZ, matZX, kron12_sub_right, ptMask_sub]
  change mSub (ptMask m (kron3 A pX pZ)) (ptMask m (kron3 A pZ pX)) = _
  rw [ptMask_kron3_symm m A pX pZ hA mTrans_pX mTrans_pZ,
      ptMask_kron3_symm m A pZ pX hA mTrans_pZ mTrans_pX]
  rfl

theorem ptMask_kron12_matD (m : Fin 8) (A : Mat 2 F) (hA : mTrans A = A) :
    ptMask m (kron12 A matD) = kron12 A matD := by
  simp only [matD, matXZ, matZX, kron12_add_right, ptMask_add]
  change mAdd (ptMask m (kron3 A pX pZ)) (ptMask m (kron3 A pZ pX)) = _
  rw [ptMask_kron3_symm m A pX pZ hA mTrans_pX mTrans_pZ,
      ptMask_kron3_symm m A pZ pX hA mTrans_pZ mTrans_pX]
  rfl

theorem rho6DNoisy_eq_scaled (t b d g1 g2 h1 h2 : F) :
    rho6DNoisy t b d g1 g2 h1 h2 = rho6D (t * b) (t * d) (t * g1) (t * g2) (t * h1) (t * h2) := by
  funext i j
  simp only [rho6DNoisy, rho6D, dev6D, mAdd, mScale, kron12, pAxis]
  grind

/-! ### Core properties: trace, symmetry, PT invariance, projector boundary, Lorentz Q -/

theorem rho6D_trace (b d g1 g2 h1 h2 : F) :
    mTr8 (rho6D b d g1 g2 h1 h2) = 1 := by
  simp only [rho6D, dev6D, mTr8_scale, mTr8_add, mTr8_id, kron12_add_right,
             kron12_scale_right, mTr8_kron12, mTr4_matV, mTr4_matD, mTr4_matU, mTr4_matL]
  grind

theorem rho6D_symm (b d g1 g2 h1 h2 : F) :
    mTrans (rho6D b d g1 g2 h1 h2) = rho6D b d g1 g2 h1 h2 := by
  have hV : mTrans (matV (F := F)) = matV := by
    simp only [matV, matXZ, matZX, mTrans_sub, mTrans_kron2, mTrans_pX, mTrans_pZ]
  have hD : mTrans (matD (F := F)) = matD := by
    simp only [matD, matXZ, matZX, mTrans_add, mTrans_kron2, mTrans_pX, mTrans_pZ]
  have hU : mTrans (matU (F := F)) = matU := by
    simp only [matU, matZZ, matXX, mTrans_add, mTrans_kron2, mTrans_pZ, mTrans_pX]
  have hL : mTrans (matL (F := F)) = matL := by
    simp only [matL, matZZ, matXX, mTrans_sub, mTrans_kron2, mTrans_pZ, mTrans_pX]
  simp only [rho6D, dev6D, mTrans_scale, mTrans_add, mTrans_mId, mTrans_kron12,
             mTrans_pI, mTrans_pAxis, hV, hD, hU, hL]

theorem rho6D_ptMask (m : Fin 8) (b d g1 g2 h1 h2 : F) :
    ptMask m (rho6D b d g1 g2 h1 h2) = rho6D b d g1 g2 h1 h2 := by
  simp only [rho6D, dev6D, kron12_add_right, kron12_scale_right,
             ptMask_scale, ptMask_add, ptMask_mId,
             ptMask_kron12_matV m pI mTrans_pI,
             ptMask_kron12_matD m pI mTrans_pI,
             ptMask_kron12_matU m (pAxis g1 g2) (mTrans_pAxis g1 g2),
             ptMask_kron12_matL m (pAxis h1 h2) (mTrans_pAxis h1 h2)]

theorem rho6D_ptA (b d g1 g2 h1 h2 : F) :
    ptA (rho6D b d g1 g2 h1 h2) = rho6D b d g1 g2 h1 h2 :=
  rho6D_ptMask f8_4 b d g1 g2 h1 h2

theorem rho6D_ptB (b d g1 g2 h1 h2 : F) :
    ptB (rho6D b d g1 g2 h1 h2) = rho6D b d g1 g2 h1 h2 :=
  rho6D_ptMask f8_2 b d g1 g2 h1 h2

theorem rho6D_ptC (b d g1 g2 h1 h2 : F) :
    ptC (rho6D b d g1 g2 h1 h2) = rho6D b d g1 g2 h1 h2 :=
  rho6D_ptMask f8_1 b d g1 g2 h1 h2

/-- Sector-squared identity proved structurally via mMul8_kron12 and the 4x4 sector algebra! -/
theorem dev6D_sq (b d g1 g2 h1 h2 : F) :
    mMul8 (dev6D b d g1 g2 h1 h2) (dev6D b d g1 g2 h1 h2) =
      mAdd (mScale (b ^ 2 + g1 ^ 2 + g2 ^ 2) (kron12 pI projP1))
           (mScale (d ^ 2 + h1 ^ 2 + h2 ^ 2) (kron12 pI projP2)) := by
  have hdev : dev6D b d g1 g2 h1 h2 =
      mAdd (mAdd (mScale b (kron12 pI secB)) (mScale d (kron12 pI secD)))
           (mAdd (kron12 (pAxis g1 g2) secA) (kron12 (pAxis h1 h2) secC)) := by
    funext i j; simp only [dev6D, secA, secB, secC, secD, mAdd, mScale, kron12]; grind
  rw [hdev]
  simp only [mMul8_add_left, mMul8_add_right, mMul8_scale_left, mMul8_scale_right, mMul8_kron12,
             pI_mul, mul_pI, pAxis_sq,
             sec_mul_AC, sec_mul_AD, sec_mul_BC, sec_mul_BD,
             sec_mul_CA, sec_mul_CB, sec_mul_DA, sec_mul_DB,
             kron12_zero_right, mScale_mZero, mAdd_zero, mZero_add,
             ← secA_sq_eq_secB_sq, ← secC_sq_eq_secD_sq]
  have hAB : ∀ i j, mMul4 (secA (F := F)) secB i j + mMul4 secB secA i j = 0 :=
    fun i j => congrFun (congrFun sec_anti_AB i) j
  have hCD : ∀ i j, mMul4 (secC (F := F)) secD i j + mMul4 secD secC i j = 0 :=
    fun i j => congrFun (congrFun sec_anti_CD i) j
  funext i j
  simp only [mAdd, mScale, kron12, projP1, projP2]
  have := hAB ⟨i.val % 4, by omega⟩ ⟨j.val % 4, by omega⟩
  have := hCD ⟨i.val % 4, by omega⟩ ⟨j.val % 4, by omega⟩
  grind

/-- Exact rank-4 projector characterization on the 6D section:
    4 * rho^2 = rho <-> b^2 + g1^2 + g2^2 = 1 /\ d^2 + h1^2 + h2^2 = 1. -/
theorem rho6D_projector_iff (b d g1 g2 h1 h2 : F) :
    mScale 4 (mMul8 (rho6D b d g1 g2 h1 h2) (rho6D b d g1 g2 h1 h2)) = rho6D b d g1 g2 h1 h2 ↔
      (b ^ 2 + g1 ^ 2 + g2 ^ 2 = 1 ∧ d ^ 2 + h1 ^ 2 + h2 ^ 2 = 1) := by
  have hsq : mScale 4 (mMul8 (rho6D b d g1 g2 h1 h2) (rho6D b d g1 g2 h1 h2)) =
      mScale ((1 : F) / 16) (mAdd (mAdd (mId 8) (mScale 2 (dev6D b d g1 g2 h1 h2)))
                                  (mMul8 (dev6D b d g1 g2 h1 h2) (dev6D b d g1 g2 h1 h2))) := by
    simp only [rho6D, mMul8_scale_left, mMul8_scale_right, mMul8_add_left, mMul8_add_right,
               mMul8_id_left, mMul8_id_right]
    funext i j; simp only [mAdd, mScale]; grind
  rw [hsq, dev6D_sq]
  have hpart : ∀ i j : Fin 8, kron12 (pI (F := F)) projP1 i j + kron12 pI projP2 i j = mId 8 i j := by
    intro i j
    have h1 := congrFun (congrFun (kron12_add_right (pI (F := F)) projP1 projP2) i) j
    rw [sec_partition, kron12_id] at h1
    exact h1.symm
  constructor
  · intro h
    have h00 := congrFun (congrFun h f8_0) f8_0
    have h03 := congrFun (congrFun h f8_0) f8_3
    simp [rho6D, dev6D, projP1, projP2] at h00 h03
    have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    constructor <;> grind
  · rintro ⟨hr1, hr2⟩
    rw [hr1, hr2]
    funext i j
    have hp := hpart i j
    simp only [rho6D, mAdd, mScale]
    grind

/-- General Lorentz invariant formula on the 6D section (structural via spinBilin_kron3!). -/
theorem rho6D_lorentzQ_general (b d g1 g2 h1 h2 : F) :
    lorentzQ (rho6D b d g1 g2 h1 h2) =
      (2 + b ^ 2 + d ^ 2 - g1 ^ 2 - g2 ^ 2 - h1 ^ 2 - h2 ^ 2) / 16 := by
  have hdecomp : rho6D b d g1 g2 h1 h2 =
      mScale ((1 : F) / 8)
        (mAdd (kron3 pI pI pI)
          (mAdd (mAdd (mScale ((b + d) / 2) (kron3 pI pX pZ)) (mScale ((d - b) / 2) (kron3 pI pZ pX)))
                (mAdd (mAdd (mScale ((g1 + h1) / 2) (kron3 pZ pZ pZ)) (mScale ((g1 - h1) / 2) (kron3 pZ pX pX)))
                      (mAdd (mScale ((g2 + h2) / 2) (kron3 pX pZ pZ)) (mScale ((g2 - h2) / 2) (kron3 pX pX pX)))))) := by
    funext i j
    have hid := congrFun (congrFun (kron3_id (F := F)) i) j
    simp only [rho6D, dev6D, pAxis, matU, matL, matV, matD, matZZ, matXX, matXZ, matZX,
               mSub, mAdd, mScale, kron3, kron12, kron2] at hid ⊢
    grind
  rw [lorentzQ_eq_neg_spinBilin, hdecomp]
  simp only [spinBilin_scale_left, spinBilin_scale_right,
             spinBilin_add_left, spinBilin_add_right, spinBilin_kron3,
             spin2_II, spin2_XX, spin2_ZZ,
             spin2_IX, spin2_IZ, spin2_XI, spin2_XZ, spin2_ZI, spin2_ZX]
  grind

/-- On the rank-4 projector boundary, Q = (b^2 + d^2) / 8. -/
theorem rho6D_lorentzQ_boundary (b d g1 g2 h1 h2 : F)
    (hr1 : b ^ 2 + g1 ^ 2 + g2 ^ 2 = 1) (hr2 : d ^ 2 + h1 ^ 2 + h2 ^ 2 = 1) :
    lorentzQ (rho6D b d g1 g2 h1 h2) = (b ^ 2 + d ^ 2) / 8 := by
  rw [rho6D_lorentzQ_general]
  grind

/-! ### Exact Necessity: Product Contraction, Complex Lifting, Dual Witness & Sharp Rank-4 Bound -/

theorem product_K_contraction (az ax bz bx cz cx y1 y2 : F)
    (ha : az ^ 2 + ax ^ 2 ≤ 1) (hb : bz ^ 2 + bx ^ 2 ≤ 1) (hc : cz ^ 2 + cx ^ 2 ≤ 1) :
    let u := bz * cz + bx * cx
    let v := bx * cz - bz * cx
    let w := bz * cz - bx * cx
    let r := bx * cz + bz * cx
    let k1_sq := v ^ 2 + u ^ 2 * (az ^ 2 + ax ^ 2)
    let k2_sq := r ^ 2 + w ^ 2 * (az ^ 2 + ax ^ 2)
    let k1_dot_k2 := u * w * (az * ax - ax * az)
    k1_dot_k2 = 0 ∧ k1_sq ≤ 1 ∧ k2_sq ≤ 1 ∧
      (0 : F) ≤ y1 ^ 2 * (1 - k1_sq) + y2 ^ 2 * (1 - k2_sq) := by
  intro u v w r k1_sq k2_sq k1_dot_k2
  have hbc : (bz ^ 2 + bx ^ 2) * (cz ^ 2 + cx ^ 2) ≤ 1 := by
    have hbn : (0 : F) ≤ bz ^ 2 + bx ^ 2 := by
      have := sq_nonneg bz; have := sq_nonneg bx; grind
    have hcn : (0 : F) ≤ cz ^ 2 + cx ^ 2 := by
      have := sq_nonneg cz; have := sq_nonneg cx; grind
    have hm := mul_le_mul_nonneg hbn hb hcn hc
    grind
  have huv : u ^ 2 + v ^ 2 = (bz ^ 2 + bx ^ 2) * (cz ^ 2 + cx ^ 2) := by grind
  have hwr : w ^ 2 + r ^ 2 = (bz ^ 2 + bx ^ 2) * (cz ^ 2 + cx ^ 2) := by grind
  have hu2 : (0 : F) ≤ u ^ 2 := sq_nonneg u
  have hw2 : (0 : F) ≤ w ^ 2 := sq_nonneg w
  have hk1 : k1_sq ≤ 1 := by
    have hm : u ^ 2 * (az ^ 2 + ax ^ 2) ≤ u ^ 2 * 1 := mul_le_mul_of_nonneg_left ha hu2
    grind
  have hk2 : k2_sq ≤ 1 := by
    have hm : w ^ 2 * (az ^ 2 + ax ^ 2) ≤ w ^ 2 * 1 := mul_le_mul_of_nonneg_left ha hw2
    grind
  refine ⟨by grind, hk1, hk2, ?_⟩
  have h1 := mul_nonneg_of_nonneg (sq_nonneg y1) (by grind : (0 : F) ≤ 1 - k1_sq)
  have h2 := mul_nonneg_of_nonneg (sq_nonneg y2) (by grind : (0 : F) ≤ 1 - k2_sq)
  grind

/-- Exact dual entanglement witness W on the 6D section. -/
@[simp] def witness6D (a1 a2 b1 b2 B0 D0 : F) : Mat 8 F :=
  let na := a1 ^ 2 + a2 ^ 2
  let nb := b1 ^ 2 + b2 ^ 2
  let c0 := 1 + na * (1 + B0 ^ 2) + nb * (1 + D0 ^ 2)
  mSub (mScale c0 (mId 8))
       (mScale 2
         (mAdd (mAdd (kron12 (pAxis a1 a2) matU) (kron12 (pAxis b1 b2) matL))
               (mAdd (mScale (na * B0) (kron12 pI matV))
                     (mScale (nb * D0) (kron12 pI matD)))))

/-- Witness PT-invariance across all 8 masks (structural 1-line proof!). -/
theorem witness6D_ptMask (m : Fin 8) (a1 a2 b1 b2 B0 D0 : F) :
    ptMask m (witness6D a1 a2 b1 b2 B0 D0) = witness6D a1 a2 b1 b2 B0 D0 := by
  simp only [witness6D, ptMask_sub, ptMask_scale, ptMask_add, ptMask_mId,
             ptMask_kron12_matU m (pAxis a1 a2) (mTrans_pAxis a1 a2),
             ptMask_kron12_matL m (pAxis b1 b2) (mTrans_pAxis b1 b2),
             ptMask_kron12_matV m pI mTrans_pI,
             ptMask_kron12_matD m pI mTrans_pI]

private theorem cmTr2_pI_cBloch (z x y : F) :
    cmTr2 (cmMul2 (cpI (F := F)) (cBloch2 z x y)) = cOfReal 2 := by
  simp; grind
private theorem cmTr2_pZ_cBloch (z x y : F) :
    cmTr2 (cmMul2 (cpZ (F := F)) (cBloch2 z x y)) = cOfReal (2 * z) := by
  simp; grind
private theorem cmTr2_pX_cBloch (z x y : F) :
    cmTr2 (cmMul2 (cpX (F := F)) (cBloch2 z x y)) = cOfReal (2 * x) := by
  simp; grind

private theorem mTr2_pI_bloch (z x : F) : mTr2 (mMul2 (pI (F := F)) (bloch2 z x)) = 2 := by simp; grind
private theorem mTr2_pZ_bloch (z x : F) : mTr2 (mMul2 (pZ (F := F)) (bloch2 z x)) = 2 * z := by simp; grind
private theorem mTr2_pX_bloch (z x : F) : mTr2 (mMul2 (pX (F := F)) (bloch2 z x)) = 2 * x := by simp; grind

private theorem ofReal_kron3 (A B C : Mat 2 F) :
    (fun i j => cOfReal (kron3 A B C i j)) =
      cKron3 (fun i j => cOfReal (A i j)) (fun i j => cOfReal (B i j)) (fun i j => cOfReal (C i j)) := by
  funext i j; simp [cOfReal, kron3, kron12, kron2, cKron3, cKron2, cMul]

private theorem ofReal_pI : (fun i j => cOfReal (pI (F := F) i j)) = cpI := by
  funext i j; simp only [pI, cpI, cOfReal, cOne, cZero]; split <;> rfl
private theorem ofReal_pX : (fun i j => cOfReal (pX (F := F) i j)) = cpX := by
  funext i j; simp only [pX, cpX, cOfReal, cOne, cZero]; split <;> rfl
private theorem ofReal_pZ : (fun i j => cOfReal (pZ (F := F) i j)) = cpZ := by
  funext i j; simp only [pZ, cpZ, cOfReal, cOne, cZero]; split <;> (try split) <;> rfl

private theorem witness6D_kron3_decomp (a1 a2 b1 b2 B0 D0 : F) :
    witness6D a1 a2 b1 b2 B0 D0 =
      let na := a1 ^ 2 + a2 ^ 2
      let nb := b1 ^ 2 + b2 ^ 2
      let c0 := 1 + na * (1 + B0 ^ 2) + nb * (1 + D0 ^ 2)
      mSub (mScale c0 (kron3 pI pI pI))
        (mScale 2
          (mAdd (mAdd (mAdd (mScale a1 (kron3 pZ pZ pZ)) (mScale a1 (kron3 pZ pX pX)))
                      (mAdd (mScale a2 (kron3 pX pZ pZ)) (mScale a2 (kron3 pX pX pX))))
                (mAdd (mAdd (mAdd (mScale b1 (kron3 pZ pZ pZ)) (mScale (-b1) (kron3 pZ pX pX)))
                            (mAdd (mScale b2 (kron3 pX pZ pZ)) (mScale (-b2) (kron3 pX pX pX))))
                      (mAdd (mAdd (mScale (na * B0) (kron3 pI pX pZ)) (mScale (-(na * B0)) (kron3 pI pZ pX)))
                            (mAdd (mScale (nb * D0) (kron3 pI pX pZ)) (mScale (nb * D0) (kron3 pI pZ pX))))))) := by
  funext i j
  have hid := congrFun (congrFun (kron3_id (F := F)) i) j
  simp only [witness6D, pAxis, matU, matL, matV, matD, matZZ, matXX, matXZ, matZX,
             mSub, mAdd, mScale, kron3, kron12, kron2] at hid ⊢
  grind

/-- Complex-product lifting (structural via cmMul8_cKron3 & cmTr8_cKron3!). -/
theorem witness6D_complex_lift (a1 a2 b1 b2 B0 D0 az ax ay bz bx by_ cz cx cy : F) :
    let Wc : CMat 8 F := fun i j => cOfReal (witness6D a1 a2 b1 b2 B0 D0 i j)
    cmTr8 (cmMul8 Wc (prodRhoComplex az ax ay bz bx by_ cz cx cy)) =
      cOfReal (mTr8 (mMul8 (witness6D a1 a2 b1 b2 B0 D0) (prodRhoReal az ax bz bx cz cx))) := by
  intro Wc
  have hreal_eval : mTr8 (mMul8 (witness6D a1 a2 b1 b2 B0 D0) (prodRhoReal az ax bz bx cz cx)) =
      1 + (a1 ^ 2 + a2 ^ 2) * (1 + B0 ^ 2) + (b1 ^ 2 + b2 ^ 2) * (1 + D0 ^ 2) -
      2 * ((a1 * az + a2 * ax) * (bz * cz + bx * cx) +
           (b1 * az + b2 * ax) * (bz * cz - bx * cx) +
           (a1 ^ 2 + a2 ^ 2) * B0 * (bx * cz - bz * cx) +
           (b1 ^ 2 + b2 ^ 2) * D0 * (bx * cz + bz * cx)) := by
    rw [witness6D_kron3_decomp]
    have hsub : ∀ X Y Z : Mat 8 F, mMul8 (mSub X Y) Z = mSub (mMul8 X Z) (mMul8 Y Z) := by
      intro X Y Z; funext i j; simp; grind
    simp only [prodRhoReal, mMul8_scale_right, hsub, mMul8_scale_left, mMul8_add_left,
               mMul8_kron3, mTr8_scale, mTr8_sub, mTr8_add, mTr8_kron3,
               mTr2_pI_bloch, mTr2_pZ_bloch, mTr2_pX_bloch]
    grind
  have hcmplx_eval : cmTr8 (cmMul8 Wc (prodRhoComplex az ax ay bz bx by_ cz cx cy)) =
      cOfReal (1 + (a1 ^ 2 + a2 ^ 2) * (1 + B0 ^ 2) + (b1 ^ 2 + b2 ^ 2) * (1 + D0 ^ 2) -
      2 * ((a1 * az + a2 * ax) * (bz * cz + bx * cx) +
           (b1 * az + b2 * ax) * (bz * cz - bx * cx) +
           (a1 ^ 2 + a2 ^ 2) * B0 * (bx * cz - bz * cx) +
           (b1 ^ 2 + b2 ^ 2) * D0 * (bx * cz + bz * cx))) := by
    have hWc : Wc =
        let na := a1 ^ 2 + a2 ^ 2
        let nb := b1 ^ 2 + b2 ^ 2
        let c0 := 1 + na * (1 + B0 ^ 2) + nb * (1 + D0 ^ 2)
        cmSub8 (cmScale8 c0 (cKron3 cpI cpI cpI))
          (cmScale8 2
            (cmAdd8 (cmAdd8 (cmAdd8 (cmScale8 a1 (cKron3 cpZ cpZ cpZ)) (cmScale8 a1 (cKron3 cpZ cpX cpX)))
                            (cmAdd8 (cmScale8 a2 (cKron3 cpX cpZ cpZ)) (cmScale8 a2 (cKron3 cpX cpX cpX))))
                    (cmAdd8 (cmAdd8 (cmAdd8 (cmScale8 b1 (cKron3 cpZ cpZ cpZ)) (cmScale8 (-b1) (cKron3 cpZ cpX cpX)))
                                    (cmAdd8 (cmScale8 b2 (cKron3 cpX cpZ cpZ)) (cmScale8 (-b2) (cKron3 cpX cpX cpX))))
                            (cmAdd8 (cmAdd8 (cmScale8 (na * B0) (cKron3 cpI cpX cpZ)) (cmScale8 (-(na * B0)) (cKron3 cpI cpZ cpX)))
                                    (cmAdd8 (cmScale8 (nb * D0) (cKron3 cpI cpX cpZ)) (cmScale8 (nb * D0) (cKron3 cpI cpZ cpX))))))) := by
      have ho_add : ∀ A B : Mat 8 F, (fun i j => cOfReal (mAdd A B i j)) = cmAdd8 (fun i j => cOfReal (A i j)) (fun i j => cOfReal (B i j)) := by
        intro A B; funext i j; simp
      have ho_sub : ∀ A B : Mat 8 F, (fun i j => cOfReal (mSub A B i j)) = cmSub8 (fun i j => cOfReal (A i j)) (fun i j => cOfReal (B i j)) := by
        intro A B; funext i j; simp
      have ho_scale : ∀ (r : F) (A : Mat 8 F), (fun i j => cOfReal (mScale r A i j)) = cmScale8 r (fun i j => cOfReal (A i j)) := by
        intro r A; funext i j; simp
      dsimp only [Wc]
      rw [witness6D_kron3_decomp]
      simp only [ho_sub, ho_scale, ho_add, ofReal_kron3, ofReal_pI, ofReal_pX, ofReal_pZ]
    rw [hWc]
    simp only [prodRhoComplex, cmMul8_scale_right, cmMul8_sub_left, cmMul8_scale_left,
               cmMul8_add_left, cmMul8_cKron3, cmTr8_scale, cmTr8_sub, cmTr8_add, cmTr8_cKron3,
               cmTr2_pI_cBloch, cmTr2_pZ_cBloch, cmTr2_pX_cBloch]
    simp only [cOfReal, cMul, cAdd, cSub, cScale, Complex.mk.injEq]
    constructor <;> grind
  rw [hreal_eval, hcmplx_eval]

/-- Universal SOS polynomial identity for witness6D on EVERY product state (disk or circle)
    whenever alpha . beta = 0. -/
theorem witness6D_sos_identity (a1 a2 b1 b2 B0 D0 az ax bz bx cz cx : F)
    (horth : a1 * b1 + a2 * b2 = 0) :
    let u := bz * cz + bx * cx
    let v := bx * cz - bz * cx
    let w := bz * cz - bx * cx
    let r := bx * cz + bz * cx
    mTr8 (mMul8 (witness6D a1 a2 b1 b2 B0 D0) (prodRhoReal az ax bz bx cz cx)) =
      (az - a1 * u - b1 * w) ^ 2 + (ax - a2 * u - b2 * w) ^ 2 +
      (a1 ^ 2 + a2 ^ 2) * (v - B0) ^ 2 + (b1 ^ 2 + b2 ^ 2) * (r - D0) ^ 2 +
      (1 - az ^ 2 - ax ^ 2) +
      (a1 ^ 2 + a2 ^ 2) * (1 - u ^ 2 - v ^ 2) +
      (b1 ^ 2 + b2 ^ 2) * (1 - w ^ 2 - r ^ 2) := by
  have hsub : ∀ X Y Z : Mat 8 F, mMul8 (mSub X Y) Z = mSub (mMul8 X Z) (mMul8 Y Z) := by
    intro X Y Z; funext i j; simp; grind
  rw [witness6D_kron3_decomp]
  simp only [prodRhoReal, mMul8_scale_right, hsub, mMul8_scale_left, mMul8_add_left, mMul8_kron3,
             mTr8_scale, mTr8_sub, mTr8_add, mTr8_kron3,
             mTr2_pI_bloch, mTr2_pZ_bloch, mTr2_pX_bloch]
  grind

/-- Nonnegativity of witness6D on ALL complex 3-qubit product states (via Bloch-ball slack). -/
theorem witness6D_nonneg_all_products (a1 a2 b1 b2 B0 D0 az ax ay bz bx by_ cz cx cy : F)
    (horth : a1 * b1 + a2 * b2 = 0)
    (ha : az ^ 2 + ax ^ 2 + ay ^ 2 ≤ 1)
    (hb : bz ^ 2 + bx ^ 2 + by_ ^ 2 ≤ 1)
    (hc : cz ^ 2 + cx ^ 2 + cy ^ 2 ≤ 1) :
    let Wc : CMat 8 F := fun i j => cOfReal (witness6D a1 a2 b1 b2 B0 D0 i j)
    (0 : F) ≤ (cmTr8 (cmMul8 Wc (prodRhoComplex az ax ay bz bx by_ cz cx cy))).re ∧
    (cmTr8 (cmMul8 Wc (prodRhoComplex az ax ay bz bx by_ cz cx cy))).im = 0 := by
  have hlift := witness6D_complex_lift a1 a2 b1 b2 B0 D0 az ax ay bz bx by_ cz cx cy
  dsimp only
  rw [hlift]
  refine ⟨?_, rfl⟩
  simp only [cOfReal]
  rw [witness6D_sos_identity a1 a2 b1 b2 B0 D0 az ax bz bx cz cx horth]
  have hay := sq_nonneg ay
  have hby := sq_nonneg by_
  have hcy := sq_nonneg cy
  have ha2 : az ^ 2 + ax ^ 2 ≤ 1 := by grind
  have hb2 : bz ^ 2 + bx ^ 2 ≤ 1 := by grind
  have hc2 : cz ^ 2 + cx ^ 2 ≤ 1 := by grind
  have hbc : (bz ^ 2 + bx ^ 2) * (cz ^ 2 + cx ^ 2) ≤ 1 := by
    have hbn : (0 : F) ≤ bz ^ 2 + bx ^ 2 := by have := sq_nonneg bz; have := sq_nonneg bx; grind
    have hcn : (0 : F) ≤ cz ^ 2 + cx ^ 2 := by have := sq_nonneg cz; have := sq_nonneg cx; grind
    have hm := mul_le_mul_nonneg hbn hb2 hcn hc2
    grind
  have hna : (0 : F) ≤ a1 ^ 2 + a2 ^ 2 := by have := sq_nonneg a1; have := sq_nonneg a2; grind
  have hnb : (0 : F) ≤ b1 ^ 2 + b2 ^ 2 := by have := sq_nonneg b1; have := sq_nonneg b2; grind
  have hs1 := sq_nonneg (az - a1 * (bz * cz + bx * cx) - b1 * (bz * cz - bx * cx))
  have hs2 := sq_nonneg (ax - a2 * (bz * cz + bx * cx) - b2 * (bz * cz - bx * cx))
  have hs3 := mul_nonneg_of_nonneg hna (sq_nonneg (bx * cz - bz * cx - B0))
  have hs4 := mul_nonneg_of_nonneg hnb (sq_nonneg (bx * cz + bz * cx - D0))
  have huv_slack : (0 : F) ≤ 1 - (bz * cz + bx * cx) ^ 2 - (bx * cz - bz * cx) ^ 2 := by
    have hid : (bz * cz + bx * cx) ^ 2 + (bx * cz - bz * cx) ^ 2 =
        (bz ^ 2 + bx ^ 2) * (cz ^ 2 + cx ^ 2) := by grind
    grind
  have hwr_slack : (0 : F) ≤ 1 - (bz * cz - bx * cx) ^ 2 - (bx * cz + bz * cx) ^ 2 := by
    have hid : (bz * cz - bx * cx) ^ 2 + (bx * cz + bz * cx) ^ 2 =
        (bz ^ 2 + bx ^ 2) * (cz ^ 2 + cx ^ 2) := by grind
    grind
  have hs5 := mul_nonneg_of_nonneg hna huv_slack
  have hs6 := mul_nonneg_of_nonneg hnb hwr_slack
  grind

/-- Exact evaluation of witness6D on a 6D section state (structural via mMul8_kron12!). -/
theorem witness6D_eval_rho6D (a1 a2 b1 b2 B0 D0 b d g1 g2 h1 h2 : F) :
    mTr8 (mMul8 (witness6D a1 a2 b1 b2 B0 D0) (rho6D b d g1 g2 h1 h2)) =
      1 + (a1 ^ 2 + a2 ^ 2) * (1 + B0 ^ 2) + (b1 ^ 2 + b2 ^ 2) * (1 + D0 ^ 2) -
      2 * (a1 * g1 + a2 * g2 + b1 * h1 + b2 * h2 +
           (a1 ^ 2 + a2 ^ 2) * B0 * b + (b1 ^ 2 + b2 ^ 2) * D0 * d) := by
  have hsub : ∀ X Y Z : Mat 8 F, mMul8 (mSub X Y) Z = mSub (mMul8 X Z) (mMul8 Y Z) := by
    intro X Y Z; funext i j; simp; grind
  have htr_U : mTr4 (mMul4 (matU (F := F)) matU) = 8 := by simp; grind
  have htr_L : mTr4 (mMul4 (matL (F := F)) matL) = 8 := by simp; grind
  have htr_V : mTr4 (mMul4 (matV (F := F)) matV) = 8 := by simp; grind
  have htr_D : mTr4 (mMul4 (matD (F := F)) matD) = 8 := by simp; grind
  have htr_UV : mTr4 (mMul4 (matU (F := F)) matV) = 0 := by simp
  have htr_UD : mTr4 (mMul4 (matU (F := F)) matD) = 0 := by simp
  have htr_UL : mTr4 (mMul4 (matU (F := F)) matL) = 0 := by simp
  have htr_LV : mTr4 (mMul4 (matL (F := F)) matV) = 0 := by simp
  have htr_LD : mTr4 (mMul4 (matL (F := F)) matD) = 0 := by simp
  have htr_LU : mTr4 (mMul4 (matL (F := F)) matU) = 0 := by simp
  have htr_VD : mTr4 (mMul4 (matV (F := F)) matD) = 0 := by simp
  have htr_VU : mTr4 (mMul4 (matV (F := F)) matU) = 0 := by simp
  have htr_VL : mTr4 (mMul4 (matV (F := F)) matL) = 0 := by simp
  have htr_DV : mTr4 (mMul4 (matD (F := F)) matV) = 0 := by simp
  have htr_DU : mTr4 (mMul4 (matD (F := F)) matU) = 0 := by simp
  have htr_DL : mTr4 (mMul4 (matD (F := F)) matL) = 0 := by simp
  have htr_pAxis : ∀ x1 x2 y1 y2 : F, mTr2 (mMul2 (pAxis x1 x2) (pAxis y1 y2)) = 2 * (x1 * y1 + x2 * y2) := by
    intro x1 x2 y1 y2; simp; grind
  have htr_pAxis_I : ∀ x1 x2 : F, mTr2 (pAxis x1 x2) = 0 := by intro x1 x2; simp
  simp only [witness6D, rho6D, dev6D, kron12_add_right, kron12_scale_right,
             mMul8_scale_right, mMul8_add_right, hsub, mMul8_scale_left, mMul8_add_left,
             mMul8_id_left, mMul8_id_right, mMul8_kron12, pI_mul, mul_pI,
             mTr8_scale, mTr8_sub, mTr8_add, mTr8_id, mTr8_kron12,
             mTr2_pI, htr_pAxis, htr_pAxis_I, mTr4_matU, mTr4_matV, mTr4_matL, mTr4_matD,
             htr_U, htr_L, htr_V, htr_D, htr_UV, htr_UD, htr_UL, htr_LV, htr_LD, htr_LU,
             htr_VD, htr_VU, htr_VL, htr_DV, htr_DU, htr_DL]
  grind

/-- Universal denominator positivity, orthogonality alpha . beta = 0, exact zero contact
    at the boundary point (B0, D0, G, H), and strict positivity on white noise. -/
theorem witness6D_universal_contact (B0 D0 G1 G2 H1 H2 : F)
    (hl_strict : G1 ^ 2 + G2 ^ 2 < 1 - B0 ^ 2)
    (hr_strict : H1 ^ 2 + H2 ^ 2 < 1 - D0 ^ 2)
    (hsat : (1 - B0 ^ 2) * (1 - D0 ^ 2) - (1 - D0 ^ 2) * (G1 ^ 2 + G2 ^ 2) -
            (1 - B0 ^ 2) * (H1 ^ 2 + H2 ^ 2) + (G1 * H1 + G2 * H2) ^ 2 = 0) :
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
  intro l r0 j0 Δ a1 a2 b1 b2
  have hGnn : (0 : F) ≤ G1 ^ 2 + G2 ^ 2 := by have := sq_nonneg G1; have := sq_nonneg G2; grind
  have hHnn : (0 : F) ≤ H1 ^ 2 + H2 ^ 2 := by have := sq_nonneg H1; have := sq_nonneg H2; grind
  have hlpos : (0 : F) < l := by grind
  have hrpos : (0 : F) < r0 := by grind
  have hcs : j0 ^ 2 ≤ (G1 ^ 2 + G2 ^ 2) * (H1 ^ 2 + H2 ^ 2) := cauchy_schwarz_2d G1 G2 H1 H2
  have hprod : (G1 ^ 2 + G2 ^ 2) * (H1 ^ 2 + H2 ^ 2) < l * r0 := by
    have h1 : (G1 ^ 2 + G2 ^ 2) * (H1 ^ 2 + H2 ^ 2) ≤ (G1 ^ 2 + G2 ^ 2) * r0 :=
      mul_le_mul_of_nonneg_left (by grind) hGnn
    have h2 : (G1 ^ 2 + G2 ^ 2) * r0 < l * r0 :=
      Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hl_strict hrpos
    grind
  have hΔ : (0 : F) < Δ := by grind
  have hΔne : Δ ≠ 0 := by grind
  have horth : a1 * b1 + a2 * b2 = 0 := by
    have hnum : (r0 * G1 - j0 * H1) * (l * H1 - j0 * G1) +
                (r0 * G2 - j0 * H2) * (l * H2 - j0 * G2) =
                j0 * (l * r0 - r0 * (G1 ^ 2 + G2 ^ 2) - l * (H1 ^ 2 + H2 ^ 2) + j0 ^ 2) := by
      grind
    grind
  have hcontact : mTr8 (mMul8 (witness6D a1 a2 b1 b2 B0 D0) (rho6D B0 D0 G1 G2 H1 H2)) = 0 := by
    rw [witness6D_eval_rho6D]
    have hlin1 : l * a1 + j0 * b1 = G1 := by grind
    have hlin2 : l * a2 + j0 * b2 = G2 := by grind
    have hlin3 : j0 * a1 + r0 * b1 = H1 := by grind
    have hlin4 : j0 * a2 + r0 * b2 = H2 := by grind
    have hsum : a1 * G1 + a2 * G2 + b1 * H1 + b2 * H2 = 1 := by grind
    grind
  have hwhite : (0 : F) < mTr8 (mMul8 (witness6D a1 a2 b1 b2 B0 D0) (rho6D 0 0 0 0 0 0)) := by
    rw [witness6D_eval_rho6D]
    have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    have h1 := mul_nonneg_of_nonneg (by have := sq_nonneg a1; have := sq_nonneg a2; grind : (0 : F) ≤ a1 ^ 2 + a2 ^ 2)
                                    (by have := sq_nonneg B0; grind : (0 : F) ≤ 1 + B0 ^ 2)
    have h2 := mul_nonneg_of_nonneg (by have := sq_nonneg b1; have := sq_nonneg b2; grind : (0 : F) ≤ b1 ^ 2 + b2 ^ 2)
                                    (by have := sq_nonneg D0; grind : (0 : F) ≤ 1 + D0 ^ 2)
    grind
  exact ⟨hΔ, horth, hcontact, hwhite⟩

/-- Exact rank-4 visibility bound on the 6D section boundary. -/
theorem rank4_lmi_iff_det_bound (t b d g1 g2 h1 h2 : F)
    (hr1 : b ^ 2 + g1 ^ 2 + g2 ^ 2 = 1) (hr2 : d ^ 2 + h1 ^ 2 + h2 ^ 2 = 1) :
    ((0 : F) ≤ 1 - t ^ 2 * (b ^ 2 + g1 ^ 2 + g2 ^ 2) ∧
     (0 : F) ≤ 1 - t ^ 2 * (d ^ 2 + h1 ^ 2 + h2 ^ 2) ∧
     (t ^ 2 * (g1 * h2 - g2 * h1)) ^ 2 ≤
       (1 - t ^ 2 * (b ^ 2 + g1 ^ 2 + g2 ^ 2)) * (1 - t ^ 2 * (d ^ 2 + h1 ^ 2 + h2 ^ 2))) ↔
      t ^ 2 * (1 + fAbs (g1 * h2 - g2 * h1)) ≤ 1 := by
  rw [hr1, hr2]
  have ht2 : (0 : F) ≤ t ^ 2 := sq_nonneg t
  have hdet := fAbs_nonneg (g1 * h2 - g2 * h1)
  have hdet_sq := fAbs_sq (g1 * h2 - g2 * h1)
  constructor
  · rintro ⟨hp1, _, hp2⟩
    have hsq : (t ^ 2 * fAbs (g1 * h2 - g2 * h1)) ^ 2 ≤ (1 - t ^ 2) ^ 2 := by
      have hid : (t ^ 2 * fAbs (g1 * h2 - g2 * h1)) ^ 2 = (t ^ 2 * (g1 * h2 - g2 * h1)) ^ 2 := by
        have : (t ^ 2 * fAbs (g1 * h2 - g2 * h1)) ^ 2 = (t ^ 2) ^ 2 * (fAbs (g1 * h2 - g2 * h1)) ^ 2 := by grind
        rw [this, hdet_sq]; grind
      rw [hid]; grind
    have hle : t ^ 2 * fAbs (g1 * h2 - g2 * h1) ≤ 1 - t ^ 2 := le_of_sq_le_sq (by grind) hsq
    grind
  · intro h
    have hprod : (0 : F) ≤ t ^ 2 * fAbs (g1 * h2 - g2 * h1) := mul_nonneg_of_nonneg ht2 hdet
    have hp1 : (0 : F) ≤ 1 - t ^ 2 := by grind
    have hle : t ^ 2 * fAbs (g1 * h2 - g2 * h1) ≤ 1 - t ^ 2 := by grind
    have hsq : (t ^ 2 * fAbs (g1 * h2 - g2 * h1)) ^ 2 ≤ (1 - t ^ 2) ^ 2 :=
      sq_le_sq_of_nonneg hprod hle
    have hid : (t ^ 2 * fAbs (g1 * h2 - g2 * h1)) ^ 2 = (t ^ 2 * (g1 * h2 - g2 * h1)) ^ 2 := by
      have : (t ^ 2 * fAbs (g1 * h2 - g2 * h1)) ^ 2 = (t ^ 2) ^ 2 * (fAbs (g1 * h2 - g2 * h1)) ^ 2 := by grind
      rw [this, hdet_sq]; grind
    rw [hid] at hsq
    refine ⟨by grind, by grind, by grind⟩

/-! ### Exact Sufficiency: Triangle Equivalence & Entry-by-Entry 8-Product Reconstruction -/

theorem triangle_iff_normalized_lmi (x1 x2 y1 y2 rp rm : F)
    (hrp_nn : (0 : F) ≤ rp) (hrm_nn : (0 : F) ≤ rm)
    (hrp_sq : rp ^ 2 = (x1 + y1) ^ 2 + (x2 + y2) ^ 2)
    (hrm_sq : rm ^ 2 = (x1 - y1) ^ 2 + (x2 - y2) ^ 2) :
    rp + rm ≤ 2 ↔
      (x1 ^ 2 + x2 ^ 2 ≤ 1 ∧ y1 ^ 2 + y2 ^ 2 ≤ 1 ∧
       (0 : F) ≤ 1 - (x1 ^ 2 + x2 ^ 2) - (y1 ^ 2 + y2 ^ 2) + (x1 * y1 + x2 * y2) ^ 2) := by
  have hrpm_prod_sq : (rp * rm) ^ 2 = (x1 ^ 2 + x2 ^ 2 + y1 ^ 2 + y2 ^ 2) ^ 2 - 4 * (x1 * y1 + x2 * y2) ^ 2 := by
    have : (rp * rm) ^ 2 = rp ^ 2 * rm ^ 2 := by grind
    rw [this, hrp_sq, hrm_sq]; grind
  have hsum_sq : rp ^ 2 + rm ^ 2 = 2 * (x1 ^ 2 + x2 ^ 2 + y1 ^ 2 + y2 ^ 2) := by
    rw [hrp_sq, hrm_sq]; grind
  constructor
  · intro htri
    have hsum_nn : (0 : F) ≤ rp + rm := by grind
    have hsq4 : (rp + rm) ^ 2 ≤ 4 := by
      have h := sq_le_sq_of_nonneg hsum_nn htri
      grind
    have h2prod : rp * rm ≤ 2 - (x1 ^ 2 + x2 ^ 2 + y1 ^ 2 + y2 ^ 2) := by
      have : (rp + rm) ^ 2 = rp ^ 2 + rm ^ 2 + 2 * (rp * rm) := by grind
      have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
      grind
    have hprod_nn : (0 : F) ≤ rp * rm := mul_nonneg_of_nonneg hrp_nn hrm_nn
    have h2sub_nn : (0 : F) ≤ 2 - (x1 ^ 2 + x2 ^ 2 + y1 ^ 2 + y2 ^ 2) := by grind
    have hsq_prod : (rp * rm) ^ 2 ≤ (2 - (x1 ^ 2 + x2 ^ 2 + y1 ^ 2 + y2 ^ 2)) ^ 2 :=
      sq_le_sq_of_nonneg hprod_nn h2prod
    rw [hrpm_prod_sq] at hsq_prod
    have hlmi : (0 : F) ≤ 1 - (x1 ^ 2 + x2 ^ 2) - (y1 ^ 2 + y2 ^ 2) + (x1 * y1 + x2 * y2) ^ 2 := by
      have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
      grind
    have hcs_x : (x1 ^ 2 + x2 ^ 2) ≤ (rp + rm) ^ 2 / 4 := by
      have h1 : 4 * (x1 ^ 2 + x2 ^ 2) = ((x1 + y1) + (x1 - y1)) ^ 2 + ((x2 + y2) + (x2 - y2)) ^ 2 := by grind
      have hcs := cauchy_schwarz_2d (x1 + y1) (x2 + y2) (x1 - y1) (x2 - y2)
      have hdot_le : (x1 + y1) * (x1 - y1) + (x2 + y2) * (x2 - y2) ≤ rp * rm := by
        apply le_of_sq_le_sq hprod_nn
        rw [show (rp * rm) ^ 2 = rp ^ 2 * rm ^ 2 by grind, hrp_sq, hrm_sq]
        exact hcs
      have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
      grind
    have hcs_y : (y1 ^ 2 + y2 ^ 2) ≤ (rp + rm) ^ 2 / 4 := by
      have hcs := cauchy_schwarz_2d (x1 + y1) (x2 + y2) (y1 - x1) (y2 - x2)
      have hdot_le : (x1 + y1) * (y1 - x1) + (x2 + y2) * (y2 - x2) ≤ rp * rm := by
        apply le_of_sq_le_sq hprod_nn
        rw [show (rp * rm) ^ 2 = rp ^ 2 * rm ^ 2 by grind, hrp_sq, hrm_sq]
        have heq : (y1 - x1) ^ 2 + (y2 - x2) ^ 2 = (x1 - y1) ^ 2 + (x2 - y2) ^ 2 := by grind
        rw [← heq]; exact hcs
      have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
      grind
    have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    have h4pos : (0 : F) < (4 : F) := by grind
    have hq : (rp + rm) ^ 2 / 4 ≤ 1 := by
      have hi := inv_pos_of_pos h4pos
      have hm := mul_le_mul_of_nonneg_right hsq4 (by grind : (0 : F) ≤ (4 : F)⁻¹)
      have hne : (4 : F) ≠ 0 := by grind
      grind
    exact ⟨by grind, by grind, hlmi⟩
  · rintro ⟨hx, hy, hlmi⟩
    have h2sub_nn : (0 : F) ≤ 2 - (x1 ^ 2 + x2 ^ 2 + y1 ^ 2 + y2 ^ 2) := by grind
    have hsq_prod : (rp * rm) ^ 2 ≤ (2 - (x1 ^ 2 + x2 ^ 2 + y1 ^ 2 + y2 ^ 2)) ^ 2 := by
      rw [hrpm_prod_sq]; grind
    have hprod_le : rp * rm ≤ 2 - (x1 ^ 2 + x2 ^ 2 + y1 ^ 2 + y2 ^ 2) :=
      le_of_sq_le_sq h2sub_nn hsq_prod
    have hsq4 : (rp + rm) ^ 2 ≤ 2 ^ 2 := by
      have : (rp + rm) ^ 2 = rp ^ 2 + rm ^ 2 + 2 * (rp * rm) := by grind
      grind
    have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    exact le_of_sq_le_sq (by grind : (0 : F) ≤ (2 : F)) hsq4

@[simp] def bcOuterT (u v w r : F) : Mat 2 F :=
  fun i j =>
    if i.val = 0 then (if j.val = 0 then (u + w) / 2 else (r - v) / 2)
    else (if j.val = 0 then (r + v) / 2 else (u - w) / 2)

theorem bcOuterT_rank1_unit (u v w r : F) (huv : u ^ 2 + v ^ 2 = 1) (hwr : w ^ 2 + r ^ 2 = 1) :
    let T := bcOuterT u v w r
    T f2_0 f2_0 * T f2_1 f2_1 - T f2_0 f2_1 * T f2_1 f2_0 = 0 ∧
    (T f2_0 f2_0) ^ 2 + (T f2_0 f2_1) ^ 2 + (T f2_1 f2_0) ^ 2 + (T f2_1 f2_1) ^ 2 = 1 := by
  simp
  constructor <;> grind

@[simp] def bcPairMat (u v w r : F) : Mat 4 F :=
  mScale ((1 : F) / 4)
    (mAdd (mId 4)
      (mScale ((1 : F) / 2)
        (mAdd (mAdd (mScale u matU) (mScale w matL))
              (mAdd (mScale v matV) (mScale r matD)))))

theorem bcPairMat_eq_avg_two_products (bz bx cz cx : F) :
    let u := bz * cz + bx * cx
    let v := bx * cz - bz * cx
    let w := bz * cz - bx * cx
    let r := bx * cz + bz * cx
    let rhoPlus := mScale ((1 : F) / 4) (kron2 (bloch2 bz bx) (bloch2 cz cx))
    let rhoMinus := mScale ((1 : F) / 4) (kron2 (bloch2 (-bz) (-bx)) (bloch2 (-cz) (-cx)))
    mScale ((1 : F) / 2) (mAdd rhoPlus rhoMinus) = bcPairMat u v w r := by
  funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> (simp <;> grind)

@[simp] def primalNode (az ax u v w r : F) : Mat 8 F :=
  kron12 (mScale ((1 : F) / 2) (bloch2 az ax)) (bcPairMat u v w r)

@[simp] def branchA (s_d sgn_i x1 x2 y1 y2 sgn_d : F) : F × F :=
  (sgn_i * (x1 + sgn_d * y1) / (2 * s_d), sgn_i * (x2 + sgn_d * y2) / (2 * s_d))

@[simp] def primalMixture6D (b d p0 q0 x1 x2 y1 y2 sp sm : F) : Mat 8 F :=
  let ap_p := branchA sp 1 x1 x2 y1 y2 1
  let ap_m := branchA sp (-1) x1 x2 y1 y2 1
  let am_p := branchA sm 1 x1 x2 y1 y2 (-1)
  let am_m := branchA sm (-1) x1 x2 y1 y2 (-1)
  mAdd
    (mAdd (mScale (sp / 2) (primalNode ap_p.1 ap_p.2 p0 b q0 d))
          (mScale (sp / 2) (primalNode ap_m.1 ap_m.2 (-p0) b (-q0) d)))
    (mAdd (mScale (sm / 2) (primalNode am_p.1 am_p.2 p0 b (-q0) d))
          (mScale (sm / 2) (primalNode am_m.1 am_m.2 (-p0) b q0 d)))

/-- Exact Sufficiency Theorem (Entry-by-Entry 8-Product Reconstruction, structural proof!):
    Covers ALL interior AND boundary cases (|b|=1, |d|=1, s_+=0, s_-=0). -/
theorem primal_8product_reconstructs_rho6D
    (b d p0 q0 x1 x2 y1 y2 sp sm : F)
    (hp0 : p0 ^ 2 = 1 - b ^ 2) (hq0 : q0 ^ 2 = 1 - d ^ 2)
    (hsp_nn : (0 : F) ≤ sp) (hsm_nn : (0 : F) ≤ sm) (hsum : sp + sm = 1)
    (hbp : (x1 + y1) ^ 2 + (x2 + y2) ^ 2 ≤ (2 * sp) ^ 2)
    (hbm : (x1 - y1) ^ 2 + (x2 - y2) ^ 2 ≤ (2 * sm) ^ 2) :
    let g1 := p0 * x1
    let g2 := p0 * x2
    let h1 := q0 * y1
    let h2 := q0 * y2
    ((branchA sp 1 x1 x2 y1 y2 1).1 ^ 2 + (branchA sp 1 x1 x2 y1 y2 1).2 ^ 2 ≤ 1) ∧
    ((branchA sm 1 x1 x2 y1 y2 (-1)).1 ^ 2 + (branchA sm 1 x1 x2 y1 y2 (-1)).2 ^ 2 ≤ 1) ∧
    (let T := bcOuterT p0 b q0 d
     T f2_0 f2_0 * T f2_1 f2_1 - T f2_0 f2_1 * T f2_1 f2_0 = 0 ∧
     (T f2_0 f2_0) ^ 2 + (T f2_0 f2_1) ^ 2 + (T f2_1 f2_0) ^ 2 + (T f2_1 f2_1) ^ 2 = 1) ∧
    primalMixture6D b d p0 q0 x1 x2 y1 y2 sp sm = rho6D b d g1 g2 h1 h2 := by
  have h01 : (0 : F) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hnorm_p : (branchA sp 1 x1 x2 y1 y2 1).1 ^ 2 + (branchA sp 1 x1 x2 y1 y2 1).2 ^ 2 ≤ 1 := by
    simp only [branchA]
    by_cases hsp0 : sp = 0
    · subst hsp0
      have h20 : (2 : F) * 0 = 0 := by grind
      rw [h20, Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv,
          Lean.Grind.Field.inv_zero]
      grind
    · have h2sp_pos : (0 : F) < (2 * sp) ^ 2 := sq_pos_of_ne_zero (by grind)
      have hinv := inv_pos_of_pos h2sp_pos
      have hm := mul_le_mul_of_nonneg_right hbp (by grind : (0 : F) ≤ ((2 * sp) ^ 2)⁻¹)
      have hne : 2 * sp ≠ 0 := by grind
      grind
  have hnorm_m : (branchA sm 1 x1 x2 y1 y2 (-1)).1 ^ 2 + (branchA sm 1 x1 x2 y1 y2 (-1)).2 ^ 2 ≤ 1 := by
    simp only [branchA]
    by_cases hsm0 : sm = 0
    · subst hsm0
      have h20 : (2 : F) * 0 = 0 := by grind
      rw [h20, Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv,
          Lean.Grind.Field.inv_zero]
      grind
    · have h2sm_pos : (0 : F) < (2 * sm) ^ 2 := sq_pos_of_ne_zero (by grind)
      have hinv := inv_pos_of_pos h2sm_pos
      have hm := mul_le_mul_of_nonneg_right hbm (by grind : (0 : F) ≤ ((2 * sm) ^ 2)⁻¹)
      have hne : 2 * sm ≠ 0 := by grind
      grind
  have hsp_kill1 : sp * ((x1 + y1) / (2 * sp)) = (x1 + y1) / 2 := by
    by_cases hsp0 : sp = 0
    · subst hsp0
      have hsum0 : (x1 + y1) ^ 2 + (x2 + y2) ^ 2 ≤ 0 := by grind
      have hsq1 := sq_nonneg (x1 + y1); have hsq2 := sq_nonneg (x2 + y2)
      have hx1 : x1 + y1 = 0 := by
        by_cases hne : x1 + y1 = 0
        · exact hne
        · have := sq_pos_of_ne_zero hne; grind
      rw [hx1]; grind
    · grind
  have hsp_kill2 : sp * ((x2 + y2) / (2 * sp)) = (x2 + y2) / 2 := by
    by_cases hsp0 : sp = 0
    · subst hsp0
      have hsum0 : (x1 + y1) ^ 2 + (x2 + y2) ^ 2 ≤ 0 := by grind
      have hsq1 := sq_nonneg (x1 + y1); have hsq2 := sq_nonneg (x2 + y2)
      have hx2 : x2 + y2 = 0 := by
        by_cases hne : x2 + y2 = 0
        · exact hne
        · have := sq_pos_of_ne_zero hne; grind
      rw [hx2]; grind
    · grind
  have hsm_kill1 : sm * ((x1 - y1) / (2 * sm)) = (x1 - y1) / 2 := by
    by_cases hsm0 : sm = 0
    · subst hsm0
      have hsum0 : (x1 - y1) ^ 2 + (x2 - y2) ^ 2 ≤ 0 := by grind
      have hsq1 := sq_nonneg (x1 - y1); have hsq2 := sq_nonneg (x2 - y2)
      have hx1 : x1 - y1 = 0 := by
        by_cases hne : x1 - y1 = 0
        · exact hne
        · have := sq_pos_of_ne_zero hne; grind
      rw [hx1]; grind
    · grind
  have hsm_kill2 : sm * ((x2 - y2) / (2 * sm)) = (x2 - y2) / 2 := by
    by_cases hsm0 : sm = 0
    · subst hsm0
      have hsum0 : (x1 - y1) ^ 2 + (x2 - y2) ^ 2 ≤ 0 := by grind
      have hsq1 := sq_nonneg (x1 - y1); have hsq2 := sq_nonneg (x2 - y2)
      have hx2 : x2 - y2 = 0 := by
        by_cases hne : x2 - y2 = 0
        · exact hne
        · have := sq_pos_of_ne_zero hne; grind
      rw [hx2]; grind
    · grind
  have hT := bcOuterT_rank1_unit p0 b q0 d (by grind) (by grind)
  refine ⟨hnorm_p, hnorm_m, hT, ?_⟩
  -- Pure pointwise algebraic identity (NO fin8_all case split -- tiny proof term!)
  funext i j
  have hid8 : kron12 (pI (F := F)) (mId 4) i j = mId 8 i j :=
    congrFun (congrFun kron12_id i) j
  simp only [primalMixture6D, primalNode, branchA, bloch2, pAxis, bcPairMat,
             rho6D, dev6D, mAdd, mScale, kron12] at hid8 ⊢
  grind

end SixDim

end Rank4PPT
