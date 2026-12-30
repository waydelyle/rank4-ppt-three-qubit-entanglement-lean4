/-
  PauliAlgebra.lean
  Exact 2x2, 4x4, 8x8 real and complex matrix algebra and 3-qubit Pauli algebra
  over any `OrderedField F`, using structural Kronecker-product and partial-transpose
  lemmas for compact kernel proof terms (< 5 MB total project size).
-/

import Rank4PPT.OrderedField

namespace Rank4PPT

/-! ### Explicit finite-index eliminators -/

@[simp] abbrev f2_0 : Fin 2 := ⟨0, by decide⟩
@[simp] abbrev f2_1 : Fin 2 := ⟨1, by decide⟩

@[simp] abbrev f4_0 : Fin 4 := ⟨0, by decide⟩
@[simp] abbrev f4_1 : Fin 4 := ⟨1, by decide⟩
@[simp] abbrev f4_2 : Fin 4 := ⟨2, by decide⟩
@[simp] abbrev f4_3 : Fin 4 := ⟨3, by decide⟩

@[simp] abbrev f8_0 : Fin 8 := ⟨0, by decide⟩
@[simp] abbrev f8_1 : Fin 8 := ⟨1, by decide⟩
@[simp] abbrev f8_2 : Fin 8 := ⟨2, by decide⟩
@[simp] abbrev f8_3 : Fin 8 := ⟨3, by decide⟩
@[simp] abbrev f8_4 : Fin 8 := ⟨4, by decide⟩
@[simp] abbrev f8_5 : Fin 8 := ⟨5, by decide⟩
@[simp] abbrev f8_6 : Fin 8 := ⟨6, by decide⟩
@[simp] abbrev f8_7 : Fin 8 := ⟨7, by decide⟩

@[simp] theorem fin2_val_0 : (0 : Fin 2).val = 0 := rfl
@[simp] theorem fin2_val_1 : (1 : Fin 2).val = 1 := rfl
@[simp] theorem fin4_val_0 : (0 : Fin 4).val = 0 := rfl
@[simp] theorem fin4_val_1 : (1 : Fin 4).val = 1 := rfl
@[simp] theorem fin4_val_2 : (2 : Fin 4).val = 2 := rfl
@[simp] theorem fin4_val_3 : (3 : Fin 4).val = 3 := rfl
@[simp] theorem fin8_val_0 : (0 : Fin 8).val = 0 := rfl
@[simp] theorem fin8_val_1 : (1 : Fin 8).val = 1 := rfl
@[simp] theorem fin8_val_2 : (2 : Fin 8).val = 2 := rfl
@[simp] theorem fin8_val_3 : (3 : Fin 8).val = 3 := rfl
@[simp] theorem fin8_val_4 : (4 : Fin 8).val = 4 := rfl
@[simp] theorem fin8_val_5 : (5 : Fin 8).val = 5 := rfl
@[simp] theorem fin8_val_6 : (6 : Fin 8).val = 6 := rfl
@[simp] theorem fin8_val_7 : (7 : Fin 8).val = 7 := rfl

theorem fin2_all {P : Fin 2 → Prop} (h0 : P f2_0) (h1 : P f2_1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

theorem fin4_all {P : Fin 4 → Prop}
    (h0 : P f4_0) (h1 : P f4_1) (h2 : P f4_2) (h3 : P f4_3) : ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

theorem fin8_all {P : Fin 8 → Prop}
    (h0 : P f8_0) (h1 : P f8_1) (h2 : P f8_2) (h3 : P f8_3)
    (h4 : P f8_4) (h5 : P f8_5) (h6 : P f8_6) (h7 : P f8_7) : ∀ i : Fin 8, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4 | ⟨5, _⟩ => h5 | ⟨6, _⟩ => h6 | ⟨7, _⟩ => h7

/-! ### Real matrix algebra (2x2, 4x4, 8x8) over any OrderedField -/

abbrev Mat (n : Nat) (F : Type u) := Fin n → Fin n → F

section RealMatrices

variable {F : Type u} [OrderedField F]

@[simp] def sum2 (f : Fin 2 → F) : F := f f2_0 + f f2_1
@[simp] def sum4 (f : Fin 4 → F) : F := f f4_0 + f f4_1 + f f4_2 + f f4_3
@[simp] def sum8 (f : Fin 8 → F) : F :=
  f f8_0 + f f8_1 + f f8_2 + f f8_3 + f f8_4 + f f8_5 + f f8_6 + f f8_7

@[simp] def mZero (n : Nat) : Mat n F := fun _ _ => 0
@[simp] def mId (n : Nat) : Mat n F := fun i j => if i.val = j.val then 1 else 0
@[simp] def mAdd {n : Nat} (A B : Mat n F) : Mat n F := fun i j => A i j + B i j
@[simp] def mSub {n : Nat} (A B : Mat n F) : Mat n F := fun i j => A i j - B i j
@[simp] def mNeg {n : Nat} (A : Mat n F) : Mat n F := fun i j => -(A i j)
@[simp] def mScale {n : Nat} (c : F) (A : Mat n F) : Mat n F := fun i j => c * A i j
@[simp] def mTrans {n : Nat} (A : Mat n F) : Mat n F := fun i j => A j i

@[simp] def mMul2 (A B : Mat 2 F) : Mat 2 F := fun i j => sum2 (fun k => A i k * B k j)
@[simp] def mMul4 (A B : Mat 4 F) : Mat 4 F := fun i j => sum4 (fun k => A i k * B k j)
@[simp] def mMul8 (A B : Mat 8 F) : Mat 8 F := fun i j => sum8 (fun k => A i k * B k j)

@[simp] def mTr2 (A : Mat 2 F) : F := sum2 (fun i => A i i)
@[simp] def mTr4 (A : Mat 4 F) : F := sum4 (fun i => A i i)
@[simp] def mTr8 (A : Mat 8 F) : F := sum8 (fun i => A i i)

@[simp] def mAnti4 (A B : Mat 4 F) : Mat 4 F := mAdd (mMul4 A B) (mMul4 B A)
@[simp] def mComm4 (A B : Mat 4 F) : Mat 4 F := mSub (mMul4 A B) (mMul4 B A)
@[simp] def mAnti8 (A B : Mat 8 F) : Mat 8 F := mAdd (mMul8 A B) (mMul8 B A)
@[simp] def mComm8 (A B : Mat 8 F) : Mat 8 F := mSub (mMul8 A B) (mMul8 B A)

/-! ### Kronecker products -/

@[simp] def kron2 (A B : Mat 2 F) : Mat 4 F :=
  fun i j =>
    A ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ *
    B ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩

@[simp] def kron12 (A : Mat 2 F) (B : Mat 4 F) : Mat 8 F :=
  fun i j =>
    A ⟨i.val / 4, by omega⟩ ⟨j.val / 4, by omega⟩ *
    B ⟨i.val % 4, by omega⟩ ⟨j.val % 4, by omega⟩

@[simp] def kron21 (A : Mat 4 F) (B : Mat 2 F) : Mat 8 F :=
  fun i j =>
    A ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ *
    B ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩

@[simp] def kron3 (A B C : Mat 2 F) : Mat 8 F :=
  kron12 A (kron2 B C)

/-! ### Real single-qubit Paulis I, X, Z and skew-symmetric iY -/

@[simp] def pI : Mat 2 F := fun i j => if i.val = j.val then 1 else 0
@[simp] def pX : Mat 2 F := fun i j => if i.val = j.val then 0 else 1
@[simp] def pZ : Mat 2 F := fun i j =>
  if i.val = j.val then (if i.val = 0 then 1 else -1) else 0
/-- Real skew-symmetric operator i*Y = [[0, 1], [-1, 0]]. -/
@[simp] def piY : Mat 2 F := fun i j =>
  if i.val = j.val then 0 else (if i.val = 0 then 1 else -1)

/-! ### Structural algebraic lemmas (compact proof terms!) -/

theorem mAdd_comm {n : Nat} (A B : Mat n F) : mAdd A B = mAdd B A := by
  funext i j; simp; grind
theorem mAdd_assoc {n : Nat} (A B C : Mat n F) : mAdd (mAdd A B) C = mAdd A (mAdd B C) := by
  funext i j; simp; grind
theorem mAdd_zero {n : Nat} (A : Mat n F) : mAdd A (mZero n) = A := by
  funext i j; simp
theorem mZero_add {n : Nat} (A : Mat n F) : mAdd (mZero n) A = A := by
  funext i j; simp
theorem mScale_add {n : Nat} (c : F) (A B : Mat n F) :
    mScale c (mAdd A B) = mAdd (mScale c A) (mScale c B) := by
  funext i j; simp; grind
theorem mScale_sub {n : Nat} (c : F) (A B : Mat n F) :
    mScale c (mSub A B) = mSub (mScale c A) (mScale c B) := by
  funext i j; simp; grind
theorem mScale_scale {n : Nat} (a b : F) (A : Mat n F) :
    mScale a (mScale b A) = mScale (a * b) A := by
  funext i j; simp; grind
theorem mScale_zero {n : Nat} (A : Mat n F) : mScale (0 : F) A = mZero n := by
  funext i j; simp
theorem mScale_one {n : Nat} (A : Mat n F) : mScale (1 : F) A = A := by
  funext i j; simp
theorem mScale_mZero {n : Nat} (c : F) : mScale c (mZero n) = mZero n := by
  funext i j; simp
theorem mAdd_mScale {n : Nat} (a b : F) (A : Mat n F) :
    mAdd (mScale a A) (mScale b A) = mScale (a + b) A := by
  funext i j; simp; grind

theorem mTrans_add {n : Nat} (A B : Mat n F) : mTrans (mAdd A B) = mAdd (mTrans A) (mTrans B) := rfl
theorem mTrans_sub {n : Nat} (A B : Mat n F) : mTrans (mSub A B) = mSub (mTrans A) (mTrans B) := rfl
theorem mTrans_scale {n : Nat} (c : F) (A : Mat n F) : mTrans (mScale c A) = mScale c (mTrans A) := rfl
theorem mTrans_mId {n : Nat} : mTrans (mId (F := F) n) = mId n := by
  funext i j; simp only [mTrans, mId]
  by_cases h : i.val = j.val
  · simp [h]
  · have h' : j.val ≠ i.val := fun e => h e.symm
    simp [h, h']

theorem mTrans_kron2 (A B : Mat 2 F) : mTrans (kron2 A B) = kron2 (mTrans A) (mTrans B) := rfl
theorem mTrans_kron12 (A : Mat 2 F) (B : Mat 4 F) :
    mTrans (kron12 A B) = kron12 (mTrans A) (mTrans B) := rfl
theorem mTrans_kron3 (A B C : Mat 2 F) :
    mTrans (kron3 A B C) = kron3 (mTrans A) (mTrans B) (mTrans C) := rfl

theorem mTrans_pI : mTrans (pI (F := F)) = pI := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
theorem mTrans_pX : mTrans (pX (F := F)) = pX := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
theorem mTrans_pZ : mTrans (pZ (F := F)) = pZ := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp

theorem kron2_id : kron2 (pI (F := F)) pI = mId 4 := by
  funext i j; revert i j; refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> simp
theorem kron12_id : kron12 (pI (F := F)) (mId 4) = mId 8 := by
  funext i j; simp only [kron12, pI, mId]
  by_cases h : i.val = j.val
  · simp [h]
  · have hdiv : i.val / 4 ≠ j.val / 4 ∨ i.val % 4 ≠ j.val % 4 := by omega
    rcases hdiv with h1 | h2
    · simp [h, h1]
    · simp [h, h2]
theorem kron3_id : kron3 (pI (F := F)) pI pI = mId 8 := by
  rw [kron3, kron2_id, kron12_id]

theorem kron12_add_left (A1 A2 : Mat 2 F) (B : Mat 4 F) :
    kron12 (mAdd A1 A2) B = mAdd (kron12 A1 B) (kron12 A2 B) := by
  funext i j; simp; grind
theorem kron12_add_right (A : Mat 2 F) (B1 B2 : Mat 4 F) :
    kron12 A (mAdd B1 B2) = mAdd (kron12 A B1) (kron12 A B2) := by
  funext i j; simp; grind
theorem kron12_scale_left (c : F) (A : Mat 2 F) (B : Mat 4 F) :
    kron12 (mScale c A) B = mScale c (kron12 A B) := by
  funext i j; simp; grind
theorem kron12_scale_right (c : F) (A : Mat 2 F) (B : Mat 4 F) :
    kron12 A (mScale c B) = mScale c (kron12 A B) := by
  funext i j; simp; grind
theorem kron12_zero_right (A : Mat 2 F) : kron12 A (mZero 4) = mZero 8 := by
  funext i j; simp
theorem kron12_zero_left (B : Mat 4 F) : kron12 (mZero 2) B = mZero 8 := by
  funext i j; simp

theorem mMul8_add_left (A B C : Mat 8 F) :
    mMul8 (mAdd A B) C = mAdd (mMul8 A C) (mMul8 B C) := by
  funext i j; simp; grind
theorem mMul8_add_right (A B C : Mat 8 F) :
    mMul8 A (mAdd B C) = mAdd (mMul8 A B) (mMul8 A C) := by
  funext i j; simp; grind
theorem mMul8_scale_left (c : F) (A B : Mat 8 F) :
    mMul8 (mScale c A) B = mScale c (mMul8 A B) := by
  funext i j; simp; grind
theorem mMul8_scale_right (c : F) (A B : Mat 8 F) :
    mMul8 A (mScale c B) = mScale c (mMul8 A B) := by
  funext i j; simp; grind
theorem mMul8_id_left (A : Mat 8 F) : mMul8 (mId 8) A = A := by
  funext i j; revert i; refine fin8_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
theorem mMul8_id_right (A : Mat 8 F) : mMul8 A (mId 8) = A := by
  funext i j; revert j; refine fin8_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

theorem mMul4_kron2 (A1 A2 B1 B2 : Mat 2 F) :
    mMul4 (kron2 A1 B1) (kron2 A2 B2) = kron2 (mMul2 A1 A2) (mMul2 B1 B2) := by
  funext i j; simp; grind

theorem mMul8_kron12 (A1 A2 : Mat 2 F) (B1 B2 : Mat 4 F) :
    mMul8 (kron12 A1 B1) (kron12 A2 B2) = kron12 (mMul2 A1 A2) (mMul4 B1 B2) := by
  funext i j; simp; grind

theorem mMul8_kron3 (A1 A2 B1 B2 C1 C2 : Mat 2 F) :
    mMul8 (kron3 A1 B1 C1) (kron3 A2 B2 C2) =
      kron3 (mMul2 A1 A2) (mMul2 B1 B2) (mMul2 C1 C2) := by
  simp only [kron3, mMul8_kron12, mMul4_kron2]

theorem mTr8_add (A B : Mat 8 F) : mTr8 (mAdd A B) = mTr8 A + mTr8 B := by simp; grind
theorem mTr8_sub (A B : Mat 8 F) : mTr8 (mSub A B) = mTr8 A - mTr8 B := by simp; grind
theorem mTr8_scale (c : F) (A : Mat 8 F) : mTr8 (mScale c A) = c * mTr8 A := by simp; grind
theorem mTr8_id : mTr8 (mId (F := F) 8) = 8 := by simp; grind
theorem mTr8_kron12 (A : Mat 2 F) (B : Mat 4 F) : mTr8 (kron12 A B) = mTr2 A * mTr4 B := by
  simp; grind
theorem mTr4_kron2 (A B : Mat 2 F) : mTr4 (kron2 A B) = mTr2 A * mTr2 B := by
  simp; grind
theorem mTr8_kron3 (A B C : Mat 2 F) : mTr8 (kron3 A B C) = mTr2 A * mTr2 B * mTr2 C := by
  rw [kron3, mTr8_kron12, mTr4_kron2]; grind

/-! ### 2x2 Pauli multiplication and trace table -/

theorem pI_mul (A : Mat 2 F) : mMul2 pI A = A := by
  funext i j; revert i; refine fin2_all ?_ ?_ <;> simp
theorem mul_pI (A : Mat 2 F) : mMul2 A pI = A := by
  funext i j; revert j; refine fin2_all ?_ ?_ <;> simp
theorem pX_sq : mMul2 (pX (F := F)) pX = pI := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
theorem pZ_sq : mMul2 (pZ (F := F)) pZ = pI := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
theorem pX_pZ : mMul2 (pX (F := F)) pZ = mNeg piY := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
theorem pZ_pX : mMul2 (pZ (F := F)) pX = piY := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
theorem piY_sq : mMul2 (piY (F := F)) piY = mNeg pI := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp

theorem mTr2_pI : mTr2 (pI (F := F)) = 2 := by simp; grind
theorem mTr2_pX : mTr2 (pX (F := F)) = 0 := by simp
theorem mTr2_pZ : mTr2 (pZ (F := F)) = 0 := by simp
theorem mTr2_piY : mTr2 (piY (F := F)) = 0 := by simp

/-! ### Partial transposes on 3-qubit 8x8 matrices -/

@[simp] def ptMask (m : Fin 8) (M : Mat 8 F) : Mat 8 F :=
  fun i j =>
    let diff := (i.val ^^^ j.val) &&& m.val
    let i' : Fin 8 := ⟨(i.val ^^^ diff) % 8, Nat.mod_lt _ (by decide)⟩
    let j' : Fin 8 := ⟨(j.val ^^^ diff) % 8, Nat.mod_lt _ (by decide)⟩
    M i' j'

@[simp] def ptA (M : Mat 8 F) : Mat 8 F := ptMask f8_4 M
@[simp] def ptB (M : Mat 8 F) : Mat 8 F := ptMask f8_2 M
@[simp] def ptC (M : Mat 8 F) : Mat 8 F := ptMask f8_1 M

theorem ptMask_add (m : Fin 8) (A B : Mat 8 F) :
    ptMask m (mAdd A B) = mAdd (ptMask m A) (ptMask m B) := rfl
theorem ptMask_sub (m : Fin 8) (A B : Mat 8 F) :
    ptMask m (mSub A B) = mSub (ptMask m A) (ptMask m B) := rfl
theorem ptMask_scale (m : Fin 8) (c : F) (A : Mat 8 F) :
    ptMask m (mScale c A) = mScale c (ptMask m A) := rfl

theorem ptMask_mId (m : Fin 8) : ptMask m (mId (F := F) 8) = mId 8 := by
  funext i j
  simp only [ptMask, mId]
  have hiff : ((i.val ^^^ ((i.val ^^^ j.val) &&& m.val)) % 8 =
               (j.val ^^^ ((i.val ^^^ j.val) &&& m.val)) % 8) ↔ i.val = j.val := by
    revert m i j
    decide
  by_cases hij : i.val = j.val
  · simp only [hij, ↓reduceIte]
  · have hne : ¬ ((i.val ^^^ ((i.val ^^^ j.val) &&& m.val)) % 8 =
                  (j.val ^^^ ((i.val ^^^ j.val) &&& m.val)) % 8) := mt hiff.mp hij
    simp only [hne, hij, ↓reduceIte]

private theorem pt_idx_A1 (m i j : Fin 8) (h : m.val &&& 4 ≠ 0) :
    (i.val ^^^ ((i.val ^^^ j.val) &&& m.val)) % 8 / 4 = j.val / 4 := by revert m i j h; decide
private theorem pt_idx_A2 (m i j : Fin 8) (h : m.val &&& 4 ≠ 0) :
    (j.val ^^^ ((i.val ^^^ j.val) &&& m.val)) % 8 / 4 = i.val / 4 := by revert m i j h; decide
private theorem pt_idx_A3 (m i j : Fin 8) (h : ¬ m.val &&& 4 ≠ 0) :
    (i.val ^^^ ((i.val ^^^ j.val) &&& m.val)) % 8 / 4 = i.val / 4 := by revert m i j h; decide
private theorem pt_idx_A4 (m i j : Fin 8) (h : ¬ m.val &&& 4 ≠ 0) :
    (j.val ^^^ ((i.val ^^^ j.val) &&& m.val)) % 8 / 4 = j.val / 4 := by revert m i j h; decide
private theorem pt_idx_B1 (m i j : Fin 8) (h : m.val &&& 2 ≠ 0) :
    (i.val ^^^ ((i.val ^^^ j.val) &&& m.val)) % 8 % 4 / 2 = j.val % 4 / 2 := by revert m i j h; decide
private theorem pt_idx_B2 (m i j : Fin 8) (h : m.val &&& 2 ≠ 0) :
    (j.val ^^^ ((i.val ^^^ j.val) &&& m.val)) % 8 % 4 / 2 = i.val % 4 / 2 := by revert m i j h; decide
private theorem pt_idx_B3 (m i j : Fin 8) (h : ¬ m.val &&& 2 ≠ 0) :
    (i.val ^^^ ((i.val ^^^ j.val) &&& m.val)) % 8 % 4 / 2 = i.val % 4 / 2 := by revert m i j h; decide
private theorem pt_idx_B4 (m i j : Fin 8) (h : ¬ m.val &&& 2 ≠ 0) :
    (j.val ^^^ ((i.val ^^^ j.val) &&& m.val)) % 8 % 4 / 2 = j.val % 4 / 2 := by revert m i j h; decide
private theorem pt_idx_C1 (m i j : Fin 8) (h : m.val &&& 1 ≠ 0) :
    (i.val ^^^ ((i.val ^^^ j.val) &&& m.val)) % 8 % 4 % 2 = j.val % 4 % 2 := by revert m i j h; decide
private theorem pt_idx_C2 (m i j : Fin 8) (h : m.val &&& 1 ≠ 0) :
    (j.val ^^^ ((i.val ^^^ j.val) &&& m.val)) % 8 % 4 % 2 = i.val % 4 % 2 := by revert m i j h; decide
private theorem pt_idx_C3 (m i j : Fin 8) (h : ¬ m.val &&& 1 ≠ 0) :
    (i.val ^^^ ((i.val ^^^ j.val) &&& m.val)) % 8 % 4 % 2 = i.val % 4 % 2 := by revert m i j h; decide
private theorem pt_idx_C4 (m i j : Fin 8) (h : ¬ m.val &&& 1 ≠ 0) :
    (j.val ^^^ ((i.val ^^^ j.val) &&& m.val)) % 8 % 4 % 2 = j.val % 4 % 2 := by revert m i j h; decide

/-- Structural partial-transpose theorem: ptMask acts independently on each tensor factor
    by transposing the sites selected by m. -/
theorem ptMask_kron3 (m : Fin 8) (A B C : Mat 2 F) :
    ptMask m (kron3 A B C) =
      kron3 (if m.val &&& 4 ≠ 0 then mTrans A else A)
            (if m.val &&& 2 ≠ 0 then mTrans B else B)
            (if m.val &&& 1 ≠ 0 then mTrans C else C) := by
  funext i j
  dsimp only [ptMask, kron3, kron12, kron2]
  have eA : A ⟨(i.val ^^^ ((i.val ^^^ j.val) &&& m.val)) % 8 / 4, by omega⟩
              ⟨(j.val ^^^ ((i.val ^^^ j.val) &&& m.val)) % 8 / 4, by omega⟩ =
            (if m.val &&& 4 ≠ 0 then mTrans A else A) ⟨i.val / 4, by omega⟩ ⟨j.val / 4, by omega⟩ := by
    split <;> rename_i h
    · dsimp only [mTrans]; congr 1; exact Fin.ext (pt_idx_A1 m i j h); exact Fin.ext (pt_idx_A2 m i j h)
    · congr 1; exact Fin.ext (pt_idx_A3 m i j h); exact Fin.ext (pt_idx_A4 m i j h)
  have eB : B ⟨(i.val ^^^ ((i.val ^^^ j.val) &&& m.val)) % 8 % 4 / 2, by omega⟩
              ⟨(j.val ^^^ ((i.val ^^^ j.val) &&& m.val)) % 8 % 4 / 2, by omega⟩ =
            (if m.val &&& 2 ≠ 0 then mTrans B else B) ⟨i.val % 4 / 2, by omega⟩ ⟨j.val % 4 / 2, by omega⟩ := by
    split <;> rename_i h
    · dsimp only [mTrans]; congr 1; exact Fin.ext (pt_idx_B1 m i j h); exact Fin.ext (pt_idx_B2 m i j h)
    · congr 1; exact Fin.ext (pt_idx_B3 m i j h); exact Fin.ext (pt_idx_B4 m i j h)
  have eC : C ⟨(i.val ^^^ ((i.val ^^^ j.val) &&& m.val)) % 8 % 4 % 2, by omega⟩
              ⟨(j.val ^^^ ((i.val ^^^ j.val) &&& m.val)) % 8 % 4 % 2, by omega⟩ =
            (if m.val &&& 1 ≠ 0 then mTrans C else C) ⟨i.val % 4 % 2, by omega⟩ ⟨j.val % 4 % 2, by omega⟩ := by
    split <;> rename_i h
    · dsimp only [mTrans]; congr 1; exact Fin.ext (pt_idx_C1 m i j h); exact Fin.ext (pt_idx_C2 m i j h)
    · congr 1; exact Fin.ext (pt_idx_C3 m i j h); exact Fin.ext (pt_idx_C4 m i j h)
  rw [eA, eB, eC]

theorem ptMask_kron3_symm (m : Fin 8) (A B C : Mat 2 F)
    (hA : mTrans A = A) (hB : mTrans B = B) (hC : mTrans C = C) :
    ptMask m (kron3 A B C) = kron3 A B C := by
  rw [ptMask_kron3, hA, hB, hC]
  simp

/-! ### Spin-flip operator E = (iY)^(x3) and Lorentz invariant Q -/

@[simp] def matE : Mat 8 F := kron3 piY piY piY

@[simp] def eSign (i : Fin 8) : F :=
  match i.val with
  | 0 | 3 | 5 | 6 => 1
  | _ => -1

/-- Qian & Zhang Lorentz invariant Q = -Tr(rho^T E rho E). -/
@[simp] def lorentzQ (rho : Mat 8 F) : F :=
  -(mTr8 (mMul8 (mMul8 (mTrans rho) matE) (mMul8 rho matE)))

/-- Spin-flip conjugation of 2x2 real Paulis: (iY) I (iY) = -I, (iY) X (iY) = +X, (iY) Z (iY) = +Z. -/
theorem spin_pI : mMul2 (mMul2 piY (pI (F := F))) piY = mNeg pI := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
theorem spin_pX : mMul2 (mMul2 piY (pX (F := F))) piY = pX := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
theorem spin_pZ : mMul2 (mMul2 piY (pZ (F := F))) piY = pZ := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp

/-! ### 2-qubit BC sector operators (U, V, L, D) and normalized (secA, secB, secC, secD) -/

@[simp] def matZZ : Mat 4 F := kron2 pZ pZ
@[simp] def matXX : Mat 4 F := kron2 pX pX
@[simp] def matXZ : Mat 4 F := kron2 pX pZ
@[simp] def matZX : Mat 4 F := kron2 pZ pX

@[simp] def matU : Mat 4 F := mAdd matZZ matXX
@[simp] def matV : Mat 4 F := mSub matXZ matZX
@[simp] def matL : Mat 4 F := mSub matZZ matXX
@[simp] def matD : Mat 4 F := mAdd matXZ matZX

@[simp] def secA : Mat 4 F := mScale ((1 : F) / 2) matU
@[simp] def secB : Mat 4 F := mScale ((1 : F) / 2) matV
@[simp] def secC : Mat 4 F := mScale ((1 : F) / 2) matL
@[simp] def secD : Mat 4 F := mScale ((1 : F) / 2) matD

@[simp] def projP1 : Mat 4 F := mMul4 secA secA
@[simp] def projP2 : Mat 4 F := mMul4 secC secC

theorem secA_sq_eq_secB_sq : mMul4 (secA (F := F)) secA = mMul4 secB secB := by
  funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> (simp <;> grind)

theorem secC_sq_eq_secD_sq : mMul4 (secC (F := F)) secC = mMul4 secD secD := by
  funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> (simp <;> grind)

theorem sec_partition : mAdd (projP1 (F := F)) projP2 = mId 4 := by
  funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> (simp <;> grind)

theorem sec_anti_AB : mAnti4 (secA (F := F)) secB = mZero 4 := by
  funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> (simp <;> grind)

theorem sec_anti_CD : mAnti4 (secC (F := F)) secD = mZero 4 := by
  funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> (simp <;> grind)

theorem sec_mul_AC : mMul4 (secA (F := F)) secC = mZero 4 := by
  funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> (simp <;> grind)

theorem sec_mul_AD : mMul4 (secA (F := F)) secD = mZero 4 := by
  funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> (simp <;> grind)

theorem sec_mul_BC : mMul4 (secB (F := F)) secC = mZero 4 := by
  funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> (simp <;> grind)

theorem sec_mul_BD : mMul4 (secB (F := F)) secD = mZero 4 := by
  funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> (simp <;> grind)

theorem sec_mul_CA : mMul4 (secC (F := F)) secA = mZero 4 := by
  funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> (simp <;> grind)

theorem sec_mul_CB : mMul4 (secC (F := F)) secB = mZero 4 := by
  funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> (simp <;> grind)

theorem sec_mul_DA : mMul4 (secD (F := F)) secA = mZero 4 := by
  funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> (simp <;> grind)

theorem sec_mul_DB : mMul4 (secD (F := F)) secB = mZero 4 := by
  funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> (simp <;> grind)

theorem projP1_trace : mTr4 (projP1 (F := F)) = 2 := by simp; grind
theorem projP2_trace : mTr4 (projP2 (F := F)) = 2 := by simp; grind

theorem mTr4_matU : mTr4 (matU (F := F)) = 0 := by simp
theorem mTr4_matV : mTr4 (matV (F := F)) = 0 := by simp
theorem mTr4_matL : mTr4 (matL (F := F)) = 0 := by simp
theorem mTr4_matD : mTr4 (matD (F := F)) = 0 := by simp

/-! ### Rank-2 pair-correlation M^2 identity and single-site anticommutation -/

theorem rank2_M_sq (a b : F) :
    let M := mAdd (mScale a (matZZ (F := F))) (mScale b matXX)
    mMul4 M M = mAdd (mScale (a ^ 2 + b ^ 2) (mId 4)) (mScale (2 * a * b) (mMul4 matZZ matXX)) := by
  funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> (simp <;> grind)

theorem single_XI_anti_ZZXX :
    mAnti4 (mMul4 (matZZ (F := F)) matXX) (kron2 pX pI) = mZero 4 := by
  funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> (simp <;> grind)

theorem single_IX_anti_ZZXX :
    mAnti4 (mMul4 (matZZ (F := F)) matXX) (kron2 pI pX) = mZero 4 := by
  funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> (simp <;> grind)

theorem single_ZI_anti_ZZXX :
    mAnti4 (mMul4 (matZZ (F := F)) matXX) (kron2 pZ pI) = mZero 4 := by
  funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> (simp <;> grind)

theorem single_IZ_anti_ZZXX :
    mAnti4 (mMul4 (matZZ (F := F)) matXX) (kron2 pI pZ) = mZero 4 := by
  funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> (simp <;> grind)

theorem pair_ZZ_comm_ZZXX :
    mComm4 (mMul4 (matZZ (F := F)) matXX) matZZ = mZero 4 := by
  funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> (simp <;> grind)

theorem pair_XX_comm_ZZXX :
    mComm4 (mMul4 (matZZ (F := F)) matXX) matXX = mZero 4 := by
  funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> (simp <;> grind)

theorem pair_XZ_comm_ZZXX :
    mComm4 (mMul4 (matZZ (F := F)) matXX) matXZ = mZero 4 := by
  funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> (simp <;> grind)

theorem pair_ZX_comm_ZZXX :
    mComm4 (mMul4 (matZZ (F := F)) matXX) matZX = mZero 4 := by
  funext i j; revert i j
  refine fin4_all ?_ ?_ ?_ ?_ <;> refine fin4_all ?_ ?_ ?_ ?_ <;> (simp <;> grind)

/-! ### McBee 5-operator anticommuting algebra (proved structurally via kron3!) -/

@[simp] def pXXI : Mat 8 F := kron3 pX pX pI
@[simp] def pZIX : Mat 8 F := kron3 pZ pI pX
@[simp] def pIZZ : Mat 8 F := kron3 pI pZ pZ
@[simp] def pZXZ : Mat 8 F := kron3 pZ pX pZ
@[simp] def pXZX : Mat 8 F := kron3 pX pZ pX

theorem kron3_neg_left (A B C : Mat 2 F) : kron3 (mNeg A) B C = mNeg (kron3 A B C) := by
  funext i j; simp; grind
theorem kron3_neg_mid (A B C : Mat 2 F) : kron3 A (mNeg B) C = mNeg (kron3 A B C) := by
  funext i j; simp; grind
theorem kron3_neg_right (A B C : Mat 2 F) : kron3 A B (mNeg C) = mNeg (kron3 A B C) := by
  funext i j; simp; grind
theorem mAdd_neg_cancel_mat {n : Nat} (A : Mat n F) : mAdd A (mNeg A) = mZero n := by
  funext i j; simp
theorem mNeg_add_cancel_mat {n : Nat} (A : Mat n F) : mAdd (mNeg A) A = mZero n := by
  funext i j; simp

theorem pXXI_sq : mMul8 (pXXI (F := F)) pXXI = mId 8 := by
  simp only [pXXI, mMul8_kron3, pX_sq, pI_mul, kron3_id]
theorem pZIX_sq : mMul8 (pZIX (F := F)) pZIX = mId 8 := by
  simp only [pZIX, mMul8_kron3, pZ_sq, pI_mul, pX_sq, kron3_id]
theorem pIZZ_sq : mMul8 (pIZZ (F := F)) pIZZ = mId 8 := by
  simp only [pIZZ, mMul8_kron3, pI_mul, pZ_sq, kron3_id]
theorem pZXZ_sq : mMul8 (pZXZ (F := F)) pZXZ = mId 8 := by
  simp only [pZXZ, mMul8_kron3, pZ_sq, pX_sq, kron3_id]
theorem pXZX_sq : mMul8 (pXZX (F := F)) pXZX = mId 8 := by
  simp only [pXZX, mMul8_kron3, pX_sq, pZ_sq, kron3_id]

theorem anti_XXI_ZIX : mAnti8 (pXXI (F := F)) pZIX = mZero 8 := by
  simp only [mAnti8, pXXI, pZIX, mMul8_kron3, pX_pZ, pZ_pX, mul_pI, pI_mul, kron3_neg_left, mNeg_add_cancel_mat]
theorem anti_XXI_IZZ : mAnti8 (pXXI (F := F)) pIZZ = mZero 8 := by
  simp only [mAnti8, pXXI, pIZZ, mMul8_kron3, pX_pZ, pZ_pX, mul_pI, pI_mul, kron3_neg_mid, mNeg_add_cancel_mat]
theorem anti_ZIX_IZZ : mAnti8 (pZIX (F := F)) pIZZ = mZero 8 := by
  simp only [mAnti8, pZIX, pIZZ, mMul8_kron3, pX_pZ, pZ_pX, mul_pI, pI_mul, kron3_neg_right, mNeg_add_cancel_mat]
theorem anti_XXI_ZXZ : mAnti8 (pXXI (F := F)) pZXZ = mZero 8 := by
  simp only [mAnti8, pXXI, pZXZ, mMul8_kron3, pX_pZ, pZ_pX, pX_sq, mul_pI, pI_mul, kron3_neg_left, mNeg_add_cancel_mat]
theorem anti_XXI_XZX : mAnti8 (pXXI (F := F)) pXZX = mZero 8 := by
  simp only [mAnti8, pXXI, pXZX, mMul8_kron3, pX_pZ, pZ_pX, pX_sq, mul_pI, pI_mul, kron3_neg_mid, mNeg_add_cancel_mat]
theorem anti_ZIX_ZXZ : mAnti8 (pZIX (F := F)) pZXZ = mZero 8 := by
  simp only [mAnti8, pZIX, pZXZ, mMul8_kron3, pX_pZ, pZ_pX, pZ_sq, mul_pI, pI_mul, kron3_neg_right, mNeg_add_cancel_mat]
theorem anti_ZIX_XZX : mAnti8 (pZIX (F := F)) pXZX = mZero 8 := by
  simp only [mAnti8, pZIX, pXZX, mMul8_kron3, pX_pZ, pZ_pX, pX_sq, mul_pI, pI_mul, kron3_neg_left, mAdd_neg_cancel_mat]
theorem anti_IZZ_ZXZ : mAnti8 (pIZZ (F := F)) pZXZ = mZero 8 := by
  simp only [mAnti8, pIZZ, pZXZ, mMul8_kron3, pX_pZ, pZ_pX, pZ_sq, mul_pI, pI_mul, kron3_neg_mid, mAdd_neg_cancel_mat]
theorem anti_IZZ_XZX : mAnti8 (pIZZ (F := F)) pXZX = mZero 8 := by
  simp only [mAnti8, pIZZ, pXZX, mMul8_kron3, pX_pZ, pZ_pX, pZ_sq, mul_pI, pI_mul, kron3_neg_right, mAdd_neg_cancel_mat]
theorem anti_ZXZ_XZX : mAnti8 (pZXZ (F := F)) pXZX = mZero 8 := by
  simp only [mAnti8, pZXZ, pXZX, mMul8_kron3, pX_pZ, pZ_pX, kron3_neg_left, kron3_neg_mid, kron3_neg_right]
  funext i j; simp

/-- McBee 5-parameter operator F = A*XXI + B*ZIX + C*IZZ + U*ZXZ + V*XZX. -/
@[simp] def mcbeeF (A B C U V : F) : Mat 8 F :=
  mAdd (mAdd (mScale A pXXI) (mScale B pZIX))
       (mAdd (mScale C pIZZ) (mAdd (mScale U pZXZ) (mScale V pXZX)))

/-- McBee 5-parameter state rho = (I_8 + F)/8. -/
@[simp] def mcbeeRho (A B C U V : F) : Mat 8 F :=
  mScale ((1 : F) / 8) (mAdd (mId 8) (mcbeeF A B C U V))

/-- General algebraic lemma: if P1..P5 square to I and pairwise anticommute,
    then (a P1 + b P2 + c P3 + u P4 + v P5)^2 = (a^2+b^2+c^2+u^2+v^2) I. -/
theorem clifford5_sq (P1 P2 P3 P4 P5 : Mat 8 F) (a b c u v : F)
    (h1 : mMul8 P1 P1 = mId 8) (h2 : mMul8 P2 P2 = mId 8) (h3 : mMul8 P3 P3 = mId 8)
    (h4 : mMul8 P4 P4 = mId 8) (h5 : mMul8 P5 P5 = mId 8)
    (h12 : mAnti8 P1 P2 = mZero 8) (h13 : mAnti8 P1 P3 = mZero 8)
    (h14 : mAnti8 P1 P4 = mZero 8) (h15 : mAnti8 P1 P5 = mZero 8)
    (h23 : mAnti8 P2 P3 = mZero 8) (h24 : mAnti8 P2 P4 = mZero 8) (h25 : mAnti8 P2 P5 = mZero 8)
    (h34 : mAnti8 P3 P4 = mZero 8) (h35 : mAnti8 P3 P5 = mZero 8)
    (h45 : mAnti8 P4 P5 = mZero 8) :
    let X := mAdd (mAdd (mScale a P1) (mScale b P2))
                  (mAdd (mScale c P3) (mAdd (mScale u P4) (mScale v P5)))
    mMul8 X X = mScale (a ^ 2 + b ^ 2 + c ^ 2 + u ^ 2 + v ^ 2) (mId 8) := by
  intro X
  have e12 : ∀ i j, mMul8 P1 P2 i j + mMul8 P2 P1 i j = 0 := fun i j => congrFun (congrFun h12 i) j
  have e13 : ∀ i j, mMul8 P1 P3 i j + mMul8 P3 P1 i j = 0 := fun i j => congrFun (congrFun h13 i) j
  have e14 : ∀ i j, mMul8 P1 P4 i j + mMul8 P4 P1 i j = 0 := fun i j => congrFun (congrFun h14 i) j
  have e15 : ∀ i j, mMul8 P1 P5 i j + mMul8 P5 P1 i j = 0 := fun i j => congrFun (congrFun h15 i) j
  have e23 : ∀ i j, mMul8 P2 P3 i j + mMul8 P3 P2 i j = 0 := fun i j => congrFun (congrFun h23 i) j
  have e24 : ∀ i j, mMul8 P2 P4 i j + mMul8 P4 P2 i j = 0 := fun i j => congrFun (congrFun h24 i) j
  have e25 : ∀ i j, mMul8 P2 P5 i j + mMul8 P5 P2 i j = 0 := fun i j => congrFun (congrFun h25 i) j
  have e34 : ∀ i j, mMul8 P3 P4 i j + mMul8 P4 P3 i j = 0 := fun i j => congrFun (congrFun h34 i) j
  have e35 : ∀ i j, mMul8 P3 P5 i j + mMul8 P5 P3 i j = 0 := fun i j => congrFun (congrFun h35 i) j
  have e45 : ∀ i j, mMul8 P4 P5 i j + mMul8 P5 P4 i j = 0 := fun i j => congrFun (congrFun h45 i) j
  have s1 : ∀ i j, mMul8 P1 P1 i j = mId 8 i j := fun i j => congrFun (congrFun h1 i) j
  have s2 : ∀ i j, mMul8 P2 P2 i j = mId 8 i j := fun i j => congrFun (congrFun h2 i) j
  have s3 : ∀ i j, mMul8 P3 P3 i j = mId 8 i j := fun i j => congrFun (congrFun h3 i) j
  have s4 : ∀ i j, mMul8 P4 P4 i j = mId 8 i j := fun i j => congrFun (congrFun h4 i) j
  have s5 : ∀ i j, mMul8 P5 P5 i j = mId 8 i j := fun i j => congrFun (congrFun h5 i) j
  simp only [X, mMul8_add_left, mMul8_add_right, mMul8_scale_left, mMul8_scale_right]
  funext i j
  simp only [mAdd, mScale]
  have := e12 i j; have := e13 i j; have := e14 i j; have := e15 i j
  have := e23 i j; have := e24 i j; have := e25 i j
  have := e34 i j; have := e35 i j; have := e45 i j
  rw [s1 i j, s2 i j, s3 i j, s4 i j, s5 i j]
  grind

theorem mcbeeF_sq (A B C U V : F) :
    mMul8 (mcbeeF A B C U V) (mcbeeF A B C U V) =
      mScale (A ^ 2 + B ^ 2 + C ^ 2 + U ^ 2 + V ^ 2) (mId 8) :=
  clifford5_sq pXXI pZIX pIZZ pZXZ pXZX A B C U V
    pXXI_sq pZIX_sq pIZZ_sq pZXZ_sq pXZX_sq
    anti_XXI_ZIX anti_XXI_IZZ anti_XXI_ZXZ anti_XXI_XZX
    anti_ZIX_IZZ anti_ZIX_ZXZ anti_ZIX_XZX
    anti_IZZ_ZXZ anti_IZZ_XZX anti_ZXZ_XZX

/-- Structural bilinearity of spin-flip inner product B(A, B) = Tr(A^T E B E). -/
@[simp] def spinBilin (A B : Mat 8 F) : F :=
  mTr8 (mMul8 (mMul8 (mTrans A) matE) (mMul8 B matE))

theorem lorentzQ_eq_neg_spinBilin (rho : Mat 8 F) : lorentzQ rho = -(spinBilin rho rho) := rfl

theorem spinBilin_add_left (A1 A2 B : Mat 8 F) :
    spinBilin (mAdd A1 A2) B = spinBilin A1 B + spinBilin A2 B := by
  simp only [spinBilin, mTrans_add, mMul8_add_left, mTr8_add]
theorem spinBilin_add_right (A B1 B2 : Mat 8 F) :
    spinBilin A (mAdd B1 B2) = spinBilin A B1 + spinBilin A B2 := by
  simp only [spinBilin, mMul8_add_left, mMul8_add_right, mTr8_add]
theorem spinBilin_scale_left (c : F) (A B : Mat 8 F) :
    spinBilin (mScale c A) B = c * spinBilin A B := by
  simp only [spinBilin, mTrans_scale, mMul8_scale_left, mTr8_scale]
theorem spinBilin_scale_right (c : F) (A B : Mat 8 F) :
    spinBilin A (mScale c B) = c * spinBilin A B := by
  simp only [spinBilin, mMul8_scale_left, mMul8_scale_right, mTr8_scale]

/-- Fast structural evaluation of spinBilin on any two kron3 products. -/
theorem spinBilin_kron3 (A1 B1 C1 A2 B2 C2 : Mat 2 F) :
    spinBilin (kron3 A1 B1 C1) (kron3 A2 B2 C2) =
      mTr2 (mMul2 (mMul2 (mTrans A1) piY) (mMul2 A2 piY)) *
      mTr2 (mMul2 (mMul2 (mTrans B1) piY) (mMul2 B2 piY)) *
      mTr2 (mMul2 (mMul2 (mTrans C1) piY) (mMul2 C2 piY)) := by
  simp only [spinBilin, matE, mTrans_kron3, mMul8_kron3, mTr8_kron3]

theorem spin2_II : mTr2 (mMul2 (mMul2 (mTrans (pI (F := F))) piY) (mMul2 pI piY)) = -2 := by simp; grind
theorem spin2_XX : mTr2 (mMul2 (mMul2 (mTrans (pX (F := F))) piY) (mMul2 pX piY)) = 2 := by simp; grind
theorem spin2_ZZ : mTr2 (mMul2 (mMul2 (mTrans (pZ (F := F))) piY) (mMul2 pZ piY)) = 2 := by simp; grind
theorem spin2_IX : mTr2 (mMul2 (mMul2 (mTrans (pI (F := F))) piY) (mMul2 pX piY)) = 0 := by simp
theorem spin2_IZ : mTr2 (mMul2 (mMul2 (mTrans (pI (F := F))) piY) (mMul2 pZ piY)) = 0 := by simp
theorem spin2_XI : mTr2 (mMul2 (mMul2 (mTrans (pX (F := F))) piY) (mMul2 pI piY)) = 0 := by simp
theorem spin2_XZ : mTr2 (mMul2 (mMul2 (mTrans (pX (F := F))) piY) (mMul2 pZ piY)) = 0 := by simp
theorem spin2_ZI : mTr2 (mMul2 (mMul2 (mTrans (pZ (F := F))) piY) (mMul2 pI piY)) = 0 := by simp
theorem spin2_ZX : mTr2 (mMul2 (mMul2 (mTrans (pZ (F := F))) piY) (mMul2 pX piY)) = 0 := by simp

/-- Structural proof of lorentzQ for McBee's 5-parameter state (compact proof term!). -/
theorem mcbeeRho_lorentzQ (A B C U V : F) :
    lorentzQ (mcbeeRho A B C U V) =
      (1 + A ^ 2 + B ^ 2 + C ^ 2 - U ^ 2 - V ^ 2) / 8 := by
  rw [lorentzQ_eq_neg_spinBilin]
  simp only [mcbeeRho, mcbeeF, ← kron3_id, pXXI, pZIX, pIZZ, pZXZ, pXZX,
             spinBilin_scale_left, spinBilin_scale_right,
             spinBilin_add_left, spinBilin_add_right, spinBilin_kron3,
             spin2_II, spin2_XX, spin2_ZZ,
             spin2_IX, spin2_IZ, spin2_XI, spin2_XZ, spin2_ZI, spin2_ZX]
  grind

theorem mcbeeRho_lorentzQ_boundary (A B C U V : F)
    (hnorm : A ^ 2 + B ^ 2 + C ^ 2 + U ^ 2 + V ^ 2 = 1) :
    lorentzQ (mcbeeRho A B C U V) = (A ^ 2 + B ^ 2 + C ^ 2) / 4 := by
  rw [mcbeeRho_lorentzQ]
  grind

/-! ### Machine-checked classification of all 8 pair-support anticommutation patterns -/

inductive RPauli where
  | I | X | Z
  deriving DecidableEq, Repr

def RPauli.anticomm (a b : RPauli) : Bool :=
  match a, b with
  | .X, .Z => true
  | .Z, .X => true
  | _, _ => false

abbrev RWord3 := RPauli × RPauli × RPauli

def RWord3.anticomm (u v : RWord3) : Bool :=
  xor (xor (u.1.anticomm v.1) (u.2.1.anticomm v.2.1)) (u.2.2.anticomm v.2.2)

@[simp] def rPauliMat : RPauli → Mat 2 F
  | .I => pI
  | .X => pX
  | .Z => pZ

@[simp] def rWordMat (w : RWord3) : Mat 8 F :=
  kron3 (rPauliMat w.1) (rPauliMat w.2.1) (rPauliMat w.2.2)

def pairXXI : RWord3 := (.X, .X, .I)
def pairZIX : RWord3 := (.Z, .I, .X)
def pairIZZ : RWord3 := (.I, .Z, .Z)
def tripZXZ : RWord3 := (.Z, .X, .Z)
def tripXZX : RWord3 := (.X, .Z, .X)

def allXZTriples : List RWord3 :=
  [ (.X, .X, .X), (.X, .X, .Z), (.X, .Z, .X), (.X, .Z, .Z),
    (.Z, .X, .X), (.Z, .X, .Z), (.Z, .Z, .X), (.Z, .Z, .Z) ]

def allowedTriples (pairs : List RWord3) : List RWord3 :=
  allXZTriples.filter (fun t => pairs.all (fun p => RWord3.anticomm p t))

/-- Soundness: exact 8x8 matrix anticommutation for all 3 pairs against ZXZ and XZX. -/
theorem rWord_anticomm_sound_mcbee :
    (mAnti8 (rWordMat (F := F) pairXXI) (rWordMat tripZXZ) = mZero 8) ∧
    (mAnti8 (rWordMat (F := F) pairXXI) (rWordMat tripXZX) = mZero 8) ∧
    (mAnti8 (rWordMat (F := F) pairZIX) (rWordMat tripZXZ) = mZero 8) ∧
    (mAnti8 (rWordMat (F := F) pairZIX) (rWordMat tripXZX) = mZero 8) ∧
    (mAnti8 (rWordMat (F := F) pairIZZ) (rWordMat tripZXZ) = mZero 8) ∧
    (mAnti8 (rWordMat (F := F) pairIZZ) (rWordMat tripXZX) = mZero 8) :=
  ⟨anti_XXI_ZXZ, anti_XXI_XZX, anti_ZIX_ZXZ, anti_ZIX_XZX, anti_IZZ_ZXZ, anti_IZZ_XZX⟩

/-- Universal spin-flip orthogonality for ALL 27 real Pauli strings in {I, X, Z}^3:
    For any real Pauli word W of weight w, Tr(W^T E W E) = (-1)^(3-w) * 8,
    and for distinct words W1 != W2, Tr(W1^T E W2 E) = 0.
    This yields Q = (1 + sum_{w=2} c_W^2 - sum_{w=3} c_W^2) / 8 for all locally PT-invariant
    real LMM states (those supported on {I, X, Z}^3; note that real matrices with even-Y words
    such as (I + YYI)/8 require the complex cSpin2 rules below). -/
def rPauliWeight : RPauli → Nat
  | .I => 0 | .X => 1 | .Z => 1

def rWordWeight (w : RWord3) : Nat :=
  rPauliWeight w.1 + rPauliWeight w.2.1 + rPauliWeight w.2.2

theorem spin_orthog_1q (a b : RPauli) :
    mTr2 (mMul2 (mMul2 (mTrans (rPauliMat (F := F) a)) piY) (mMul2 (rPauliMat b) piY)) =
      if a = b then (if a = .I then -2 else 2) else 0 := by
  cases a <;> cases b <;> (simp; try grind)

theorem spin_orthog_3q (u v : RWord3) :
    mTr8 (mMul8 (mMul8 (mTrans (rWordMat (F := F) u)) matE) (mMul8 (rWordMat v) matE)) =
      if u = v then (if rWordWeight u % 2 = 0 then -8 else 8) else 0 := by
  rcases u with ⟨u1, u2, u3⟩
  rcases v with ⟨v1, v2, v3⟩
  simp only [rWordMat, matE, mTrans_kron3, mMul8_kron3, mTr8_kron3]
  rw [spin_orthog_1q u1 v1, spin_orthog_1q u2 v2, spin_orthog_1q u3 v3]
  by_cases h1 : u1 = v1
  · subst h1
    by_cases h2 : u2 = v2
    · subst h2
      by_cases h3 : u3 = v3
      · subst h3
        cases u1 <;> cases u2 <;> cases u3 <;> (simp [rWordWeight, rPauliWeight]; try grind)
      · simp [h3]
    · simp [h2]
  · simp [h1]

end RealMatrices

/-- All 5 McBee words pairwise anticommute (kernel-checked by decide). -/
theorem mcbee_five_pairwise_anticomm :
    let ws := [pairXXI, pairZIX, pairIZZ, tripZXZ, tripXZX]
    ws.all (fun u => ws.all (fun v => u == v || RWord3.anticomm u v)) = true := by
  decide

/-- Classification of all 8 subsets of {XXI, ZIX, IZZ}. -/
theorem all_eight_pair_patterns_classified :
    (allowedTriples []).length = 8 ∧
    (allowedTriples [pairXXI]).length = 4 ∧
    (allowedTriples [pairZIX]).length = 4 ∧
    (allowedTriples [pairIZZ]).length = 4 ∧
    allowedTriples [pairXXI, pairZIX] = [tripXZX, tripZXZ] ∧
    allowedTriples [pairXXI, pairIZZ] = [tripXZX, tripZXZ] ∧
    allowedTriples [pairZIX, pairIZZ] = [tripXZX, tripZXZ] ∧
    allowedTriples [pairXXI, pairZIX, pairIZZ] = [tripXZX, tripZXZ] := by
  decide

/-! ### Complex numbers and 8x8 complex matrices over any OrderedField -/

structure Complex (F : Type u) where
  re : F
  im : F
  deriving DecidableEq

section ComplexAlgebra

variable {F : Type u} [OrderedField F]

@[simp] def cZero : Complex F := ⟨0, 0⟩
@[simp] def cOne : Complex F := ⟨1, 0⟩
@[simp] def cI : Complex F := ⟨0, 1⟩
@[simp] def cOfReal (x : F) : Complex F := ⟨x, 0⟩
@[simp] def cAdd (z w : Complex F) : Complex F := ⟨z.re + w.re, z.im + w.im⟩
@[simp] def cSub (z w : Complex F) : Complex F := ⟨z.re - w.re, z.im - w.im⟩
@[simp] def cNeg (z : Complex F) : Complex F := ⟨-z.re, -z.im⟩
@[simp] def cConj (z : Complex F) : Complex F := ⟨z.re, -z.im⟩
@[simp] def cMul (z w : Complex F) : Complex F :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
@[simp] def cScale (r : F) (z : Complex F) : Complex F := ⟨r * z.re, r * z.im⟩

abbrev CMat (n : Nat) (F : Type u) := Fin n → Fin n → Complex F

@[simp] def cSum2 (f : Fin 2 → Complex F) : Complex F := cAdd (f f2_0) (f f2_1)
@[simp] def cSum8 (f : Fin 8 → Complex F) : Complex F :=
  cAdd (cAdd (cAdd (f f8_0) (f f8_1)) (cAdd (f f8_2) (f f8_3)))
       (cAdd (cAdd (f f8_4) (f f8_5)) (cAdd (f f8_6) (f f8_7)))

@[simp] def cmId8 : CMat 8 F := fun i j => if i.val = j.val then cOne else cZero
@[simp] def cmAdd8 (A B : CMat 8 F) : CMat 8 F := fun i j => cAdd (A i j) (B i j)
@[simp] def cmSub8 (A B : CMat 8 F) : CMat 8 F := fun i j => cSub (A i j) (B i j)
@[simp] def cmScale8 (r : F) (A : CMat 8 F) : CMat 8 F := fun i j => cScale r (A i j)
@[simp] def cmMul2 (A B : CMat 2 F) : CMat 2 F := fun i j => cSum2 (fun k => cMul (A i k) (B k j))
@[simp] def cmMul8 (A B : CMat 8 F) : CMat 8 F := fun i j => cSum8 (fun k => cMul (A i k) (B k j))
@[simp] def cmTr2 (A : CMat 2 F) : Complex F := cSum2 (fun i => A i i)
@[simp] def cmTr8 (A : CMat 8 F) : Complex F := cSum8 (fun i => A i i)
@[simp] def cmTrans2 (A : CMat 2 F) : CMat 2 F := fun i j => A j i
@[simp] def cmTrans8 (A : CMat 8 F) : CMat 8 F := fun i j => A j i
@[simp] def cmDagger2 (A : CMat 2 F) : CMat 2 F := fun i j => cConj (A j i)
@[simp] def cmDagger8 (A : CMat 8 F) : CMat 8 F := fun i j => cConj (A j i)

@[simp] def cmPtMask (m : Fin 8) (M : CMat 8 F) : CMat 8 F :=
  fun i j =>
    let diff := (i.val ^^^ j.val) &&& m.val
    let i' : Fin 8 := ⟨(i.val ^^^ diff) % 8, Nat.mod_lt _ (by decide)⟩
    let j' : Fin 8 := ⟨(j.val ^^^ diff) % 8, Nat.mod_lt _ (by decide)⟩
    M i' j'

@[simp] def cKron2 (A B : CMat 2 F) : CMat 4 F :=
  fun i j =>
    cMul (A ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩)
         (B ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩)

@[simp] def cKron3 (A B C : CMat 2 F) : CMat 8 F :=
  fun i j =>
    cMul (A ⟨i.val / 4, by omega⟩ ⟨j.val / 4, by omega⟩)
         (cKron2 B C ⟨i.val % 4, by omega⟩ ⟨j.val % 4, by omega⟩)

@[simp] def cpI : CMat 2 F := fun i j => if i.val = j.val then cOne else cZero
@[simp] def cpX : CMat 2 F := fun i j => if i.val = j.val then cZero else cOne
@[simp] def cpY : CMat 2 F := fun i j =>
  if i.val = j.val then cZero else (if i.val = 0 then ⟨0, -1⟩ else ⟨0, 1⟩)
@[simp] def cpZ : CMat 2 F := fun i j =>
  if i.val = j.val then (if i.val = 0 then cOne else ⟨-1, 0⟩) else cZero

@[simp] def cMatE : CMat 8 F := fun i j => cOfReal (matE i j)

@[simp] def cLorentzQ (rho : CMat 8 F) : Complex F :=
  cNeg (cmTr8 (cmMul8 (cmMul8 (cmTrans8 rho) cMatE) (cmMul8 rho cMatE)))

@[simp] def cXXX : CMat 8 F := cKron3 cpX cpX cpX
@[simp] def cYYY : CMat 8 F := cKron3 cpY cpY cpY
@[simp] def cZZZ : CMat 8 F := cKron3 cpZ cpZ cpZ

/-! ### Complex structural Kronecker, trace, and partial-transpose lemmas -/

theorem cmTr8_cKron3 (A B C : CMat 2 F) :
    cmTr8 (cKron3 A B C) = cMul (cmTr2 A) (cMul (cmTr2 B) (cmTr2 C)) := by
  simp; constructor <;> grind

theorem cmMul8_cKron3 (A1 A2 B1 B2 C1 C2 : CMat 2 F) :
    cmMul8 (cKron3 A1 B1 C1) (cKron3 A2 B2 C2) =
      cKron3 (cmMul2 A1 A2) (cmMul2 B1 B2) (cmMul2 C1 C2) := by
  funext i j; simp; constructor <;> grind

theorem cmTr8_add (A B : CMat 8 F) : cmTr8 (cmAdd8 A B) = cAdd (cmTr8 A) (cmTr8 B) := by
  simp; constructor <;> grind
theorem cmTr8_sub (A B : CMat 8 F) : cmTr8 (cmSub8 A B) = cSub (cmTr8 A) (cmTr8 B) := by
  simp; constructor <;> grind
theorem cmTr8_scale (r : F) (A : CMat 8 F) : cmTr8 (cmScale8 r A) = cScale r (cmTr8 A) := by
  simp; constructor <;> grind
theorem cmMul8_add_left (A B C : CMat 8 F) : cmMul8 (cmAdd8 A B) C = cmAdd8 (cmMul8 A C) (cmMul8 B C) := by
  funext i j; simp; constructor <;> grind
theorem cmMul8_add_right (A B C : CMat 8 F) : cmMul8 A (cmAdd8 B C) = cmAdd8 (cmMul8 A B) (cmMul8 A C) := by
  funext i j; simp; constructor <;> grind
theorem cmMul8_sub_left (A B C : CMat 8 F) : cmMul8 (cmSub8 A B) C = cmSub8 (cmMul8 A C) (cmMul8 B C) := by
  funext i j; simp; constructor <;> grind
theorem cmMul8_scale_left (r : F) (A B : CMat 8 F) : cmMul8 (cmScale8 r A) B = cmScale8 r (cmMul8 A B) := by
  funext i j; simp; constructor <;> grind
theorem cmMul8_scale_right (r : F) (A B : CMat 8 F) : cmMul8 A (cmScale8 r B) = cmScale8 r (cmMul8 A B) := by
  funext i j; simp; constructor <;> grind
theorem cmId8_eq_cKron3 : cmId8 (F := F) = cKron3 cpI cpI cpI := by
  funext i j; revert i j
  refine fin8_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin8_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

theorem cmPtMask_add (m : Fin 8) (A B : CMat 8 F) :
    cmPtMask m (cmAdd8 A B) = cmAdd8 (cmPtMask m A) (cmPtMask m B) := rfl
theorem cmPtMask_scale (m : Fin 8) (r : F) (A : CMat 8 F) :
    cmPtMask m (cmScale8 r A) = cmScale8 r (cmPtMask m A) := rfl

theorem cmPtMask_cKron3 (m : Fin 8) (A B C : CMat 2 F) :
    cmPtMask m (cKron3 A B C) =
      cKron3 (if m.val &&& 4 ≠ 0 then cmTrans2 A else A)
             (if m.val &&& 2 ≠ 0 then cmTrans2 B else B)
             (if m.val &&& 1 ≠ 0 then cmTrans2 C else C) := by
  funext i j
  dsimp only [cmPtMask, cKron3, cKron2]
  have eA : A ⟨(i.val ^^^ ((i.val ^^^ j.val) &&& m.val)) % 8 / 4, by omega⟩
              ⟨(j.val ^^^ ((i.val ^^^ j.val) &&& m.val)) % 8 / 4, by omega⟩ =
            (if m.val &&& 4 ≠ 0 then cmTrans2 A else A) ⟨i.val / 4, by omega⟩ ⟨j.val / 4, by omega⟩ := by
    split <;> rename_i h
    · dsimp only [cmTrans2]; congr 1; exact Fin.ext (pt_idx_A1 m i j h); exact Fin.ext (pt_idx_A2 m i j h)
    · congr 1; exact Fin.ext (pt_idx_A3 m i j h); exact Fin.ext (pt_idx_A4 m i j h)
  have eB : B ⟨(i.val ^^^ ((i.val ^^^ j.val) &&& m.val)) % 8 % 4 / 2, by omega⟩
              ⟨(j.val ^^^ ((i.val ^^^ j.val) &&& m.val)) % 8 % 4 / 2, by omega⟩ =
            (if m.val &&& 2 ≠ 0 then cmTrans2 B else B) ⟨i.val % 4 / 2, by omega⟩ ⟨j.val % 4 / 2, by omega⟩ := by
    split <;> rename_i h
    · dsimp only [cmTrans2]; congr 1; exact Fin.ext (pt_idx_B1 m i j h); exact Fin.ext (pt_idx_B2 m i j h)
    · congr 1; exact Fin.ext (pt_idx_B3 m i j h); exact Fin.ext (pt_idx_B4 m i j h)
  have eC : C ⟨(i.val ^^^ ((i.val ^^^ j.val) &&& m.val)) % 8 % 4 % 2, by omega⟩
              ⟨(j.val ^^^ ((i.val ^^^ j.val) &&& m.val)) % 8 % 4 % 2, by omega⟩ =
            (if m.val &&& 1 ≠ 0 then cmTrans2 C else C) ⟨i.val % 4 % 2, by omega⟩ ⟨j.val % 4 % 2, by omega⟩ := by
    split <;> rename_i h
    · dsimp only [cmTrans2]; congr 1; exact Fin.ext (pt_idx_C1 m i j h); exact Fin.ext (pt_idx_C2 m i j h)
    · congr 1; exact Fin.ext (pt_idx_C3 m i j h); exact Fin.ext (pt_idx_C4 m i j h)
  rw [eA, eB, eC]

theorem cmTrans2_cpI : cmTrans2 (cpI (F := F)) = cpI := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
theorem cmTrans2_cpX : cmTrans2 (cpX (F := F)) = cpX := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
theorem cmTrans2_cpZ : cmTrans2 (cpZ (F := F)) = cpZ := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp
theorem cmTrans2_cpY : cmTrans2 (cpY (F := F)) = fun i j => cNeg (cpY i j) := by
  funext i j; revert i j; refine fin2_all ?_ ?_ <;> refine fin2_all ?_ ?_ <;> simp

@[simp] def cpiY : CMat 2 F := fun i j => cOfReal (piY i j)

theorem cMatE_eq_cKron3 : cMatE (F := F) = cKron3 cpiY cpiY cpiY := by
  funext i j; simp [cMatE, matE, cpiY, kron3, kron12, kron2, cKron3, cKron2, cOfReal, cMul]

@[simp] def cSpinBilin (A B : CMat 8 F) : Complex F :=
  cmTr8 (cmMul8 (cmMul8 (cmTrans8 A) cMatE) (cmMul8 B cMatE))

theorem cLorentzQ_eq_neg_cSpinBilin (rho : CMat 8 F) :
    cLorentzQ rho = cNeg (cSpinBilin rho rho) := rfl

theorem cSpinBilin_add_left (A1 A2 B : CMat 8 F) :
    cSpinBilin (cmAdd8 A1 A2) B = cAdd (cSpinBilin A1 B) (cSpinBilin A2 B) := by
  have ht : cmTrans8 (cmAdd8 A1 A2) = cmAdd8 (cmTrans8 A1) (cmTrans8 A2) := rfl
  simp only [cSpinBilin, ht, cmMul8_add_left, cmTr8_add]
theorem cSpinBilin_add_right (A B1 B2 : CMat 8 F) :
    cSpinBilin A (cmAdd8 B1 B2) = cAdd (cSpinBilin A B1) (cSpinBilin A B2) := by
  simp only [cSpinBilin, cmMul8_add_left, cmMul8_add_right, cmTr8_add]
theorem cSpinBilin_scale_left (r : F) (A B : CMat 8 F) :
    cSpinBilin (cmScale8 r A) B = cScale r (cSpinBilin A B) := by
  have ht : cmTrans8 (cmScale8 r A) = cmScale8 r (cmTrans8 A) := rfl
  simp only [cSpinBilin, ht, cmMul8_scale_left, cmTr8_scale]
theorem cSpinBilin_scale_right (r : F) (A B : CMat 8 F) :
    cSpinBilin A (cmScale8 r B) = cScale r (cSpinBilin A B) := by
  simp only [cSpinBilin, cmMul8_scale_left, cmMul8_scale_right, cmTr8_scale]

theorem cSpinBilin_cKron3 (A1 B1 C1 A2 B2 C2 : CMat 2 F) :
    cSpinBilin (cKron3 A1 B1 C1) (cKron3 A2 B2 C2) =
      cMul (cmTr2 (cmMul2 (cmMul2 (cmTrans2 A1) cpiY) (cmMul2 A2 cpiY)))
        (cMul (cmTr2 (cmMul2 (cmMul2 (cmTrans2 B1) cpiY) (cmMul2 B2 cpiY)))
              (cmTr2 (cmMul2 (cmMul2 (cmTrans2 C1) cpiY) (cmMul2 C2 cpiY)))) := by
  have ht : cmTrans8 (cKron3 A1 B1 C1) = cKron3 (cmTrans2 A1) (cmTrans2 B1) (cmTrans2 C1) := rfl
  simp only [cSpinBilin, ht, cMatE_eq_cKron3, cmMul8_cKron3, cmTr8_cKron3]

theorem cSpin2_II : cmTr2 (cmMul2 (cmMul2 (cmTrans2 (cpI (F := F))) cpiY) (cmMul2 cpI cpiY)) = cOfReal (-2) := by simp; grind
theorem cSpin2_XX : cmTr2 (cmMul2 (cmMul2 (cmTrans2 (cpX (F := F))) cpiY) (cmMul2 cpX cpiY)) = cOfReal 2 := by simp; grind
theorem cSpin2_YY : cmTr2 (cmMul2 (cmMul2 (cmTrans2 (cpY (F := F))) cpiY) (cmMul2 cpY cpiY)) = cOfReal 2 := by simp; grind
theorem cSpin2_ZZ : cmTr2 (cmMul2 (cmMul2 (cmTrans2 (cpZ (F := F))) cpiY) (cmMul2 cpZ cpiY)) = cOfReal 2 := by simp; grind
theorem cSpin2_IX : cmTr2 (cmMul2 (cmMul2 (cmTrans2 (cpI (F := F))) cpiY) (cmMul2 cpX cpiY)) = cZero := by simp
theorem cSpin2_IY : cmTr2 (cmMul2 (cmMul2 (cmTrans2 (cpI (F := F))) cpiY) (cmMul2 cpY cpiY)) = cZero := by simp
theorem cSpin2_IZ : cmTr2 (cmMul2 (cmMul2 (cmTrans2 (cpI (F := F))) cpiY) (cmMul2 cpZ cpiY)) = cZero := by simp
theorem cSpin2_XI : cmTr2 (cmMul2 (cmMul2 (cmTrans2 (cpX (F := F))) cpiY) (cmMul2 cpI cpiY)) = cZero := by simp
theorem cSpin2_XY : cmTr2 (cmMul2 (cmMul2 (cmTrans2 (cpX (F := F))) cpiY) (cmMul2 cpY cpiY)) = cZero := by simp
theorem cSpin2_XZ : cmTr2 (cmMul2 (cmMul2 (cmTrans2 (cpX (F := F))) cpiY) (cmMul2 cpZ cpiY)) = cZero := by simp
theorem cSpin2_YI : cmTr2 (cmMul2 (cmMul2 (cmTrans2 (cpY (F := F))) cpiY) (cmMul2 cpI cpiY)) = cZero := by simp
theorem cSpin2_YX : cmTr2 (cmMul2 (cmMul2 (cmTrans2 (cpY (F := F))) cpiY) (cmMul2 cpX cpiY)) = cZero := by simp
theorem cSpin2_YZ : cmTr2 (cmMul2 (cmMul2 (cmTrans2 (cpY (F := F))) cpiY) (cmMul2 cpZ cpiY)) = cZero := by simp
theorem cSpin2_ZI : cmTr2 (cmMul2 (cmMul2 (cmTrans2 (cpZ (F := F))) cpiY) (cmMul2 cpI cpiY)) = cZero := by simp
theorem cSpin2_ZX : cmTr2 (cmMul2 (cmMul2 (cmTrans2 (cpZ (F := F))) cpiY) (cmMul2 cpX cpiY)) = cZero := by simp
theorem cSpin2_ZY : cmTr2 (cmMul2 (cmMul2 (cmTrans2 (cpZ (F := F))) cpiY) (cmMul2 cpY cpiY)) = cZero := by simp

end ComplexAlgebra

end Rank4PPT
