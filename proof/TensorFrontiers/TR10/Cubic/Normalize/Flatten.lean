module

public import TensorFrontiers.TR10.Cubic.Normalize.Input

/-! A full flattening recovers each square by coefficients read from a fixed minor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Normalize

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

variable {row : κ → ι} {col : κ → ι × ι} {T : Cube ι}
  {w : κ → ℂ} {q : κ → ι → ℂ}

def left (row : κ → ι) (w : κ → ℂ) (q : κ → ι → ℂ) : Matrix κ κ ℂ :=
  Matrix.of fun j k => w k * q k (row j)

def right (col : κ → ι × ι) (q : κ → ι → ℂ) : Matrix κ κ ℂ :=
  Matrix.of fun j k => sq (q j) (col k).1 (col k).2

def slices (row : κ → ι) (T : Cube ι) (a b : ι) : κ → ℂ :=
  fun j => T (row j) a b

def fits (row : κ → ι) (T : Cube ι) (Q : ι → ι → ℂ) : Prop :=
  ∃ u : κ → ℂ, ∀ a b, Q a b = u ⬝ᵥ slices row T a b

def restrict (col : κ → ι × ι) (Q : ι → ι → ℂ) : κ → ℂ :=
  fun k => Q (col k).1 (col k).2

omit [DecidableEq κ] in
theorem factor (row : κ → ι) (col : κ → ι × ι) (w : κ → ℂ) (q : κ → ι → ℂ) :
    sample row col (cubes w q) = left row w q * right col q := by
  ext j k
  simp only [sample, of_apply, cubes, tri, Matrix.mul_apply, left, right, sq, mul_assoc]

omit [DecidableEq κ] in
theorem slice_eq (row : κ → ι) (w : κ → ℂ) (q : κ → ι → ℂ) (a b : ι) :
    slices row (cubes w q) a b = left row w q *ᵥ fun j => sq (q j) a b := by
  funext j
  simp only [slices, cubes, tri, mulVec, dotProduct, left, of_apply, sq, mul_assoc]

theorem reg_left (h : (sample row col (cubes w q)).det ≠ 0) :
    (left row w q).det ≠ 0 := by
  rw [factor, Matrix.det_mul] at h
  exact left_ne_zero_of_mul h

theorem reg_right (h : (sample row col (cubes w q)).det ≠ 0) :
    (right col q).det ≠ 0 := by
  rw [factor, Matrix.det_mul] at h
  exact right_ne_zero_of_mul h

theorem nonzero (h : (sample row col (cubes w q)).det ≠ 0) (j : κ) : q j ≠ 0 := by
  intro he
  apply reg_right h
  apply Matrix.det_eq_zero_of_row_eq_zero j
  intro k
  simp [right, sq, he]

theorem distinct (h : (sample row col (cubes w q)).det ≠ 0) :
    Function.Injective q := by
  intro i j he
  by_contra hij
  apply reg_right h
  apply Matrix.det_zero_of_row_eq hij
  funext k
  simp [right, he]

theorem fits_sq (h : (sample row col (cubes w q)).det ≠ 0) (j : κ) :
    fits row (cubes w q) (sq (q j)) := by
  let L := left row w q
  have hl := Matrix.nonsing_inv_mul L (isUnit_iff_ne_zero.mpr (reg_left h))
  refine ⟨L⁻¹.row j, ?_⟩
  intro a b
  rw [slice_eq, dotProduct_mulVec]
  change _ = L⁻¹.row j ᵥ* L ⬝ᵥ _
  rw [← Matrix.single_one_vecMul, Matrix.vecMul_vecMul, hl, Matrix.vecMul_one,
    single_dotProduct]
  simp

omit [DecidableEq κ] in
theorem fits.sub_smul {U V : ι → ι → ℂ} (h : fits row T U) (k : fits row T V)
    (a : ℂ) : fits row T (a • (U - V)) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := k
  refine ⟨a • (u - v), ?_⟩
  intro i j
  simp only [Pi.smul_apply, Pi.sub_apply, hu, hv, smul_dotProduct, sub_dotProduct]

omit [DecidableEq κ] in
theorem fits.mem {Q : ι → ι → ℂ} (h : fits row T Q) :
    Q ∈ Submodule.span ℂ (Set.range T) := by
  obtain ⟨u, hu⟩ := h
  have he : Q = ∑ j, u j • T (row j) := by
    funext i k
    simp only [hu, dotProduct, slices, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨row j, rfl⟩)

theorem fits.recover {Q : ι → ι → ℂ} (h : fits row T Q)
    (hr : (sample row col T).det ≠ 0) (a b : ι) :
    Q a b = (restrict col Q ᵥ* (sample row col T)⁻¹) ⬝ᵥ slices row T a b := by
  obtain ⟨u, hu⟩ := h
  have he : restrict col Q = u ᵥ* sample row col T := by
    funext j
    exact hu _ _
  rw [he, vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hr),
    vecMul_one, hu]


end TensorFrontiers.TR10.Cubic.Normalize
