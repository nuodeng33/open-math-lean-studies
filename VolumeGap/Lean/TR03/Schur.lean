module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Positivity

/-!
Real coordinate selection and the exact complementary precision identity.
All principal inverses used here have positive determinants.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Matrix Finset
namespace TR03

abbrev Sq (ι : Type*) := Matrix ι ι ℝ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def inc (I : Finset ι) : Matrix ι (↥I) ℝ :=
  Matrix.of fun i j => if i = j.val then 1 else 0

def principal (K : Sq ι) (I : Finset ι) : Sq (↥I) := K.submatrix Subtype.val Subtype.val

def residual (K : Sq ι) (I : Finset ι) : Sq ι :=
  K - K.submatrix id Subtype.val * (principal K I)⁻¹ * K.submatrix Subtype.val id

def err (K : Sq ι) (I : Finset ι) := (residual K I).trace

omit [Fintype ι] [DecidableEq ι] in
theorem pos_principal {K : Sq ι} (hK : K.PosDef) (I : Finset ι) :
    (principal K I).PosDef :=
  hK.submatrix Subtype.val_injective

theorem right_inc (K : Sq ι) (I : Finset ι) :
    K * inc I = K.submatrix id Subtype.val := by
  ext i j
  simp [Matrix.mul_apply,inc,mul_ite]

theorem left_inc (K : Sq ι) (I : Finset ι) :
    (inc I)ᵀ * K = K.submatrix Subtype.val id := by
  ext i j
  simp [Matrix.mul_apply,inc,Function.swap,ite_mul]

theorem sandwich (K : Sq ι) (I : Finset ι) :
    (inc I)ᵀ * K * inc I = principal K I := by
  rw [left_inc]
  ext i j
  simp [principal,Matrix.mul_apply,inc,mul_ite]

theorem split_identity (I : Finset ι) :
    inc I * (inc I)ᵀ + inc Iᶜ * (inc Iᶜ)ᵀ = 1 := by
  have h (S : Finset ι) (i j : ι) :
      (inc S * (inc S)ᵀ) i j = ∑ k ∈ S, (if i = k then (1:ℝ) else 0) *
        (if j = k then 1 else 0) := by
    rw [Matrix.mul_apply,← Finset.sum_attach S]
    rfl
  ext i j
  rw [Matrix.add_apply,h,h,sum_add_sum_compl]
  simp [Matrix.one_apply]

theorem inc_orth (I : Finset ι) : (inc I)ᵀ * inc Iᶜ = 0 := by
  ext i j
  have h : i.val ≠ j.val := fun he => (mem_compl.mp j.property) (he ▸ i.property)
  simp [Matrix.mul_apply,inc,Function.swap,Ne.symm h]

theorem inc_isometry (I : Finset ι) : (inc I)ᵀ * inc I = 1 := by
  ext i j
  simp [Matrix.mul_apply,inc,Function.swap,Matrix.one_apply,eq_comm]

theorem residual_eq (K : Sq ι) (I : Finset ι) :
    residual K I = K - K * inc I * (principal K I)⁻¹ * ((inc I)ᵀ * K) := by
  rw [right_inc,left_inc]
  rfl

theorem kills {K : Sq ι} (hK : K.PosDef) (I : Finset ι) :
    residual K I * inc I = 0 := by
  rw [residual_eq,Matrix.sub_mul,Matrix.mul_assoc _ ((inc I)ᵀ * K),sandwich,
    Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (pos_principal hK I).det_pos.ne'),
    Matrix.mul_one,sub_self]

theorem on_remaining {K : Sq ι} (hK : K.PosDef) (I : Finset ι) :
    residual K I * (inc Iᶜ * (inc Iᶜ)ᵀ) = residual K I := by
  rw [eq_sub_of_add_eq ((add_comm _ _).trans (split_identity I)),Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc,kills hK,Matrix.zero_mul,sub_zero]

theorem cancels {K : Sq ι} (hK : K.PosDef) (I : Finset ι) :
    residual K I * K⁻¹ * inc Iᶜ = inc Iᶜ := by
  have hu := Matrix.mul_nonsing_inv K (isUnit_iff_ne_zero.mpr hK.det_pos.ne')
  rw [residual_eq,Matrix.sub_mul,hu,Matrix.mul_assoc _ ((inc I)ᵀ * K),
    Matrix.mul_assoc (inc I)ᵀ K,hu,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_assoc _ (inc I)ᵀ,inc_orth,Matrix.mul_zero,sub_zero]

theorem precision_block {K : Sq ι} (hK : K.PosDef) (I : Finset ι) :
    (principal K⁻¹ Iᶜ)⁻¹ = (inc Iᶜ)ᵀ * residual K I * inc Iᶜ := by
  apply inv_eq_left_inv
  rw [← sandwich,Matrix.mul_assoc,← Matrix.mul_assoc (inc Iᶜ),← Matrix.mul_assoc (inc Iᶜ),
    ← Matrix.mul_assoc,Matrix.mul_assoc (inc Iᶜ)ᵀ, ← Matrix.mul_assoc (residual K I), on_remaining hK]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (residual K I),cancels hK,inc_isometry]

/-- The exact objective in the problem equals the inverse trace on the
unobserved indices, for the same matrix and the same selection. -/
theorem schur {K : Sq ι} (hK : K.PosDef) (I : Finset ι) :
    err K I = ((principal K⁻¹ Iᶜ)⁻¹).trace := by
  rw [err,precision_block hK,Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc,on_remaining hK]

theorem error_nonneg {K : Sq ι} (hK : K.PosDef) (I : Finset ι) : 0 ≤ err K I := by
  rw [schur hK]
  exact (pos_principal hK.inv Iᶜ).inv.posSemidef.trace_nonneg

theorem error_pos {K : Sq ι} (hK : K.PosDef) {I : Finset ι} (hI : Iᶜ.Nonempty) :
    0 < err K I := by
  let _ : Nonempty (↥(Iᶜ : Finset ι)) := hI.to_subtype
  rw [schur hK]
  exact (pos_principal hK.inv Iᶜ).inv.trace_pos

end TR03
