module

public import TR03.Projection
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-! Schur elimination within a projection. The remaining principal block
is itself a projection and its trace decreases by exactly the number removed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Sq ι} {C : Finset ι}

def contract (P : Sq ι) (C : Finset ι) := principal (residual P C) Cᶜ

omit [Fintype ι] [DecidableEq ι] in
theorem principal_psd (h : P.PosSemidef) (C : Finset ι) :
    (principal P C).PosSemidef := h.submatrix _

omit [Fintype ι] in
theorem singular_extension (h : P.PosSemidef) (hc : (principal P C).det = 0)
    {I : Finset ι} (hI : C ⊆ I) : (principal P I).det = 0 := by
  by_contra hi
  have hp := (principal_psd h I).posDef_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hi))
  let e (i : C) : I := ⟨i.val,hI i.property⟩
  have he : Function.Injective e := fun _ _ h' => Subtype.ext (congrArg (fun j : I => j.val) h')
  exact (hp.submatrix he).det_pos.ne' hc

theorem remaining (hc : (principal P C).det ≠ 0) :
    residual P C * (inc Cᶜ * (inc Cᶜ)ᵀ) = residual P C := by
  have hk : residual P C * inc C = 0 := by
    rw [residual_eq,Matrix.sub_mul,Matrix.mul_assoc _ ((inc C)ᵀ * P),sandwich,
      Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hc),
      Matrix.mul_one,sub_self]
  rw [eq_sub_of_add_eq ((add_comm _ _).trans (split_identity C)),Matrix.mul_sub,Matrix.mul_one,
    ← Matrix.mul_assoc,hk,Matrix.zero_mul,sub_zero]

theorem contract_proj (h : Projection P) (hc : (principal P C).det ≠ 0) :
    Projection (contract P C) := by
  let U := inc C
  let A := principal P C
  have hs : Aᵀ = A := by
    dsimp only [A]
    rw [← sandwich,transpose_mul,transpose_mul,transpose_transpose,h.symm,Matrix.mul_assoc]
  have hr : (residual P C)ᵀ = residual P C := by
    rw [residual_eq]
    change (P - P * U * A⁻¹ * (Uᵀ * P))ᵀ = _
    simp only [transpose_sub,transpose_mul,transpose_nonsing_inv,hs,h.symm,transpose_transpose,
      Matrix.mul_assoc]
    rfl
  have ha : residual P C * P = residual P C := by
    rw [residual_eq,Matrix.sub_mul,h.idem,Matrix.mul_assoc _ ((inc C)ᵀ * P),
      Matrix.mul_assoc (inc C)ᵀ,h.idem]
  have hk : residual P C * inc C = 0 := by
    rw [residual_eq,Matrix.sub_mul,Matrix.mul_assoc _ ((inc C)ᵀ * P),sandwich,
      Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hc),
      Matrix.mul_one,sub_self]
  have he : residual P C * residual P C = residual P C := by
    nth_rw 2 [residual_eq]
    rw [Matrix.mul_sub,ha,← Matrix.mul_assoc (residual P C),← Matrix.mul_assoc (residual P C),
      ← Matrix.mul_assoc (residual P C),ha,hk,Matrix.zero_mul,Matrix.zero_mul,sub_zero]
  rw [contract,← sandwich]
  constructor
  · rw [transpose_mul,transpose_mul,hr,transpose_transpose,Matrix.mul_assoc]
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (inc Cᶜ),← Matrix.mul_assoc (inc Cᶜ),
    ← Matrix.mul_assoc,Matrix.mul_assoc (inc Cᶜ)ᵀ,← Matrix.mul_assoc (residual P C),
    remaining hc,← Matrix.mul_assoc,Matrix.mul_assoc (inc Cᶜ)ᵀ,he]

theorem contract_trace (h : Projection P) (hc : (principal P C).det ≠ 0) :
    (contract P C).trace = P.trace - C.card := by
  rw [contract,← sandwich,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,remaining hc,
    residual_eq,trace_sub,trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc (inc C)ᵀ P,h.idem,sandwich,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hc),trace_one,Fintype.card_coe]

end TR03
