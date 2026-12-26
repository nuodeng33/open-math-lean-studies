module

public import TR03.Cofactors
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Residual projection on the original index type. Keeping the zero rows
simplifies the induction on the cofactor array. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Cof
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Sq ι} {C : Finset ι} {r : ℕ}

theorem residual_data (h : Projection P) (hc : (principal P C).det ≠ 0) :
    Projection (residual P C) ∧ residual P C * P = residual P C ∧
      residual P C * inc C = 0 := by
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
  exact ⟨⟨hr,he⟩,ha,hk⟩

theorem residual_trace (h : Projection P) (hc : minor P C ≠ 0) :
    (residual P C).trace = P.trace - C.card := by
  rw [← contract_trace h hc,contract,← sandwich,Matrix.mul_assoc,trace_mul_comm,
    Matrix.mul_assoc,remaining hc]

theorem vanishes (h : Projection P) (hc : minor P C ≠ 0) {i : ι} (hi : i ∈ C) (j : ι) :
    residual P C j i = 0 := by
  have hv := (residual_data h hc).2.2
  rw [right_inc] at hv
  exact congrArg (fun M => M j ⟨i,hi⟩) hv

theorem col_residual (h : Projection P) (hc : minor P C ≠ 0) (i : ι) :
    col P C i = minor P C * residual P C i i := by
  rw [col]
  split
  · next hi => rw [vanishes h hc hi,mul_zero]
  · next hi => exact minor_one hc ⟨i,mem_compl.mpr hi⟩

theorem col_vector (h : Projection P) (ht : P.trace = (C.card:ℝ)+1) :
    ∃ x : ι → ℝ, P *ᵥ x = x ∧ ∀ i, col P C i = minor P C * x i ^ 2 := by
  by_cases hc : minor P C = 0
  · refine ⟨0,Matrix.mulVec_zero _,fun i => ?_⟩
    have hv : minor P (insert i C) = 0 := singular_extension h.psd hc (subset_insert _ _)
    simp [col,hv,hc]
  obtain ⟨hr,he,_⟩ := residual_data h hc
  have ht' : (residual P C).trace = 1 := by rw [residual_trace h hc,ht]; ring
  obtain ⟨x,hx,hy⟩ := hr.unit (by linarith)
  obtain ⟨hs,hu,_⟩ := hr.peel x hx hy
  have hu' := sub_eq_zero.mp (hs.zero (by linarith))
  have he' : P * residual P C = residual P C := by
    have hh := congrArg Matrix.transpose he
    rwa [transpose_mul,h.symm,hr.symm] at hh
  refine ⟨x,?_,fun i => ?_⟩
  · calc
      P *ᵥ x = P *ᵥ ((residual P C) *ᵥ x) := by rw [hy]
      _ = x := by rw [mulVec_mulVec,he',hy]
  rw [col_residual h hc,hu',vecMulVec_apply,pow_two]

theorem minor_avoids (h : Projection P) (hc : minor P C ≠ 0)
    {S : Finset ι} {i : ι} (hi : i ∈ C) (hs : i ∈ S) : minor (residual P C) S = 0 := by
  by_contra he
  have hx := (principal_psd (residual_data h hc).1.psd S).posDef_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr he))
  exact (lt_irrefl (0:ℝ)) ((hx.diag_pos (i := ⟨i,hs⟩)).trans_eq (vanishes h hc hi i))

omit [Fintype ι] in
theorem one_cut {i : ι} (hc : minor P {i} ≠ 0) {S : Finset ι} (hi : i ∉ S) :
    minor P (insert i S) = minor P {i} * minor (residual P {i}) S := by
  refine extend_minor hc (Subtype.val : ↥S → ι) Subtype.val_injective ?_ _ ?_
  · intro j
    exact fun hh => hi ((mem_singleton.mp hh) ▸ j.property)
  intro j
  simp

end TR03.Cof
