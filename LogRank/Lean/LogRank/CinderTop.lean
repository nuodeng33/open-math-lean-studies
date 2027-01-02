module

public import LogRank.JadeInput

/-! A nonempty suffix cannot contribute to any row of maximal length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Cinder

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev

variable {Z : Type} [Fintype Z] {d : ℕ}
    {u : Coef Z d} {P H C : Op Z d} {η : ℝ}

theorem top_read (u x : Coef Z d) (hx : x (empty Z d) = 0)
    (w : Key Z d) (hw : w.val.length = d) :
    (kernel u *ᵥ x) w = 0 := by
  rw [kernel,← mulVec_mulVec,← mulVec_mulVec,up_read]
  apply mul_eq_zero_of_right
  rw [mulVec,dotProduct]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : i = empty Z d
  · rw [up_read,hi,hx,mul_zero,mul_zero]
  have ht : d < w.val.length + i.val.length := by
    have hpos : i.val.length ≠ 0 := fun h => hi (Subtype.ext (List.length_eq_zero_iff.mp h))
    omega
  rw [hankel,of_apply,merge_zero_long w i ht]
  simp

theorem top_zero (he : kernel u * C = H) (D : Op Z d)
    (hz : ∀ i, (C * D) (empty Z d) i = 0) (w i : Key Z d) (hw : w.val.length = d) :
    (H * D) w i = 0 := by
  rw [← he,Matrix.mul_assoc]
  exact top_read u ((C * D).col i) (hz i) w hw

end LogRank.Cinder
