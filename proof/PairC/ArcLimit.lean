module

public import PairC.ArcContinuous

/-! PAIR-CHARTS. Every auxiliary coordinate remains free along the singular limit, including the last two residuals. -/
@[expose] public section
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
noncomputable section

namespace Arc
open Turn
variable (y : Data)

lemma W_zero (hr : r y ≠ 0) : W y 0 = s y := by
  rw [W,near_zero,far_zero,limit_zero,k]
  field_simp

lemma R_zero (hr : r y ≠ 0) : R y 0 = R₀ y := by
  simp [R,R₀,W_zero y hr]

lemma move_zero (hin : atInfinity y) (hr : r y ≠ 0) : move y 0 = y := by
  obtain ⟨hh,hg,hu,hv⟩ := hin
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change moveBase y 0 = _
    ext i
    fin_cases i <;> simp [moveBase,hh,hg,hu,hv]
  · change moveAux y 0 = _
    ext i
    fin_cases i <;> simp [moveAux,j,near_zero,W_zero y hr,r,s]
  change moveSix y 0 = _
  ext i
  fin_cases i <;> simp [moveSix,near_zero,W_zero y hr,R_zero y hr,L₁,L₂,L₃]
  ring

lemma move_ct : ContinuousAt (move y) 0 := by
  have hu := U₁_ct y
  have hv := U₂_ct y
  have hw := W_ct y
  have hr := R_ct y
  have hp := P_ct y
  unfold move
  apply ContinuousAt.prodMk
  · apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> simp [moveBase] <;> fun_prop
  apply ContinuousAt.prodMk
  · apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> simp [moveAux] <;> fun_prop
  apply continuousAt_pi.mpr
  intro i
  fin_cases i <;> simp [moveSix] <;> fun_prop

end Arc

end
end MultiplicationBudget.PairC
