import SevenDirectStageHelpers

open Lean Elab Tactic

/-- Run the prescribed normalization tactic, then use ring only when
    normalization really leaves a proof goal. This does not suppress lints
    or alter the proof obligations. -/
elab "seven_norm_then_ring " t:tactic : tactic => do
  evalTactic t
  unless (← getGoals).isEmpty do
    evalTactic (← `(tactic| all_goals ring))

namespace ChapterSixVolume

theorem seven_norm_then_ring_closed (x : ℝ) : x + 0 = x := by
  seven_norm_then_ring norm_num

theorem seven_norm_then_ring_open (x y : ℝ) :
    ((2 : ℝ) + 3) * (x + y) = 5 * x + 5 * y := by
  seven_norm_then_ring norm_num

#print axioms seven_norm_then_ring_closed
#print axioms seven_norm_then_ring_open

end ChapterSixVolume
