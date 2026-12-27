import JetWords.Segments
import JetWords.CaseV00.Data
namespace JetWords.CaseV00
open ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

private def candidate1 := before m xs sevenConeOps 192

noncomputable def s24 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``start candidate1 0 24)

private theorem local24 : block m xs sevenConeOps 0 24 start = s24 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked24 : before m xs sevenConeOps 24 = s24 :=
  join (by rfl : before m xs sevenConeOps 0 = start) local24

noncomputable def s48 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s24 candidate1 24 24)

private theorem local48 : block m xs sevenConeOps 24 24 s24 = s48 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked48 : before m xs sevenConeOps 48 = s48 :=
  join checked24 local48

noncomputable def s72 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s48 candidate1 48 24)

private theorem local72 : block m xs sevenConeOps 48 24 s48 = s72 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked72 : before m xs sevenConeOps 72 = s72 :=
  join checked48 local72

noncomputable def s96 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s72 candidate1 72 24)

private theorem local96 : block m xs sevenConeOps 72 24 s72 = s96 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked96 : before m xs sevenConeOps 96 = s96 :=
  join checked72 local96

noncomputable def s120 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s96 candidate1 96 24)

private theorem local120 : block m xs sevenConeOps 96 24 s96 = s120 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked120 : before m xs sevenConeOps 120 = s120 :=
  join checked96 local120

noncomputable def s144 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s120 candidate1 120 24)

private theorem local144 : block m xs sevenConeOps 120 24 s120 = s144 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked144 : before m xs sevenConeOps 144 = s144 :=
  join checked120 local144

noncomputable def s168 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s144 candidate1 144 24)

private theorem local168 : block m xs sevenConeOps 144 24 s144 = s168 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked168 : before m xs sevenConeOps 168 = s168 :=
  join checked144 local168

noncomputable def s192 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s168 candidate1 168 24)

private theorem local192 : block m xs sevenConeOps 168 24 s168 = s192 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked192 : before m xs sevenConeOps 192 = s192 :=
  join checked168 local192

#print axioms checked192
end JetWords.CaseV00
