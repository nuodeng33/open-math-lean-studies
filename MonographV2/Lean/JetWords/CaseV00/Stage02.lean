import JetWords.Segments
import JetWords.CaseV00.Stage01
namespace JetWords.CaseV00
open ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

private def candidate2 := before m xs sevenConeOps 384

noncomputable def s216 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s192 candidate2 192 24)

private theorem local216 : block m xs sevenConeOps 192 24 s192 = s216 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked216 : before m xs sevenConeOps 216 = s216 :=
  join checked192 local216

noncomputable def s240 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s216 candidate2 216 24)

private theorem local240 : block m xs sevenConeOps 216 24 s216 = s240 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked240 : before m xs sevenConeOps 240 = s240 :=
  join checked216 local240

noncomputable def s264 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s240 candidate2 240 24)

private theorem local264 : block m xs sevenConeOps 240 24 s240 = s264 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked264 : before m xs sevenConeOps 264 = s264 :=
  join checked240 local264

noncomputable def s288 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s264 candidate2 264 24)

private theorem local288 : block m xs sevenConeOps 264 24 s264 = s288 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked288 : before m xs sevenConeOps 288 = s288 :=
  join checked264 local288

noncomputable def s312 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s288 candidate2 288 24)

private theorem local312 : block m xs sevenConeOps 288 24 s288 = s312 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked312 : before m xs sevenConeOps 312 = s312 :=
  join checked288 local312

noncomputable def s336 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s312 candidate2 312 24)

private theorem local336 : block m xs sevenConeOps 312 24 s312 = s336 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked336 : before m xs sevenConeOps 336 = s336 :=
  join checked312 local336

noncomputable def s360 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s336 candidate2 336 24)

private theorem local360 : block m xs sevenConeOps 336 24 s336 = s360 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked360 : before m xs sevenConeOps 360 = s360 :=
  join checked336 local360

noncomputable def s384 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s360 candidate2 360 24)

private theorem local384 : block m xs sevenConeOps 360 24 s360 = s384 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked384 : before m xs sevenConeOps 384 = s384 :=
  join checked360 local384

#print axioms checked384
end JetWords.CaseV00
