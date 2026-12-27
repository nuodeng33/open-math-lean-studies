import JetWords.Segments
import JetWords.CaseV00.Stage02
namespace JetWords.CaseV00
open ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

private def candidate3 := before m xs sevenConeOps 576

noncomputable def s408 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s384 candidate3 384 24)

private theorem local408 : block m xs sevenConeOps 384 24 s384 = s408 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked408 : before m xs sevenConeOps 408 = s408 :=
  join checked384 local408

noncomputable def s432 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s408 candidate3 408 24)

private theorem local432 : block m xs sevenConeOps 408 24 s408 = s432 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked432 : before m xs sevenConeOps 432 = s432 :=
  join checked408 local432

noncomputable def s456 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s432 candidate3 432 24)

private theorem local456 : block m xs sevenConeOps 432 24 s432 = s456 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked456 : before m xs sevenConeOps 456 = s456 :=
  join checked432 local456

noncomputable def s480 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s456 candidate3 456 24)

private theorem local480 : block m xs sevenConeOps 456 24 s456 = s480 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked480 : before m xs sevenConeOps 480 = s480 :=
  join checked456 local480

noncomputable def s504 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s480 candidate3 480 24)

private theorem local504 : block m xs sevenConeOps 480 24 s480 = s504 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked504 : before m xs sevenConeOps 504 = s504 :=
  join checked480 local504

noncomputable def s528 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s504 candidate3 504 24)

private theorem local528 : block m xs sevenConeOps 504 24 s504 = s528 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked528 : before m xs sevenConeOps 528 = s528 :=
  join checked504 local528

noncomputable def s552 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s528 candidate3 528 24)

private theorem local552 : block m xs sevenConeOps 528 24 s528 = s552 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked552 : before m xs sevenConeOps 552 = s552 :=
  join checked528 local552

noncomputable def s576 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s552 candidate3 552 24)

private theorem local576 : block m xs sevenConeOps 552 24 s552 = s576 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked576 : before m xs sevenConeOps 576 = s576 :=
  join checked552 local576

#print axioms checked576
end JetWords.CaseV00
