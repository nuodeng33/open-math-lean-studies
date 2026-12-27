import JetWords.Segments
import JetWords.CaseV01.Stage01
namespace JetWords.CaseV01
open ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

private def candidate2 := before m xs sevenCubeOps 624

noncomputable def s336 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s312 candidate2 312 24)

private theorem local336 : block m xs sevenCubeOps 312 24 s312 = s336 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked336 : before m xs sevenCubeOps 336 = s336 :=
  join checked312 local336

noncomputable def s360 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s336 candidate2 336 24)

private theorem local360 : block m xs sevenCubeOps 336 24 s336 = s360 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked360 : before m xs sevenCubeOps 360 = s360 :=
  join checked336 local360

noncomputable def s384 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s360 candidate2 360 24)

private theorem local384 : block m xs sevenCubeOps 360 24 s360 = s384 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked384 : before m xs sevenCubeOps 384 = s384 :=
  join checked360 local384

noncomputable def s408 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s384 candidate2 384 24)

private theorem local408 : block m xs sevenCubeOps 384 24 s384 = s408 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked408 : before m xs sevenCubeOps 408 = s408 :=
  join checked384 local408

noncomputable def s432 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s408 candidate2 408 24)

private theorem local432 : block m xs sevenCubeOps 408 24 s408 = s432 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked432 : before m xs sevenCubeOps 432 = s432 :=
  join checked408 local432

noncomputable def s456 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s432 candidate2 432 24)

private theorem local456 : block m xs sevenCubeOps 432 24 s432 = s456 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked456 : before m xs sevenCubeOps 456 = s456 :=
  join checked432 local456

noncomputable def s480 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s456 candidate2 456 24)

private theorem local480 : block m xs sevenCubeOps 456 24 s456 = s480 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked480 : before m xs sevenCubeOps 480 = s480 :=
  join checked456 local480

noncomputable def s504 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s480 candidate2 480 24)

private theorem local504 : block m xs sevenCubeOps 480 24 s480 = s504 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked504 : before m xs sevenCubeOps 504 = s504 :=
  join checked480 local504

noncomputable def s528 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s504 candidate2 504 24)

private theorem local528 : block m xs sevenCubeOps 504 24 s504 = s528 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked528 : before m xs sevenCubeOps 528 = s528 :=
  join checked504 local528

noncomputable def s552 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s528 candidate2 528 24)

private theorem local552 : block m xs sevenCubeOps 528 24 s528 = s552 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked552 : before m xs sevenCubeOps 552 = s552 :=
  join checked528 local552

noncomputable def s576 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s552 candidate2 552 24)

private theorem local576 : block m xs sevenCubeOps 552 24 s552 = s576 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked576 : before m xs sevenCubeOps 576 = s576 :=
  join checked552 local576

noncomputable def s600 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s576 candidate2 576 24)

private theorem local600 : block m xs sevenCubeOps 576 24 s576 = s600 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked600 : before m xs sevenCubeOps 600 = s600 :=
  join checked576 local600

noncomputable def s624 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s600 candidate2 600 24)

private theorem local624 : block m xs sevenCubeOps 600 24 s600 = s624 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked624 : before m xs sevenCubeOps 624 = s624 :=
  join checked600 local624

#print axioms checked624
end JetWords.CaseV01
