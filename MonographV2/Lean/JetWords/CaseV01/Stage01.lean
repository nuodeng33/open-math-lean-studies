import JetWords.Segments
import JetWords.CaseV01.Data
namespace JetWords.CaseV01
open ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

private def candidate1 := before m xs sevenCubeOps 312

noncomputable def s24 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``start candidate1 0 24)

private theorem local24 : block m xs sevenCubeOps 0 24 start = s24 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked24 : before m xs sevenCubeOps 24 = s24 :=
  join (by rfl : before m xs sevenCubeOps 0 = start) local24

noncomputable def s48 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s24 candidate1 24 24)

private theorem local48 : block m xs sevenCubeOps 24 24 s24 = s48 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked48 : before m xs sevenCubeOps 48 = s48 :=
  join checked24 local48

noncomputable def s72 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s48 candidate1 48 24)

private theorem local72 : block m xs sevenCubeOps 48 24 s48 = s72 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked72 : before m xs sevenCubeOps 72 = s72 :=
  join checked48 local72

noncomputable def s96 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s72 candidate1 72 24)

private theorem local96 : block m xs sevenCubeOps 72 24 s72 = s96 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked96 : before m xs sevenCubeOps 96 = s96 :=
  join checked72 local96

noncomputable def s120 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s96 candidate1 96 24)

private theorem local120 : block m xs sevenCubeOps 96 24 s96 = s120 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked120 : before m xs sevenCubeOps 120 = s120 :=
  join checked96 local120

noncomputable def s144 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s120 candidate1 120 24)

private theorem local144 : block m xs sevenCubeOps 120 24 s120 = s144 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked144 : before m xs sevenCubeOps 144 = s144 :=
  join checked120 local144

noncomputable def s168 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s144 candidate1 144 24)

private theorem local168 : block m xs sevenCubeOps 144 24 s144 = s168 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked168 : before m xs sevenCubeOps 168 = s168 :=
  join checked144 local168

noncomputable def s192 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s168 candidate1 168 24)

private theorem local192 : block m xs sevenCubeOps 168 24 s168 = s192 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked192 : before m xs sevenCubeOps 192 = s192 :=
  join checked168 local192

noncomputable def s216 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s192 candidate1 192 24)

private theorem local216 : block m xs sevenCubeOps 192 24 s192 = s216 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked216 : before m xs sevenCubeOps 216 = s216 :=
  join checked192 local216

noncomputable def s240 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s216 candidate1 216 24)

private theorem local240 : block m xs sevenCubeOps 216 24 s216 = s240 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked240 : before m xs sevenCubeOps 240 = s240 :=
  join checked216 local240

noncomputable def s264 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s240 candidate1 240 24)

private theorem local264 : block m xs sevenCubeOps 240 24 s240 = s264 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked264 : before m xs sevenCubeOps 264 = s264 :=
  join checked240 local264

noncomputable def s288 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s264 candidate1 264 24)

private theorem local288 : block m xs sevenCubeOps 264 24 s264 = s288 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked288 : before m xs sevenCubeOps 288 = s288 :=
  join checked264 local288

noncomputable def s312 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s288 candidate1 288 24)

private theorem local312 : block m xs sevenCubeOps 288 24 s288 = s312 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked312 : before m xs sevenCubeOps 312 = s312 :=
  join checked288 local312

#print axioms checked312
end JetWords.CaseV01
