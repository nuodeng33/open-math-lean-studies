import JetWords.Segments
import JetWords.CaseV00.Stage05
namespace JetWords.CaseV00
open ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

private def candidate6 := before m xs sevenConeOps 1152

noncomputable def s984 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s960 candidate6 960 24)

private theorem local984 : block m xs sevenConeOps 960 24 s960 = s984 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked984 : before m xs sevenConeOps 984 = s984 :=
  join checked960 local984

noncomputable def s1008 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s984 candidate6 984 24)

private theorem local1008 : block m xs sevenConeOps 984 24 s984 = s1008 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1008 : before m xs sevenConeOps 1008 = s1008 :=
  join checked984 local1008

noncomputable def s1032 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s1008 candidate6 1008 24)

private theorem local1032 : block m xs sevenConeOps 1008 24 s1008 = s1032 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1032 : before m xs sevenConeOps 1032 = s1032 :=
  join checked1008 local1032

noncomputable def s1056 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s1032 candidate6 1032 24)

private theorem local1056 : block m xs sevenConeOps 1032 24 s1032 = s1056 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1056 : before m xs sevenConeOps 1056 = s1056 :=
  join checked1032 local1056

noncomputable def s1080 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s1056 candidate6 1056 24)

private theorem local1080 : block m xs sevenConeOps 1056 24 s1056 = s1080 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1080 : before m xs sevenConeOps 1080 = s1080 :=
  join checked1056 local1080

noncomputable def s1104 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s1080 candidate6 1080 24)

private theorem local1104 : block m xs sevenConeOps 1080 24 s1080 = s1104 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1104 : before m xs sevenConeOps 1104 = s1104 :=
  join checked1080 local1104

noncomputable def s1128 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s1104 candidate6 1104 24)

private theorem local1128 : block m xs sevenConeOps 1104 24 s1104 = s1128 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1128 : before m xs sevenConeOps 1128 = s1128 :=
  join checked1104 local1128

noncomputable def s1152 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s1128 candidate6 1128 24)

private theorem local1152 : block m xs sevenConeOps 1128 24 s1128 = s1152 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1152 : before m xs sevenConeOps 1152 = s1152 :=
  join checked1128 local1152

#print axioms checked1152
end JetWords.CaseV00
