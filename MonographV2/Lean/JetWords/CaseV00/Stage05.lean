import JetWords.Segments
import JetWords.CaseV00.Stage04
namespace JetWords.CaseV00
open ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

private def candidate5 := before m xs sevenConeOps 960

noncomputable def s792 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s768 candidate5 768 24)

private theorem local792 : block m xs sevenConeOps 768 24 s768 = s792 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked792 : before m xs sevenConeOps 792 = s792 :=
  join checked768 local792

noncomputable def s816 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s792 candidate5 792 24)

private theorem local816 : block m xs sevenConeOps 792 24 s792 = s816 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked816 : before m xs sevenConeOps 816 = s816 :=
  join checked792 local816

noncomputable def s840 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s816 candidate5 816 24)

private theorem local840 : block m xs sevenConeOps 816 24 s816 = s840 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked840 : before m xs sevenConeOps 840 = s840 :=
  join checked816 local840

noncomputable def s864 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s840 candidate5 840 24)

private theorem local864 : block m xs sevenConeOps 840 24 s840 = s864 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked864 : before m xs sevenConeOps 864 = s864 :=
  join checked840 local864

noncomputable def s888 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s864 candidate5 864 24)

private theorem local888 : block m xs sevenConeOps 864 24 s864 = s888 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked888 : before m xs sevenConeOps 888 = s888 :=
  join checked864 local888

noncomputable def s912 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s888 candidate5 888 24)

private theorem local912 : block m xs sevenConeOps 888 24 s888 = s912 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked912 : before m xs sevenConeOps 912 = s912 :=
  join checked888 local912

noncomputable def s936 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s912 candidate5 912 24)

private theorem local936 : block m xs sevenConeOps 912 24 s912 = s936 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked936 : before m xs sevenConeOps 936 = s936 :=
  join checked912 local936

noncomputable def s960 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s936 candidate5 936 24)

private theorem local960 : block m xs sevenConeOps 936 24 s936 = s960 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked960 : before m xs sevenConeOps 960 = s960 :=
  join checked936 local960

#print axioms checked960
end JetWords.CaseV00
