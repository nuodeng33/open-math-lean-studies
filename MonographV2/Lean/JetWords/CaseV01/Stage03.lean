import JetWords.Segments
import JetWords.CaseV01.Stage02
namespace JetWords.CaseV01
open ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

private def candidate3 := before m xs sevenCubeOps 936

noncomputable def s648 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s624 candidate3 624 24)

private theorem local648 : block m xs sevenCubeOps 624 24 s624 = s648 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked648 : before m xs sevenCubeOps 648 = s648 :=
  join checked624 local648

noncomputable def s672 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s648 candidate3 648 24)

private theorem local672 : block m xs sevenCubeOps 648 24 s648 = s672 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked672 : before m xs sevenCubeOps 672 = s672 :=
  join checked648 local672

noncomputable def s696 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s672 candidate3 672 24)

private theorem local696 : block m xs sevenCubeOps 672 24 s672 = s696 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked696 : before m xs sevenCubeOps 696 = s696 :=
  join checked672 local696

noncomputable def s720 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s696 candidate3 696 24)

private theorem local720 : block m xs sevenCubeOps 696 24 s696 = s720 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked720 : before m xs sevenCubeOps 720 = s720 :=
  join checked696 local720

noncomputable def s744 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s720 candidate3 720 24)

private theorem local744 : block m xs sevenCubeOps 720 24 s720 = s744 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked744 : before m xs sevenCubeOps 744 = s744 :=
  join checked720 local744

noncomputable def s768 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s744 candidate3 744 24)

private theorem local768 : block m xs sevenCubeOps 744 24 s744 = s768 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked768 : before m xs sevenCubeOps 768 = s768 :=
  join checked744 local768

noncomputable def s792 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s768 candidate3 768 24)

private theorem local792 : block m xs sevenCubeOps 768 24 s768 = s792 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked792 : before m xs sevenCubeOps 792 = s792 :=
  join checked768 local792

noncomputable def s816 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s792 candidate3 792 24)

private theorem local816 : block m xs sevenCubeOps 792 24 s792 = s816 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked816 : before m xs sevenCubeOps 816 = s816 :=
  join checked792 local816

noncomputable def s840 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s816 candidate3 816 24)

private theorem local840 : block m xs sevenCubeOps 816 24 s816 = s840 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked840 : before m xs sevenCubeOps 840 = s840 :=
  join checked816 local840

noncomputable def s864 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s840 candidate3 840 24)

private theorem local864 : block m xs sevenCubeOps 840 24 s840 = s864 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked864 : before m xs sevenCubeOps 864 = s864 :=
  join checked840 local864

noncomputable def s888 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s864 candidate3 864 24)

private theorem local888 : block m xs sevenCubeOps 864 24 s864 = s888 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked888 : before m xs sevenCubeOps 888 = s888 :=
  join checked864 local888

noncomputable def s912 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s888 candidate3 888 24)

private theorem local912 : block m xs sevenCubeOps 888 24 s888 = s912 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked912 : before m xs sevenCubeOps 912 = s912 :=
  join checked888 local912

noncomputable def s936 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s912 candidate3 912 24)

private theorem local936 : block m xs sevenCubeOps 912 24 s912 = s936 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked936 : before m xs sevenCubeOps 936 = s936 :=
  join checked912 local936

#print axioms checked936
end JetWords.CaseV01
