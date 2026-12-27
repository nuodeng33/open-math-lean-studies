import JetWords.Segments
import JetWords.CaseV00.Stage03
namespace JetWords.CaseV00
open ChapterSixVolume
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

private def candidate4 := before m xs sevenConeOps 768

noncomputable def s600 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s576 candidate4 576 24)

private theorem local600 : block m xs sevenConeOps 576 24 s576 = s600 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked600 : before m xs sevenConeOps 600 = s600 :=
  join checked576 local600

noncomputable def s624 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s600 candidate4 600 24)

private theorem local624 : block m xs sevenConeOps 600 24 s600 = s624 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked624 : before m xs sevenConeOps 624 = s624 :=
  join checked600 local624

noncomputable def s648 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s624 candidate4 624 24)

private theorem local648 : block m xs sevenConeOps 624 24 s624 = s648 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked648 : before m xs sevenConeOps 648 = s648 :=
  join checked624 local648

noncomputable def s672 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s648 candidate4 648 24)

private theorem local672 : block m xs sevenConeOps 648 24 s648 = s672 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked672 : before m xs sevenConeOps 672 = s672 :=
  join checked648 local672

noncomputable def s696 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s672 candidate4 672 24)

private theorem local696 : block m xs sevenConeOps 672 24 s672 = s696 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked696 : before m xs sevenConeOps 696 = s696 :=
  join checked672 local696

noncomputable def s720 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s696 candidate4 696 24)

private theorem local720 : block m xs sevenConeOps 696 24 s696 = s720 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked720 : before m xs sevenConeOps 720 = s720 :=
  join checked696 local720

noncomputable def s744 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s720 candidate4 720 24)

private theorem local744 : block m xs sevenConeOps 720 24 s720 = s744 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked744 : before m xs sevenConeOps 744 = s744 :=
  join checked720 local744

noncomputable def s768 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeBlock ``s744 candidate4 744 24)

private theorem local768 : block m xs sevenConeOps 744 24 s744 = s768 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked768 : before m xs sevenConeOps 768 = s768 :=
  join checked744 local768

#print axioms checked768
end JetWords.CaseV00
