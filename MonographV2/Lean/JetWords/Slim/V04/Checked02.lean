import JetWords.Slim.Core
import JetWords.Slim.V04.Checked01

namespace JetWords.Slim.V04.Checked
set_option maxRecDepth 72000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

private def trial640 := before m xs sevenCubeOps 640
private noncomputable def tab640 : List Packed := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeLive ``JetWords.Slim.V04.m m trial640 320 [325,327,328,330,335,338,340,342,344,345,346,347,349,350,351,356,359,368,369,376,377,378,379,380,381,382,383,384,389,390,391,393,394,399,401,403,405,406,408,410,411,412,413,414,415,419,429,432,440,441,443,444,446,447,448,449,450,451,452,454,459,460,461,463,464,465,470,471,472,473,474,475,476,477,478,479,489,491,492,499,501,503,504,506,507,509,511,516,523,524,525,526,527,528,529,531,533,535,537,539,541,543,545,547,549,551,553,555,557,560,562,564,566,568,570,572,574,575,578,580,582,584,586,588,590,592,594,596,598,600,602,604,606,607,608,610,612,614,616,618,620,622,626,631,633,635,637,639])
private noncomputable def ref640 : State := ⟨640, tab640, true⟩

noncomputable def raw352 := block m xs sevenCubeOps 320 32 s320
noncomputable def s352 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s320 ``raw352 ``ref640 352 32 [325,327,328,330,335,338,340,342,344,345,346,347,349,350,351])

private theorem part352 : block m xs sevenCubeOps 320 32 s320 = s352 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked352 : before m xs sevenCubeOps 352 = s352 :=
  join checked320 part352

noncomputable def raw384 := block m xs sevenCubeOps 352 32 s352
noncomputable def s384 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s352 ``raw384 ``ref640 384 32 [356,359,368,369,376,377,378,379,380,381,382,383])

private theorem part384 : block m xs sevenCubeOps 352 32 s352 = s384 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked384 : before m xs sevenCubeOps 384 = s384 :=
  join checked352 part384

noncomputable def raw416 := block m xs sevenCubeOps 384 32 s384
noncomputable def s416 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s384 ``raw416 ``ref640 416 32 [384,389,390,391,393,394,399,401,403,405,406,408,410,411,412,413,414,415])

private theorem part416 : block m xs sevenCubeOps 384 32 s384 = s416 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked416 : before m xs sevenCubeOps 416 = s416 :=
  join checked384 part416

noncomputable def raw448 := block m xs sevenCubeOps 416 32 s416
noncomputable def s448 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s416 ``raw448 ``ref640 448 32 [419,429,432,440,441,443,444,446,447])

private theorem part448 : block m xs sevenCubeOps 416 32 s416 = s448 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked448 : before m xs sevenCubeOps 448 = s448 :=
  join checked416 part448

noncomputable def raw480 := block m xs sevenCubeOps 448 32 s448
noncomputable def s480 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s448 ``raw480 ``ref640 480 32 [448,449,450,451,452,454,459,460,461,463,464,465,470,471,472,473,474,475,476,477,478,479])

private theorem part480 : block m xs sevenCubeOps 448 32 s448 = s480 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked480 : before m xs sevenCubeOps 480 = s480 :=
  join checked448 part480

noncomputable def raw512 := block m xs sevenCubeOps 480 32 s480
noncomputable def s512 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s480 ``raw512 ``ref640 512 32 [489,491,492,499,501,503,504,506,507,509,511])

private theorem part512 : block m xs sevenCubeOps 480 32 s480 = s512 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked512 : before m xs sevenCubeOps 512 = s512 :=
  join checked480 part512

noncomputable def raw544 := block m xs sevenCubeOps 512 32 s512
noncomputable def s544 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s512 ``raw544 ``ref640 544 32 [516,523,524,525,526,527,528,529,531,533,535,537,539,541,543])

private theorem part544 : block m xs sevenCubeOps 512 32 s512 = s544 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked544 : before m xs sevenCubeOps 544 = s544 :=
  join checked512 part544

noncomputable def raw576 := block m xs sevenCubeOps 544 32 s544
noncomputable def s576 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s544 ``raw576 ``ref640 576 32 [545,547,549,551,553,555,557,560,562,564,566,568,570,572,574,575])

private theorem part576 : block m xs sevenCubeOps 544 32 s544 = s576 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked576 : before m xs sevenCubeOps 576 = s576 :=
  join checked544 part576

noncomputable def raw608 := block m xs sevenCubeOps 576 32 s576
noncomputable def s608 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s576 ``raw608 ``ref640 608 32 [578,580,582,584,586,588,590,592,594,596,598,600,602,604,606,607])

private theorem part608 : block m xs sevenCubeOps 576 32 s576 = s608 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked608 : before m xs sevenCubeOps 608 = s608 :=
  join checked576 part608

noncomputable def raw640 := block m xs sevenCubeOps 608 32 s608
noncomputable def s640 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s608 ``raw640 ``ref640 640 32 [608,610,612,614,616,618,620,622,626,631,633,635,637,639])

private theorem part640 : block m xs sevenCubeOps 608 32 s608 = s640 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked640 : before m xs sevenCubeOps 640 = s640 :=
  join checked608 part640

#print axioms checked640
end JetWords.Slim.V04.Checked
