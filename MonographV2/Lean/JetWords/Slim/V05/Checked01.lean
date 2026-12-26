import JetWords.Slim.Core
import JetWords.Slim.V05.Data

namespace JetWords.Slim.V05.Checked
set_option maxRecDepth 72000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

private def trial539 := before m xs sevenCubeOps 539
private noncomputable def tab539 : List Packed := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeLive ``JetWords.Slim.V05.m m trial539 539 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,88,92,93,94,100,101,102,103,104,105,106,107,108,109,110,111,112,114,119,120,121,123,124,125,127,128,129,131,132,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,165,167,169,171,173,175,177,186,188,190,192,195,198,206,208,210,211,212,213,214,216,217,218,219,220,221,222,224,234,254,268,271,285,286,296,297,298,299,300,301,302,303,304,305,307,318,330,345,356,359,368,369,376,377,378,379,380,381,382,384,394,405,419,429,432,440,441,447,448,449,450,451,452,454,455,456,457,458,506,515,516,523,524,525,526,527,528,529,531,533,535,537,538])
private noncomputable def ref539 : State := ⟨539, tab539, true⟩

noncomputable def raw15 := block m xs sevenCubeOps 0 15 start
noncomputable def s15 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``start ``raw15 ``ref539 15 15 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14])

private theorem part15 : block m xs sevenCubeOps 0 15 start = s15 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked15 : before m xs sevenCubeOps 15 = s15 :=
  join (by rfl : before m xs sevenCubeOps 0 = start) part15

noncomputable def raw45 := block m xs sevenCubeOps 15 30 s15
noncomputable def s45 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s15 ``raw45 ``ref539 45 30 [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44])

private theorem part45 : block m xs sevenCubeOps 15 30 s15 = s45 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked45 : before m xs sevenCubeOps 45 = s45 :=
  join checked15 part45

noncomputable def raw75 := block m xs sevenCubeOps 45 30 s45
noncomputable def s75 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s45 ``raw75 ``ref539 75 30 [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74])

private theorem part75 : block m xs sevenCubeOps 45 30 s45 = s75 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked75 : before m xs sevenCubeOps 75 = s75 :=
  join checked45 part75

noncomputable def raw153 := block m xs sevenCubeOps 75 78 s75
noncomputable def s153 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s75 ``raw153 ``ref539 153 78 [75,88,92,93,94,100,101,102,103,104,105,106,107,108,109,110,111,112,114,119,120,121,123,124,125,127,128,129,131,132,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152])

private theorem part153 : block m xs sevenCubeOps 75 78 s75 = s153 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked153 : before m xs sevenCubeOps 153 = s153 :=
  join checked75 part153

noncomputable def raw225 := block m xs sevenCubeOps 153 72 s153
noncomputable def s225 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s153 ``raw225 ``ref539 225 72 [165,167,169,171,173,175,177,186,188,190,192,195,198,206,208,210,211,212,213,214,216,217,218,219,220,221,222,224])

private theorem part225 : block m xs sevenCubeOps 153 72 s153 = s225 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked225 : before m xs sevenCubeOps 225 = s225 :=
  join checked153 part225

noncomputable def raw304 := block m xs sevenCubeOps 225 79 s225
noncomputable def s304 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s225 ``raw304 ``ref539 304 79 [234,254,268,271,285,286,296,297,298,299,300,301,302,303])

private theorem part304 : block m xs sevenCubeOps 225 79 s225 = s304 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked304 : before m xs sevenCubeOps 304 = s304 :=
  join checked225 part304

noncomputable def raw382 := block m xs sevenCubeOps 304 78 s304
noncomputable def s382 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s304 ``raw382 ``ref539 382 78 [304,305,307,318,330,345,356,359,368,369,376,377,378,379,380,381])

private theorem part382 : block m xs sevenCubeOps 304 78 s304 = s382 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked382 : before m xs sevenCubeOps 382 = s382 :=
  join checked304 part382

noncomputable def raw459 := block m xs sevenCubeOps 382 77 s382
noncomputable def s459 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s382 ``raw459 ``ref539 459 77 [382,384,394,405,419,429,432,440,441,447,448,449,450,451,452,454,455,456,457,458])

private theorem part459 : block m xs sevenCubeOps 382 77 s382 = s459 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked459 : before m xs sevenCubeOps 459 = s459 :=
  join checked382 part459

noncomputable def raw539 := block m xs sevenCubeOps 459 80 s459
noncomputable def s539 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s459 ``raw539 ``ref539 539 80 [506,515,516,523,524,525,526,527,528,529,531,533,535,537,538])

private theorem part539 : block m xs sevenCubeOps 459 80 s459 = s539 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked539 : before m xs sevenCubeOps 539 = s539 :=
  join checked459 part539

#print axioms checked539
end JetWords.Slim.V05.Checked
