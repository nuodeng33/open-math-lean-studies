import JetWords.Slim.Core
import JetWords.Slim.V04.Data

namespace JetWords.Slim.V04.Checked
set_option maxRecDepth 72000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

private def trial320 := before m xs sevenCubeOps 320
private noncomputable def tab320 : List Packed := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeLive ``JetWords.Slim.V04.m m trial320 320 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,78,83,88,91,92,93,94,95,100,101,102,103,104,105,106,107,108,109,110,111,112,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,131,132,137,139,141,142,143,144,145,146,147,148,149,151,152,154,156,157,158,159,161,163,165,167,169,171,173,175,177,178,179,181,182,183,184,185,186,187,188,189,190,191,192,195,198,206,208,210,211,212,213,214,215,216,217,218,219,220,221,222,223,227,229,231,234,237,238,241,245,246,247,248,249,250,251,252,253,254,255,265,268,271,275,277,278,280,282,283,284,285,286,287,296,297,298,299,300,301,302,303,304,305,307,309,310,311,312,313,314,315,316,317,318,319])
private noncomputable def ref320 : State := ⟨320, tab320, true⟩

noncomputable def raw32 := block m xs sevenCubeOps 0 32 start
noncomputable def s32 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``start ``raw32 ``ref320 32 32 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])

private theorem part32 : block m xs sevenCubeOps 0 32 start = s32 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked32 : before m xs sevenCubeOps 32 = s32 :=
  join (by rfl : before m xs sevenCubeOps 0 = start) part32

noncomputable def raw64 := block m xs sevenCubeOps 32 32 s32
noncomputable def s64 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s32 ``raw64 ``ref320 64 32 [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63])

private theorem part64 : block m xs sevenCubeOps 32 32 s32 = s64 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked64 : before m xs sevenCubeOps 64 = s64 :=
  join checked32 part64

noncomputable def raw96 := block m xs sevenCubeOps 64 32 s64
noncomputable def s96 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s64 ``raw96 ``ref320 96 32 [64,65,66,67,68,69,70,71,72,73,74,75,78,83,88,91,92,93,94,95])

private theorem part96 : block m xs sevenCubeOps 64 32 s64 = s96 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked96 : before m xs sevenCubeOps 96 = s96 :=
  join checked64 part96

noncomputable def raw128 := block m xs sevenCubeOps 96 32 s96
noncomputable def s128 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s96 ``raw128 ``ref320 128 32 [100,101,102,103,104,105,106,107,108,109,110,111,112,114,115,116,117,118,119,120,121,122,123,124,125,126,127])

private theorem part128 : block m xs sevenCubeOps 96 32 s96 = s128 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked128 : before m xs sevenCubeOps 128 = s128 :=
  join checked96 part128

noncomputable def raw160 := block m xs sevenCubeOps 128 32 s128
noncomputable def s160 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s128 ``raw160 ``ref320 160 32 [128,129,131,132,137,139,141,142,143,144,145,146,147,148,149,151,152,154,156,157,158,159])

private theorem part160 : block m xs sevenCubeOps 128 32 s128 = s160 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked160 : before m xs sevenCubeOps 160 = s160 :=
  join checked128 part160

noncomputable def raw192 := block m xs sevenCubeOps 160 32 s160
noncomputable def s192 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s160 ``raw192 ``ref320 192 32 [161,163,165,167,169,171,173,175,177,178,179,181,182,183,184,185,186,187,188,189,190,191])

private theorem part192 : block m xs sevenCubeOps 160 32 s160 = s192 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked192 : before m xs sevenCubeOps 192 = s192 :=
  join checked160 part192

noncomputable def raw224 := block m xs sevenCubeOps 192 32 s192
noncomputable def s224 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s192 ``raw224 ``ref320 224 32 [192,195,198,206,208,210,211,212,213,214,215,216,217,218,219,220,221,222,223])

private theorem part224 : block m xs sevenCubeOps 192 32 s192 = s224 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked224 : before m xs sevenCubeOps 224 = s224 :=
  join checked192 part224

noncomputable def raw256 := block m xs sevenCubeOps 224 32 s224
noncomputable def s256 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s224 ``raw256 ``ref320 256 32 [227,229,231,234,237,238,241,245,246,247,248,249,250,251,252,253,254,255])

private theorem part256 : block m xs sevenCubeOps 224 32 s224 = s256 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked256 : before m xs sevenCubeOps 256 = s256 :=
  join checked224 part256

noncomputable def raw288 := block m xs sevenCubeOps 256 32 s256
noncomputable def s288 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s256 ``raw288 ``ref320 288 32 [265,268,271,275,277,278,280,282,283,284,285,286,287])

private theorem part288 : block m xs sevenCubeOps 256 32 s256 = s288 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked288 : before m xs sevenCubeOps 288 = s288 :=
  join checked256 part288

noncomputable def raw320 := block m xs sevenCubeOps 288 32 s288
noncomputable def s320 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s288 ``raw320 ``ref320 320 32 [296,297,298,299,300,301,302,303,304,305,307,309,310,311,312,313,314,315,316,317,318,319])

private theorem part320 : block m xs sevenCubeOps 288 32 s288 = s320 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked320 : before m xs sevenCubeOps 320 = s320 :=
  join checked288 part320

#print axioms checked320
end JetWords.Slim.V04.Checked
