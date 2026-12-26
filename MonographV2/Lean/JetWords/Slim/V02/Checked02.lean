import JetWords.Slim.Core
import JetWords.Slim.V02.Checked01

namespace JetWords.Slim.V02.Checked
set_option maxRecDepth 72000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

private def trial1060 := before m xs sevenCubeOps 1060
private noncomputable def tab1060 : List Packed := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeLive ``JetWords.Slim.V02.m m trial1060 521 [560,590,592,594,596,598,600,602,604,606,608,610,612,614,616,618,620,622,633,646,662,672,676,678,680,682,684,692,706,722,733,739,749,751,760,761,762,763,764,765,767,779,793,799,808,810,812,814,816,818,820,868,870,872,874,876,878,880,882,884,886,888,890,892,894,896,897,898,899,930,934,936,938,940,942,944,945,946,947,948,949,950,951,952,953,954,955,956,969,970,971,972,973,974,975,976,977,978,979,1012,1018,1022,1024,1028,1030,1034,1036,1040,1042,1046,1048,1050,1052,1053,1055,1057,1059])
private noncomputable def ref1060 : State := ⟨1060, tab1060, true⟩

noncomputable def raw619 := block m xs sevenCubeOps 539 80 s539
noncomputable def s619 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s539 ``raw619 ``ref1060 619 80 [560,590,592,594,596,598,600,602,604,606,608,610,612,614,616,618])

private theorem part619 : block m xs sevenCubeOps 539 80 s539 = s619 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked619 : before m xs sevenCubeOps 619 = s619 :=
  join checked539 part619

noncomputable def raw685 := block m xs sevenCubeOps 619 66 s619
noncomputable def s685 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s619 ``raw685 ``ref1060 685 66 [620,622,633,646,662,672,676,678,680,682,684])

private theorem part685 : block m xs sevenCubeOps 619 66 s619 = s685 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked685 : before m xs sevenCubeOps 685 = s685 :=
  join checked619 part685

noncomputable def raw764 := block m xs sevenCubeOps 685 79 s685
noncomputable def s764 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s685 ``raw764 ``ref1060 764 79 [692,706,722,733,739,749,751,760,761,762,763])

private theorem part764 : block m xs sevenCubeOps 685 79 s685 = s764 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked764 : before m xs sevenCubeOps 764 = s764 :=
  join checked685 part764

noncomputable def raw821 := block m xs sevenCubeOps 764 57 s764
noncomputable def s821 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s764 ``raw821 ``ref1060 821 57 [764,765,767,779,793,799,808,810,812,814,816,818,820])

private theorem part821 : block m xs sevenCubeOps 764 57 s764 = s821 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked821 : before m xs sevenCubeOps 821 = s821 :=
  join checked764 part821

noncomputable def raw900 := block m xs sevenCubeOps 821 79 s821
noncomputable def s900 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s821 ``raw900 ``ref1060 900 79 [868,870,872,874,876,878,880,882,884,886,888,890,892,894,896,897,898,899])

private theorem part900 : block m xs sevenCubeOps 821 79 s821 = s900 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked900 : before m xs sevenCubeOps 900 = s900 :=
  join checked821 part900

noncomputable def raw980 := block m xs sevenCubeOps 900 80 s900
noncomputable def s980 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s900 ``raw980 ``ref1060 980 80 [930,934,936,938,940,942,944,945,946,947,948,949,950,951,952,953,954,955,956,969,970,971,972,973,974,975,976,977,978,979])

private theorem part980 : block m xs sevenCubeOps 900 80 s900 = s980 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked980 : before m xs sevenCubeOps 980 = s980 :=
  join checked900 part980

noncomputable def raw1060 := block m xs sevenCubeOps 980 80 s980
noncomputable def s1060 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s980 ``raw1060 ``ref1060 1060 80 [1012,1018,1022,1024,1028,1030,1034,1036,1040,1042,1046,1048,1050,1052,1053,1055,1057,1059])

private theorem part1060 : block m xs sevenCubeOps 980 80 s980 = s1060 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1060 : before m xs sevenCubeOps 1060 = s1060 :=
  join checked980 part1060

#print axioms checked1060
end JetWords.Slim.V02.Checked
