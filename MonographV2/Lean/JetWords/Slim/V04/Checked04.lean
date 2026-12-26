import JetWords.Slim.Core
import JetWords.Slim.V04.Checked03

namespace JetWords.Slim.V04.Checked
set_option maxRecDepth 72000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

private def trial1280 := before m xs sevenCubeOps 1280
private noncomputable def tab1280 : List Packed := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeLive ``JetWords.Slim.V04.m m trial1280 320 [969,970,971,972,973,974,975,976,977,978,979,980,981,982,983,984,985,986,987,988,989,990,991,992,993,994,995,996,997,998,1006,1010,1012,1016,1018,1020,1022,1023,1024,1028,1030,1034,1036,1040,1042,1046,1048,1050,1052,1053,1055,1057,1059,1061,1063,1065,1067,1069,1071,1073,1075,1077,1079,1081,1083,1085,1087,1089,1091,1093,1099,1103,1105,1109,1111,1113,1115,1117,1118,1119,1121,1123,1127,1129,1133,1135,1139,1141,1143,1145,1147,1149,1151,1153,1155,1157,1159,1161,1163,1165,1167,1169,1171,1173,1175,1177,1179,1181,1183,1185,1187,1193,1197,1199,1203,1205,1209,1211,1213,1215,1217,1221,1223,1227,1229,1233,1235,1237,1239,1241,1243,1245,1247,1249,1251,1253,1255,1257,1259,1261,1263,1265,1267,1269,1271,1273,1275,1277,1279])
private noncomputable def ref1280 : State := ⟨1280, tab1280, true⟩

noncomputable def raw992 := block m xs sevenCubeOps 960 32 s960
noncomputable def s992 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s960 ``raw992 ``ref1280 992 32 [969,970,971,972,973,974,975,976,977,978,979,980,981,982,983,984,985,986,987,988,989,990,991])

private theorem part992 : block m xs sevenCubeOps 960 32 s960 = s992 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked992 : before m xs sevenCubeOps 992 = s992 :=
  join checked960 part992

noncomputable def raw1024 := block m xs sevenCubeOps 992 32 s992
noncomputable def s1024 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s992 ``raw1024 ``ref1280 1024 32 [992,993,994,995,996,997,998,1006,1010,1012,1016,1018,1020,1022,1023])

private theorem part1024 : block m xs sevenCubeOps 992 32 s992 = s1024 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1024 : before m xs sevenCubeOps 1024 = s1024 :=
  join checked992 part1024

noncomputable def raw1056 := block m xs sevenCubeOps 1024 32 s1024
noncomputable def s1056 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1024 ``raw1056 ``ref1280 1056 32 [1024,1028,1030,1034,1036,1040,1042,1046,1048,1050,1052,1053,1055])

private theorem part1056 : block m xs sevenCubeOps 1024 32 s1024 = s1056 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1056 : before m xs sevenCubeOps 1056 = s1056 :=
  join checked1024 part1056

noncomputable def raw1088 := block m xs sevenCubeOps 1056 32 s1056
noncomputable def s1088 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1056 ``raw1088 ``ref1280 1088 32 [1057,1059,1061,1063,1065,1067,1069,1071,1073,1075,1077,1079,1081,1083,1085,1087])

private theorem part1088 : block m xs sevenCubeOps 1056 32 s1056 = s1088 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1088 : before m xs sevenCubeOps 1088 = s1088 :=
  join checked1056 part1088

noncomputable def raw1120 := block m xs sevenCubeOps 1088 32 s1088
noncomputable def s1120 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1088 ``raw1120 ``ref1280 1120 32 [1089,1091,1093,1099,1103,1105,1109,1111,1113,1115,1117,1118,1119])

private theorem part1120 : block m xs sevenCubeOps 1088 32 s1088 = s1120 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1120 : before m xs sevenCubeOps 1120 = s1120 :=
  join checked1088 part1120

noncomputable def raw1152 := block m xs sevenCubeOps 1120 32 s1120
noncomputable def s1152 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1120 ``raw1152 ``ref1280 1152 32 [1121,1123,1127,1129,1133,1135,1139,1141,1143,1145,1147,1149,1151])

private theorem part1152 : block m xs sevenCubeOps 1120 32 s1120 = s1152 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1152 : before m xs sevenCubeOps 1152 = s1152 :=
  join checked1120 part1152

noncomputable def raw1184 := block m xs sevenCubeOps 1152 32 s1152
noncomputable def s1184 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1152 ``raw1184 ``ref1280 1184 32 [1153,1155,1157,1159,1161,1163,1165,1167,1169,1171,1173,1175,1177,1179,1181,1183])

private theorem part1184 : block m xs sevenCubeOps 1152 32 s1152 = s1184 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1184 : before m xs sevenCubeOps 1184 = s1184 :=
  join checked1152 part1184

noncomputable def raw1216 := block m xs sevenCubeOps 1184 32 s1184
noncomputable def s1216 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1184 ``raw1216 ``ref1280 1216 32 [1185,1187,1193,1197,1199,1203,1205,1209,1211,1213,1215])

private theorem part1216 : block m xs sevenCubeOps 1184 32 s1184 = s1216 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1216 : before m xs sevenCubeOps 1216 = s1216 :=
  join checked1184 part1216

noncomputable def raw1248 := block m xs sevenCubeOps 1216 32 s1216
noncomputable def s1248 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1216 ``raw1248 ``ref1280 1248 32 [1217,1221,1223,1227,1229,1233,1235,1237,1239,1241,1243,1245,1247])

private theorem part1248 : block m xs sevenCubeOps 1216 32 s1216 = s1248 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1248 : before m xs sevenCubeOps 1248 = s1248 :=
  join checked1216 part1248

noncomputable def raw1280 := block m xs sevenCubeOps 1248 32 s1248
noncomputable def s1280 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1248 ``raw1280 ``ref1280 1280 32 [1249,1251,1253,1255,1257,1259,1261,1263,1265,1267,1269,1271,1273,1275,1277,1279])

private theorem part1280 : block m xs sevenCubeOps 1248 32 s1248 = s1280 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1280 : before m xs sevenCubeOps 1280 = s1280 :=
  join checked1248 part1280

#print axioms checked1280
end JetWords.Slim.V04.Checked
