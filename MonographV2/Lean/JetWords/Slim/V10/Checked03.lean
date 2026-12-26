import JetWords.Slim.Core
import JetWords.Slim.V10.Checked02

namespace JetWords.Slim.V10.Checked
set_option maxRecDepth 72000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

private def trial1550 := before m xs sevenCubeOps 1550
private noncomputable def tab1550 : List Packed := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeLive ``JetWords.Slim.V10.m m trial1550 490 [1089,1091,1093,1099,1103,1105,1109,1111,1115,1117,1121,1123,1127,1129,1133,1135,1137,1139,1175,1177,1179,1181,1183,1185,1187,1193,1197,1199,1203,1205,1209,1211,1213,1215,1217,1218,1219,1259,1261,1263,1265,1267,1269,1271,1273,1275,1277,1279,1281,1285,1287,1291,1293,1295,1297,1299,1343,1345,1347,1349,1351,1353,1355,1357,1359,1361,1363,1365,1367,1369,1371,1373,1375,1377,1379,1423,1425,1429,1431,1433,1435,1437,1439,1441,1443,1445,1447,1449,1451,1453,1455,1457,1459,1461,1463,1465,1467,1469,1473,1511,1517,1519,1521,1523,1525,1527,1529,1531,1533,1535,1537,1539,1541,1543,1545,1547,1549])
private noncomputable def ref1550 : State := ⟨1550, tab1550, true⟩

noncomputable def raw1140 := block m xs sevenCubeOps 1060 80 s1060
noncomputable def s1140 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1060 ``raw1140 ``ref1550 1140 80 [1089,1091,1093,1099,1103,1105,1109,1111,1115,1117,1121,1123,1127,1129,1133,1135,1137,1139])

private theorem part1140 : block m xs sevenCubeOps 1060 80 s1060 = s1140 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1140 : before m xs sevenCubeOps 1140 = s1140 :=
  join checked1060 part1140

noncomputable def raw1220 := block m xs sevenCubeOps 1140 80 s1140
noncomputable def s1220 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1140 ``raw1220 ``ref1550 1220 80 [1175,1177,1179,1181,1183,1185,1187,1193,1197,1199,1203,1205,1209,1211,1213,1215,1217,1218,1219])

private theorem part1220 : block m xs sevenCubeOps 1140 80 s1140 = s1220 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1220 : before m xs sevenCubeOps 1220 = s1220 :=
  join checked1140 part1220

noncomputable def raw1300 := block m xs sevenCubeOps 1220 80 s1220
noncomputable def s1300 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1220 ``raw1300 ``ref1550 1300 80 [1259,1261,1263,1265,1267,1269,1271,1273,1275,1277,1279,1281,1285,1287,1291,1293,1295,1297,1299])

private theorem part1300 : block m xs sevenCubeOps 1220 80 s1220 = s1300 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1300 : before m xs sevenCubeOps 1300 = s1300 :=
  join checked1220 part1300

noncomputable def raw1380 := block m xs sevenCubeOps 1300 80 s1300
noncomputable def s1380 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1300 ``raw1380 ``ref1550 1380 80 [1343,1345,1347,1349,1351,1353,1355,1357,1359,1361,1363,1365,1367,1369,1371,1373,1375,1377,1379])

private theorem part1380 : block m xs sevenCubeOps 1300 80 s1300 = s1380 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1380 : before m xs sevenCubeOps 1380 = s1380 :=
  join checked1300 part1380

noncomputable def raw1460 := block m xs sevenCubeOps 1380 80 s1380
noncomputable def s1460 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1380 ``raw1460 ``ref1550 1460 80 [1423,1425,1429,1431,1433,1435,1437,1439,1441,1443,1445,1447,1449,1451,1453,1455,1457,1459])

private theorem part1460 : block m xs sevenCubeOps 1380 80 s1380 = s1460 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1460 : before m xs sevenCubeOps 1460 = s1460 :=
  join checked1380 part1460

noncomputable def raw1470 := block m xs sevenCubeOps 1460 10 s1460
noncomputable def s1470 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1460 ``raw1470 ``ref1550 1470 10 [1461,1463,1465,1467,1469])

private theorem part1470 : block m xs sevenCubeOps 1460 10 s1460 = s1470 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1470 : before m xs sevenCubeOps 1470 = s1470 :=
  join checked1460 part1470

noncomputable def raw1550 := block m xs sevenCubeOps 1470 80 s1470
noncomputable def s1550 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1470 ``raw1550 ``ref1550 1550 80 [1473,1511,1517,1519,1521,1523,1525,1527,1529,1531,1533,1535,1537,1539,1541,1543,1545,1547,1549])

private theorem part1550 : block m xs sevenCubeOps 1470 80 s1470 = s1550 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1550 : before m xs sevenCubeOps 1550 = s1550 :=
  join checked1470 part1550

#print axioms checked1550
end JetWords.Slim.V10.Checked
