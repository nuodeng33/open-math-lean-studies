import JetWords.Slim.Core
import JetWords.Slim.V04.Checked04

namespace JetWords.Slim.V04.Checked
set_option maxRecDepth 72000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

private def trial1600 := before m xs sevenCubeOps 1600
private noncomputable def tab1600 : List Packed := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeLive ``JetWords.Slim.V04.m m trial1600 320 [1281,1285,1287,1291,1293,1297,1299,1303,1305,1307,1309,1311,1315,1317,1321,1323,1327,1329,1331,1333,1335,1337,1339,1341,1343,1345,1347,1349,1351,1353,1355,1357,1359,1361,1363,1365,1367,1369,1371,1373,1375,1379,1381,1385,1387,1391,1393,1397,1399,1401,1403,1405,1406,1407,1409,1411,1415,1417,1421,1423,1425,1427,1429,1431,1433,1435,1437,1439,1441,1443,1445,1447,1449,1451,1453,1455,1457,1459,1461,1463,1465,1467,1469,1470,1471,1473,1475,1479,1481,1485,1487,1491,1493,1497,1499,1501,1503,1505,1509,1511,1515,1517,1519,1521,1523,1525,1527,1529,1531,1533,1535,1537,1539,1541,1543,1545,1547,1549,1551,1553,1555,1557,1559,1561,1563,1565,1567,1569,1573,1575,1579,1581,1585,1587,1591,1593,1595,1597,1599])
private noncomputable def ref1600 : State := ⟨1600, tab1600, true⟩

noncomputable def raw1312 := block m xs sevenCubeOps 1280 32 s1280
noncomputable def s1312 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1280 ``raw1312 ``ref1600 1312 32 [1281,1285,1287,1291,1293,1297,1299,1303,1305,1307,1309,1311])

private theorem part1312 : block m xs sevenCubeOps 1280 32 s1280 = s1312 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1312 : before m xs sevenCubeOps 1312 = s1312 :=
  join checked1280 part1312

noncomputable def raw1344 := block m xs sevenCubeOps 1312 32 s1312
noncomputable def s1344 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1312 ``raw1344 ``ref1600 1344 32 [1315,1317,1321,1323,1327,1329,1331,1333,1335,1337,1339,1341,1343])

private theorem part1344 : block m xs sevenCubeOps 1312 32 s1312 = s1344 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1344 : before m xs sevenCubeOps 1344 = s1344 :=
  join checked1312 part1344

noncomputable def raw1376 := block m xs sevenCubeOps 1344 32 s1344
noncomputable def s1376 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1344 ``raw1376 ``ref1600 1376 32 [1345,1347,1349,1351,1353,1355,1357,1359,1361,1363,1365,1367,1369,1371,1373,1375])

private theorem part1376 : block m xs sevenCubeOps 1344 32 s1344 = s1376 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1376 : before m xs sevenCubeOps 1376 = s1376 :=
  join checked1344 part1376

noncomputable def raw1408 := block m xs sevenCubeOps 1376 32 s1376
noncomputable def s1408 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1376 ``raw1408 ``ref1600 1408 32 [1379,1381,1385,1387,1391,1393,1397,1399,1401,1403,1405,1406,1407])

private theorem part1408 : block m xs sevenCubeOps 1376 32 s1376 = s1408 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1408 : before m xs sevenCubeOps 1408 = s1408 :=
  join checked1376 part1408

noncomputable def raw1440 := block m xs sevenCubeOps 1408 32 s1408
noncomputable def s1440 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1408 ``raw1440 ``ref1600 1440 32 [1409,1411,1415,1417,1421,1423,1425,1427,1429,1431,1433,1435,1437,1439])

private theorem part1440 : block m xs sevenCubeOps 1408 32 s1408 = s1440 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1440 : before m xs sevenCubeOps 1440 = s1440 :=
  join checked1408 part1440

noncomputable def raw1472 := block m xs sevenCubeOps 1440 32 s1440
noncomputable def s1472 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1440 ``raw1472 ``ref1600 1472 32 [1441,1443,1445,1447,1449,1451,1453,1455,1457,1459,1461,1463,1465,1467,1469,1470,1471])

private theorem part1472 : block m xs sevenCubeOps 1440 32 s1440 = s1472 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1472 : before m xs sevenCubeOps 1472 = s1472 :=
  join checked1440 part1472

noncomputable def raw1504 := block m xs sevenCubeOps 1472 32 s1472
noncomputable def s1504 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1472 ``raw1504 ``ref1600 1504 32 [1473,1475,1479,1481,1485,1487,1491,1493,1497,1499,1501,1503])

private theorem part1504 : block m xs sevenCubeOps 1472 32 s1472 = s1504 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1504 : before m xs sevenCubeOps 1504 = s1504 :=
  join checked1472 part1504

noncomputable def raw1536 := block m xs sevenCubeOps 1504 32 s1504
noncomputable def s1536 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1504 ``raw1536 ``ref1600 1536 32 [1505,1509,1511,1515,1517,1519,1521,1523,1525,1527,1529,1531,1533,1535])

private theorem part1536 : block m xs sevenCubeOps 1504 32 s1504 = s1536 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1536 : before m xs sevenCubeOps 1536 = s1536 :=
  join checked1504 part1536

noncomputable def raw1568 := block m xs sevenCubeOps 1536 32 s1536
noncomputable def s1568 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1536 ``raw1568 ``ref1600 1568 32 [1537,1539,1541,1543,1545,1547,1549,1551,1553,1555,1557,1559,1561,1563,1565,1567])

private theorem part1568 : block m xs sevenCubeOps 1536 32 s1536 = s1568 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1568 : before m xs sevenCubeOps 1568 = s1568 :=
  join checked1536 part1568

noncomputable def raw1600 := block m xs sevenCubeOps 1568 32 s1568
noncomputable def s1600 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1568 ``raw1600 ``ref1600 1600 32 [1569,1573,1575,1579,1581,1585,1587,1591,1593,1595,1597,1599])

private theorem part1600 : block m xs sevenCubeOps 1568 32 s1568 = s1600 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1600 : before m xs sevenCubeOps 1600 = s1600 :=
  join checked1568 part1600

#print axioms checked1600
end JetWords.Slim.V04.Checked
