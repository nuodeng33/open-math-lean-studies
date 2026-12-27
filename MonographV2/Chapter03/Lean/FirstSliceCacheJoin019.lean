module
public import FirstSliceCacheTrial019
meta import FirstSliceCacheTrial019
meta import FirstSliceCaps019
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.Enlarged.Dictionary
open MultiplicationBudget.BReflection.TransferWide.Packet
open MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
set_option maxHeartbeats 0
set_option maxRecDepth 180000

noncomputable def tile16 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([4603, 4597, 818, 4060, 2308, 648, 1632, 537, 1811, 1247, 389, 3593] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry1024 : Good model (atOffset tile16 0) :=
  adopt _ _ q4078 (by decide +kernel)
theorem entry1029 : Good model (atOffset tile16 5) :=
  adopt _ _ q4072 (by decide +kernel)
theorem entry1034 : Good model (atOffset tile16 10) :=
  adopt _ _ q708 (by decide +kernel)
theorem entry1039 : Good model (atOffset tile16 15) :=
  adopt _ _ q3695 (by decide +kernel)
theorem entry1044 : Good model (atOffset tile16 20) :=
  adopt _ _ q2024 (by decide +kernel)
theorem entry1049 : Good model (atOffset tile16 25) :=
  adopt _ _ q549 (by decide +kernel)
theorem entry1054 : Good model (atOffset tile16 30) :=
  adopt _ _ q1432 (by decide +kernel)
theorem entry1059 : Good model (atOffset tile16 35) :=
  adopt _ _ q452 (by decide +kernel)
theorem entry1064 : Good model (atOffset tile16 40) :=
  adopt _ _ p206 (by decide +kernel)
theorem entry1069 : Good model (atOffset tile16 45) :=
  adopt _ _ q1099 (by decide +kernel)
theorem entry1074 : Good model (atOffset tile16 50) :=
  adopt _ _ q317 (by decide +kernel)
theorem entry1079 : Good model (atOffset tile16 55) :=
  adopt _ _ q3288 (by decide +kernel)

noncomputable def tile17 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([3592, 3552, 3539, 3528, 3519, 3498, 3401, 3340, 3276, 3217, 937, 917] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry1088 : Good model (atOffset tile17 0) :=
  adopt _ _ q3287 (by decide +kernel)
theorem entry1093 : Good model (atOffset tile17 5) :=
  adopt _ _ q3247 (by decide +kernel)
theorem entry1098 : Good model (atOffset tile17 10) :=
  adopt _ _ q3234 (by decide +kernel)
theorem entry1103 : Good model (atOffset tile17 15) :=
  adopt _ _ q3223 (by decide +kernel)
theorem entry1108 : Good model (atOffset tile17 20) :=
  adopt _ _ q3214 (by decide +kernel)
theorem entry1113 : Good model (atOffset tile17 25) :=
  adopt _ _ q3193 (by decide +kernel)
theorem entry1118 : Good model (atOffset tile17 30) :=
  adopt _ _ q3096 (by decide +kernel)
theorem entry1123 : Good model (atOffset tile17 35) :=
  adopt _ _ q3035 (by decide +kernel)
theorem entry1128 : Good model (atOffset tile17 40) :=
  adopt _ _ q2971 (by decide +kernel)
theorem entry1133 : Good model (atOffset tile17 45) :=
  adopt _ _ q2912 (by decide +kernel)
theorem entry1138 : Good model (atOffset tile17 50) :=
  adopt _ _ q817 (by decide +kernel)
theorem entry1143 : Good model (atOffset tile17 55) :=
  adopt _ _ q797 (by decide +kernel)

noncomputable def tile18 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([911, 882, 1015, 3046, 1103, 1176, 1173, 1158, 1285, 1232, 1425, 1895] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry1152 : Good model (atOffset tile18 0) :=
  adopt _ _ q791 (by decide +kernel)
theorem entry1157 : Good model (atOffset tile18 5) :=
  adopt _ _ q762 (by decide +kernel)
theorem entry1162 : Good model (atOffset tile18 10) :=
  adopt _ _ q889 (by decide +kernel)
theorem entry1167 : Good model (atOffset tile18 15) :=
  adopt _ _ q2741 (by decide +kernel)
theorem entry1172 : Good model (atOffset tile18 20) :=
  adopt _ _ q969 (by decide +kernel)
theorem entry1177 : Good model (atOffset tile18 25) :=
  adopt _ _ q1041 (by decide +kernel)
theorem entry1182 : Good model (atOffset tile18 30) :=
  adopt _ _ q1038 (by decide +kernel)
theorem entry1187 : Good model (atOffset tile18 35) :=
  adopt _ _ q1023 (by decide +kernel)
theorem entry1192 : Good model (atOffset tile18 40) :=
  adopt _ _ q1133 (by decide +kernel)
theorem entry1197 : Good model (atOffset tile18 45) :=
  adopt _ _ q1086 (by decide +kernel)
theorem entry1202 : Good model (atOffset tile18 50) :=
  adopt _ _ q1241 (by decide +kernel)
theorem entry1207 : Good model (atOffset tile18 55) :=
  adopt _ _ q1682 (by decide +kernel)

noncomputable def tile19 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([2056, 1883, 2014, 4778, 4231, 1544, 1502, 1498, 1488, 1481, 1472, 2204] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry1216 : Good model (atOffset tile19 0) :=
  adopt _ _ q1841 (by decide +kernel)
theorem entry1221 : Good model (atOffset tile19 5) :=
  adopt _ _ q1670 (by decide +kernel)
theorem entry1226 : Good model (atOffset tile19 10) :=
  adopt _ _ q1799 (by decide +kernel)
theorem entry1231 : Good model (atOffset tile19 15) :=
  adopt _ _ q4205 (by decide +kernel)
theorem entry1236 : Good model (atOffset tile19 20) :=
  adopt _ _ q3823 (by decide +kernel)
theorem entry1241 : Good model (atOffset tile19 25) :=
  adopt _ _ q1354 (by decide +kernel)
theorem entry1246 : Good model (atOffset tile19 30) :=
  adopt _ _ q1313 (by decide +kernel)
theorem entry1251 : Good model (atOffset tile19 35) :=
  adopt _ _ q1309 (by decide +kernel)
theorem entry1256 : Good model (atOffset tile19 40) :=
  adopt _ _ q1299 (by decide +kernel)
theorem entry1261 : Good model (atOffset tile19 45) :=
  adopt _ _ q1292 (by decide +kernel)
theorem entry1266 : Good model (atOffset tile19 50) :=
  adopt _ _ q1283 (by decide +kernel)
theorem entry1271 : Good model (atOffset tile19 55) :=
  adopt _ _ q1954 (by decide +kernel)

noncomputable def tile20 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([2173, 2155, 1981, 1961, 1939, 1937, 1908, 2131, 2270, 2642, 2612, 2580] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry1280 : Good model (atOffset tile20 0) :=
  adopt _ _ q1935 (by decide +kernel)
theorem entry1285 : Good model (atOffset tile20 5) :=
  adopt _ _ q1921 (by decide +kernel)
theorem entry1290 : Good model (atOffset tile20 10) :=
  adopt _ _ q1767 (by decide +kernel)
theorem entry1295 : Good model (atOffset tile20 15) :=
  adopt _ _ q1747 (by decide +kernel)
theorem entry1300 : Good model (atOffset tile20 20) :=
  adopt _ _ q1725 (by decide +kernel)
theorem entry1305 : Good model (atOffset tile20 25) :=
  adopt _ _ q1723 (by decide +kernel)
theorem entry1310 : Good model (atOffset tile20 30) :=
  adopt _ _ q1694 (by decide +kernel)
theorem entry1315 : Good model (atOffset tile20 35) :=
  adopt _ _ q1906 (by decide +kernel)
theorem entry1320 : Good model (atOffset tile20 40) :=
  adopt _ _ q1993 (by decide +kernel)
theorem entry1325 : Good model (atOffset tile20 45) :=
  adopt _ _ q2344 (by decide +kernel)
theorem entry1330 : Good model (atOffset tile20 50) :=
  adopt _ _ q2314 (by decide +kernel)
theorem entry1335 : Good model (atOffset tile20 55) :=
  adopt _ _ q2282 (by decide +kernel)

noncomputable def tile21 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([2575, 2862, 2798, 2791, 2463, 4561, 4176, 2431, 2415, 2753, 3939, 758] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry1344 : Good model (atOffset tile21 0) :=
  adopt _ _ q2277 (by decide +kernel)
theorem entry1349 : Good model (atOffset tile21 5) :=
  adopt _ _ q2557 (by decide +kernel)
theorem entry1354 : Good model (atOffset tile21 10) :=
  adopt _ _ q2494 (by decide +kernel)
theorem entry1359 : Good model (atOffset tile21 15) :=
  adopt _ _ q2487 (by decide +kernel)
theorem entry1364 : Good model (atOffset tile21 20) :=
  adopt _ _ q2171 (by decide +kernel)
theorem entry1369 : Good model (atOffset tile21 25) :=
  adopt _ _ q4042 (by decide +kernel)
theorem entry1374 : Good model (atOffset tile21 30) :=
  adopt _ _ q3788 (by decide +kernel)
theorem entry1379 : Good model (atOffset tile21 35) :=
  adopt _ _ q2139 (by decide +kernel)
theorem entry1384 : Good model (atOffset tile21 40) :=
  adopt _ _ q2123 (by decide +kernel)
theorem entry1389 : Good model (atOffset tile21 45) :=
  adopt _ _ q2453 (by decide +kernel)
theorem entry1394 : Good model (atOffset tile21 50) :=
  adopt _ _ q3598 (by decide +kernel)
theorem entry1399 : Good model (atOffset tile21 55) :=
  adopt _ _ q648 (by decide +kernel)

noncomputable def tile22 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([746, 4292, 663, 642, 612, 2385, 2276, 2137, 1606, 1100, 494, 1230] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry1408 : Good model (atOffset tile22 0) :=
  adopt _ _ q636 (by decide +kernel)
theorem entry1413 : Good model (atOffset tile22 5) :=
  adopt _ _ q3869 (by decide +kernel)
theorem entry1418 : Good model (atOffset tile22 10) :=
  adopt _ _ q564 (by decide +kernel)
theorem entry1423 : Good model (atOffset tile22 15) :=
  adopt _ _ q543 (by decide +kernel)
theorem entry1428 : Good model (atOffset tile22 20) :=
  adopt _ _ q513 (by decide +kernel)
theorem entry1433 : Good model (atOffset tile22 25) :=
  adopt _ _ q2098 (by decide +kernel)
theorem entry1438 : Good model (atOffset tile22 30) :=
  adopt _ _ p279 (by decide +kernel)
theorem entry1443 : Good model (atOffset tile22 35) :=
  adopt _ _ p227 (by decide +kernel)
theorem entry1448 : Good model (atOffset tile22 40) :=
  adopt _ _ q1410 (by decide +kernel)
theorem entry1453 : Good model (atOffset tile22 45) :=
  adopt _ _ p133 (by decide +kernel)
theorem entry1458 : Good model (atOffset tile22 50) :=
  adopt _ _ q409 (by decide +kernel)
theorem entry1463 : Good model (atOffset tile22 55) :=
  adopt _ _ p145 (by decide +kernel)

noncomputable def tile23 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([736, 735, 399, 423, 368, 297, 3608, 3598, 3472, 3471, 3414, 3393] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry1472 : Good model (atOffset tile23 0) :=
  adopt _ _ q628 (by decide +kernel)
theorem entry1477 : Good model (atOffset tile23 5) :=
  adopt _ _ q627 (by decide +kernel)
theorem entry1482 : Good model (atOffset tile23 10) :=
  adopt _ _ q327 (by decide +kernel)
theorem entry1487 : Good model (atOffset tile23 15) :=
  adopt _ _ q350 (by decide +kernel)
theorem entry1492 : Good model (atOffset tile23 20) :=
  adopt _ _ q296 (by decide +kernel)
theorem entry1497 : Good model (atOffset tile23 25) :=
  adopt _ _ p65 (by decide +kernel)
theorem entry1502 : Good model (atOffset tile23 30) :=
  adopt _ _ q3303 (by decide +kernel)
theorem entry1507 : Good model (atOffset tile23 35) :=
  adopt _ _ q3293 (by decide +kernel)
theorem entry1512 : Good model (atOffset tile23 40) :=
  adopt _ _ q3167 (by decide +kernel)
theorem entry1517 : Good model (atOffset tile23 45) :=
  adopt _ _ q3166 (by decide +kernel)
theorem entry1522 : Good model (atOffset tile23 50) :=
  adopt _ _ q3109 (by decide +kernel)
theorem entry1527 : Good model (atOffset tile23 55) :=
  adopt _ _ q3088 (by decide +kernel)

noncomputable def tile24 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([3388, 3710, 3320, 3317, 3289, 929, 4757, 4584, 1046, 1032, 1016, 1004] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry1536 : Good model (atOffset tile24 0) :=
  adopt _ _ q3083 (by decide +kernel)
theorem entry1541 : Good model (atOffset tile24 5) :=
  adopt _ _ q3404 (by decide +kernel)
theorem entry1546 : Good model (atOffset tile24 10) :=
  adopt _ _ q3015 (by decide +kernel)
theorem entry1551 : Good model (atOffset tile24 15) :=
  adopt _ _ q3012 (by decide +kernel)
theorem entry1556 : Good model (atOffset tile24 20) :=
  adopt _ _ q2984 (by decide +kernel)
theorem entry1561 : Good model (atOffset tile24 25) :=
  adopt _ _ q809 (by decide +kernel)
theorem entry1566 : Good model (atOffset tile24 30) :=
  adopt _ _ p566 (by decide +kernel)
theorem entry1571 : Good model (atOffset tile24 35) :=
  adopt _ _ q4059 (by decide +kernel)
theorem entry1576 : Good model (atOffset tile24 40) :=
  adopt _ _ q920 (by decide +kernel)
theorem entry1581 : Good model (atOffset tile24 45) :=
  adopt _ _ q906 (by decide +kernel)
theorem entry1586 : Good model (atOffset tile24 50) :=
  adopt _ _ q890 (by decide +kernel)
theorem entry1591 : Good model (atOffset tile24 55) :=
  adopt _ _ q878 (by decide +kernel)

noncomputable def tile25 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([3066, 2989, 1130, 2957, 2932, 1109, 2890, 4156, 1786, 1889, 2009, 2075] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry1600 : Good model (atOffset tile25 0) :=
  adopt _ _ q2761 (by decide +kernel)
theorem entry1605 : Good model (atOffset tile25 5) :=
  adopt _ _ q2684 (by decide +kernel)
theorem entry1610 : Good model (atOffset tile25 10) :=
  adopt _ _ q995 (by decide +kernel)
theorem entry1615 : Good model (atOffset tile25 15) :=
  adopt _ _ q2652 (by decide +kernel)
theorem entry1620 : Good model (atOffset tile25 20) :=
  adopt _ _ q2627 (by decide +kernel)
theorem entry1625 : Good model (atOffset tile25 25) :=
  adopt _ _ q974 (by decide +kernel)
theorem entry1630 : Good model (atOffset tile25 30) :=
  adopt _ _ q2585 (by decide +kernel)
theorem entry1635 : Good model (atOffset tile25 35) :=
  adopt _ _ q3772 (by decide +kernel)
theorem entry1640 : Good model (atOffset tile25 40) :=
  adopt _ _ q1582 (by decide +kernel)
theorem entry1645 : Good model (atOffset tile25 45) :=
  adopt _ _ q1676 (by decide +kernel)
theorem entry1650 : Good model (atOffset tile25 50) :=
  adopt _ _ q1794 (by decide +kernel)
theorem entry1655 : Good model (atOffset tile25 55) :=
  adopt _ _ q1858 (by decide +kernel)

noncomputable def tile26 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([4802, 1506, 4000, 1543, 1695, 1449, 2389, 3866, 2108, 1620, 1567, 1677] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry1664 : Good model (atOffset tile26 0) :=
  adopt _ _ p582 (by decide +kernel)
theorem entry1669 : Good model (atOffset tile26 5) :=
  adopt _ _ q1317 (by decide +kernel)
theorem entry1674 : Good model (atOffset tile26 10) :=
  adopt _ _ q3645 (by decide +kernel)
theorem entry1679 : Good model (atOffset tile26 15) :=
  adopt _ _ q1353 (by decide +kernel)
theorem entry1684 : Good model (atOffset tile26 20) :=
  adopt _ _ q1493 (by decide +kernel)
theorem entry1689 : Good model (atOffset tile26 25) :=
  adopt _ _ q1260 (by decide +kernel)
theorem entry1694 : Good model (atOffset tile26 30) :=
  adopt _ _ q2101 (by decide +kernel)
theorem entry1699 : Good model (atOffset tile26 35) :=
  adopt _ _ q3542 (by decide +kernel)
theorem entry1704 : Good model (atOffset tile26 40) :=
  adopt _ _ q1886 (by decide +kernel)
theorem entry1709 : Good model (atOffset tile26 45) :=
  adopt _ _ q1421 (by decide +kernel)
theorem entry1714 : Good model (atOffset tile26 50) :=
  adopt _ _ q1374 (by decide +kernel)
theorem entry1719 : Good model (atOffset tile26 55) :=
  adopt _ _ q1475 (by decide +kernel)

noncomputable def tile27 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([1671, 1747, 1994, 1940, 1929, 2666, 1840, 2592, 2572, 2457, 4322, 4204] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry1728 : Good model (atOffset tile27 0) :=
  adopt _ _ q1469 (by decide +kernel)
theorem entry1733 : Good model (atOffset tile27 5) :=
  adopt _ _ q1543 (by decide +kernel)
theorem entry1738 : Good model (atOffset tile27 10) :=
  adopt _ _ q1780 (by decide +kernel)
theorem entry1743 : Good model (atOffset tile27 15) :=
  adopt _ _ q1726 (by decide +kernel)
theorem entry1748 : Good model (atOffset tile27 20) :=
  adopt _ _ q1715 (by decide +kernel)
theorem entry1753 : Good model (atOffset tile27 25) :=
  adopt _ _ q2368 (by decide +kernel)
theorem entry1758 : Good model (atOffset tile27 30) :=
  adopt _ _ q1627 (by decide +kernel)
theorem entry1763 : Good model (atOffset tile27 35) :=
  adopt _ _ q2294 (by decide +kernel)
theorem entry1768 : Good model (atOffset tile27 40) :=
  adopt _ _ q2274 (by decide +kernel)
theorem entry1773 : Good model (atOffset tile27 45) :=
  adopt _ _ q2165 (by decide +kernel)
theorem entry1778 : Good model (atOffset tile27 50) :=
  adopt _ _ q3885 (by decide +kernel)
theorem entry1783 : Good model (atOffset tile27 55) :=
  adopt _ _ q3804 (by decide +kernel)

noncomputable def tile28 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([2548, 2747, 3738, 1574, 4062, 1565, 840, 808, 3137, 789, 1576, 4427] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry1792 : Good model (atOffset tile28 0) :=
  adopt _ _ q2251 (by decide +kernel)
theorem entry1797 : Good model (atOffset tile28 5) :=
  adopt _ _ q2447 (by decide +kernel)
theorem entry1802 : Good model (atOffset tile28 10) :=
  adopt _ _ q3429 (by decide +kernel)
theorem entry1807 : Good model (atOffset tile28 15) :=
  adopt _ _ q1381 (by decide +kernel)
theorem entry1812 : Good model (atOffset tile28 20) :=
  adopt _ _ q3697 (by decide +kernel)
theorem entry1817 : Good model (atOffset tile28 25) :=
  adopt _ _ q1372 (by decide +kernel)
theorem entry1822 : Good model (atOffset tile28 30) :=
  adopt _ _ p113 (by decide +kernel)
theorem entry1827 : Good model (atOffset tile28 35) :=
  adopt _ _ q698 (by decide +kernel)
theorem entry1832 : Good model (atOffset tile28 40) :=
  adopt _ _ q2832 (by decide +kernel)
theorem entry1837 : Good model (atOffset tile28 45) :=
  adopt _ _ q679 (by decide +kernel)
theorem entry1842 : Good model (atOffset tile28 50) :=
  adopt _ _ q1383 (by decide +kernel)
theorem entry1847 : Good model (atOffset tile28 55) :=
  adopt _ _ p463 (by decide +kernel)

noncomputable def tile29 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([2265, 2203, 1597, 559, 546, 1088, 1077, 517, 502, 498, 3770, 1264] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry1856 : Good model (atOffset tile29 0) :=
  adopt _ _ p275 (by decide +kernel)
theorem entry1861 : Good model (atOffset tile29 5) :=
  adopt _ _ p249 (by decide +kernel)
theorem entry1866 : Good model (atOffset tile29 10) :=
  adopt _ _ q1403 (by decide +kernel)
theorem entry1871 : Good model (atOffset tile29 15) :=
  adopt _ _ q474 (by decide +kernel)
theorem entry1876 : Good model (atOffset tile29 20) :=
  adopt _ _ q461 (by decide +kernel)
theorem entry1881 : Good model (atOffset tile29 25) :=
  adopt _ _ p131 (by decide +kernel)
theorem entry1886 : Good model (atOffset tile29 30) :=
  adopt _ _ p128 (by decide +kernel)
theorem entry1891 : Good model (atOffset tile29 35) :=
  adopt _ _ q432 (by decide +kernel)
theorem entry1896 : Good model (atOffset tile29 40) :=
  adopt _ _ q417 (by decide +kernel)
theorem entry1901 : Good model (atOffset tile29 45) :=
  adopt _ _ q413 (by decide +kernel)
theorem entry1906 : Good model (atOffset tile29 50) :=
  adopt _ _ p315 (by decide +kernel)
theorem entry1911 : Good model (atOffset tile29 55) :=
  adopt _ _ q1115 (by decide +kernel)

noncomputable def tile30 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([1252, 417, 414, 384, 1343, 1341, 3687, 3658, 3565, 3558, 3416, 3377] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry1920 : Good model (atOffset tile30 0) :=
  adopt _ _ q1104 (by decide +kernel)
theorem entry1925 : Good model (atOffset tile30 5) :=
  adopt _ _ q345 (by decide +kernel)
theorem entry1930 : Good model (atOffset tile30 10) :=
  adopt _ _ q342 (by decide +kernel)
theorem entry1935 : Good model (atOffset tile30 15) :=
  adopt _ _ q312 (by decide +kernel)
theorem entry1940 : Good model (atOffset tile30 20) :=
  adopt _ _ q1186 (by decide +kernel)
theorem entry1945 : Good model (atOffset tile30 25) :=
  adopt _ _ q1184 (by decide +kernel)
theorem entry1950 : Good model (atOffset tile30 30) :=
  adopt _ _ q3382 (by decide +kernel)
theorem entry1955 : Good model (atOffset tile30 35) :=
  adopt _ _ q3353 (by decide +kernel)
theorem entry1960 : Good model (atOffset tile30 40) :=
  adopt _ _ q3260 (by decide +kernel)
theorem entry1965 : Good model (atOffset tile30 45) :=
  adopt _ _ q3253 (by decide +kernel)
theorem entry1970 : Good model (atOffset tile30 50) :=
  adopt _ _ q3111 (by decide +kernel)
theorem entry1975 : Good model (atOffset tile30 55) :=
  adopt _ _ q3072 (by decide +kernel)

noncomputable def tile31 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([3325, 3225, 905, 895, 892, 890, 4747, 4682, 1005, 993, 1138, 4370] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry1984 : Good model (atOffset tile31 0) :=
  adopt _ _ q3020 (by decide +kernel)
theorem entry1989 : Good model (atOffset tile31 5) :=
  adopt _ _ q2920 (by decide +kernel)
theorem entry1994 : Good model (atOffset tile31 10) :=
  adopt _ _ q785 (by decide +kernel)
theorem entry1999 : Good model (atOffset tile31 15) :=
  adopt _ _ q775 (by decide +kernel)
theorem entry2004 : Good model (atOffset tile31 20) :=
  adopt _ _ q772 (by decide +kernel)
theorem entry2009 : Good model (atOffset tile31 25) :=
  adopt _ _ q770 (by decide +kernel)
theorem entry2014 : Good model (atOffset tile31 30) :=
  adopt _ _ p562 (by decide +kernel)
theorem entry2019 : Good model (atOffset tile31 35) :=
  adopt _ _ q4135 (by decide +kernel)
theorem entry2024 : Good model (atOffset tile31 40) :=
  adopt _ _ q879 (by decide +kernel)
theorem entry2029 : Good model (atOffset tile31 45) :=
  adopt _ _ q867 (by decide +kernel)
theorem entry2034 : Good model (atOffset tile31 50) :=
  adopt _ _ q1003 (by decide +kernel)
theorem entry2039 : Good model (atOffset tile31 55) :=
  adopt _ _ q3915 (by decide +kernel)

def slots3 : List ℕ := [1024, 1029, 1034, 1039, 1044, 1049, 1054, 1059, 1064, 1069, 1074, 1079, 1088, 1093, 1098, 1103, 1108, 1113, 1118, 1123, 1128, 1133, 1138, 1143, 1152, 1157, 1162, 1167, 1172, 1177, 1182, 1187, 1192, 1197, 1202, 1207, 1216, 1221, 1226, 1231, 1236, 1241, 1246, 1251, 1256, 1261, 1266, 1271, 1280, 1285, 1290, 1295, 1300, 1305, 1310, 1315, 1320, 1325, 1330, 1335, 1344, 1349, 1354, 1359]
noncomputable def bank3 : Four.Batch model :=
  ⟨[atOffset tile16 0, atOffset tile16 5, atOffset tile16 10, atOffset tile16 15, atOffset tile16 20, atOffset tile16 25, atOffset tile16 30, atOffset tile16 35, atOffset tile16 40, atOffset tile16 45, atOffset tile16 50, atOffset tile16 55, atOffset tile17 0, atOffset tile17 5, atOffset tile17 10, atOffset tile17 15, atOffset tile17 20, atOffset tile17 25, atOffset tile17 30, atOffset tile17 35, atOffset tile17 40, atOffset tile17 45, atOffset tile17 50, atOffset tile17 55, atOffset tile18 0, atOffset tile18 5, atOffset tile18 10, atOffset tile18 15, atOffset tile18 20, atOffset tile18 25, atOffset tile18 30, atOffset tile18 35, atOffset tile18 40, atOffset tile18 45, atOffset tile18 50, atOffset tile18 55, atOffset tile19 0, atOffset tile19 5, atOffset tile19 10, atOffset tile19 15, atOffset tile19 20, atOffset tile19 25, atOffset tile19 30, atOffset tile19 35, atOffset tile19 40, atOffset tile19 45, atOffset tile19 50, atOffset tile19 55, atOffset tile20 0, atOffset tile20 5, atOffset tile20 10, atOffset tile20 15, atOffset tile20 20, atOffset tile20 25, atOffset tile20 30, atOffset tile20 35, atOffset tile20 40, atOffset tile20 45, atOffset tile20 50, atOffset tile20 55, atOffset tile21 0, atOffset tile21 5, atOffset tile21 10, atOffset tile21 15], by decide +kernel, push entry1024 (push entry1029 (push entry1034 (push entry1039 (push entry1044 (push entry1049 (push entry1054 (push entry1059 (push entry1064 (push entry1069 (push entry1074 (push entry1079 (push entry1088 (push entry1093 (push entry1098 (push entry1103 (push entry1108 (push entry1113 (push entry1118 (push entry1123 (push entry1128 (push entry1133 (push entry1138 (push entry1143 (push entry1152 (push entry1157 (push entry1162 (push entry1167 (push entry1172 (push entry1177 (push entry1182 (push entry1187 (push entry1192 (push entry1197 (push entry1202 (push entry1207 (push entry1216 (push entry1221 (push entry1226 (push entry1231 (push entry1236 (push entry1241 (push entry1246 (push entry1251 (push entry1256 (push entry1261 (push entry1266 (push entry1271 (push entry1280 (push entry1285 (push entry1290 (push entry1295 (push entry1300 (push entry1305 (push entry1310 (push entry1315 (push entry1320 (push entry1325 (push entry1330 (push entry1335 (push entry1344 (push entry1349 (push entry1354 (push entry1359 (Four.empty model))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩

def slots4 : List ℕ := [1364, 1369, 1374, 1379, 1384, 1389, 1394, 1399, 1408, 1413, 1418, 1423, 1428, 1433, 1438, 1443, 1448, 1453, 1458, 1463, 1472, 1477, 1482, 1487, 1492, 1497, 1502, 1507, 1512, 1517, 1522, 1527, 1536, 1541, 1546, 1551, 1556, 1561, 1566, 1571, 1576, 1581, 1586, 1591, 1600, 1605, 1610, 1615, 1620, 1625, 1630, 1635, 1640, 1645, 1650, 1655, 1664, 1669, 1674, 1679, 1684, 1689, 1694, 1699]
noncomputable def bank4 : Four.Batch model :=
  ⟨[atOffset tile21 20, atOffset tile21 25, atOffset tile21 30, atOffset tile21 35, atOffset tile21 40, atOffset tile21 45, atOffset tile21 50, atOffset tile21 55, atOffset tile22 0, atOffset tile22 5, atOffset tile22 10, atOffset tile22 15, atOffset tile22 20, atOffset tile22 25, atOffset tile22 30, atOffset tile22 35, atOffset tile22 40, atOffset tile22 45, atOffset tile22 50, atOffset tile22 55, atOffset tile23 0, atOffset tile23 5, atOffset tile23 10, atOffset tile23 15, atOffset tile23 20, atOffset tile23 25, atOffset tile23 30, atOffset tile23 35, atOffset tile23 40, atOffset tile23 45, atOffset tile23 50, atOffset tile23 55, atOffset tile24 0, atOffset tile24 5, atOffset tile24 10, atOffset tile24 15, atOffset tile24 20, atOffset tile24 25, atOffset tile24 30, atOffset tile24 35, atOffset tile24 40, atOffset tile24 45, atOffset tile24 50, atOffset tile24 55, atOffset tile25 0, atOffset tile25 5, atOffset tile25 10, atOffset tile25 15, atOffset tile25 20, atOffset tile25 25, atOffset tile25 30, atOffset tile25 35, atOffset tile25 40, atOffset tile25 45, atOffset tile25 50, atOffset tile25 55, atOffset tile26 0, atOffset tile26 5, atOffset tile26 10, atOffset tile26 15, atOffset tile26 20, atOffset tile26 25, atOffset tile26 30, atOffset tile26 35], by decide +kernel, push entry1364 (push entry1369 (push entry1374 (push entry1379 (push entry1384 (push entry1389 (push entry1394 (push entry1399 (push entry1408 (push entry1413 (push entry1418 (push entry1423 (push entry1428 (push entry1433 (push entry1438 (push entry1443 (push entry1448 (push entry1453 (push entry1458 (push entry1463 (push entry1472 (push entry1477 (push entry1482 (push entry1487 (push entry1492 (push entry1497 (push entry1502 (push entry1507 (push entry1512 (push entry1517 (push entry1522 (push entry1527 (push entry1536 (push entry1541 (push entry1546 (push entry1551 (push entry1556 (push entry1561 (push entry1566 (push entry1571 (push entry1576 (push entry1581 (push entry1586 (push entry1591 (push entry1600 (push entry1605 (push entry1610 (push entry1615 (push entry1620 (push entry1625 (push entry1630 (push entry1635 (push entry1640 (push entry1645 (push entry1650 (push entry1655 (push entry1664 (push entry1669 (push entry1674 (push entry1679 (push entry1684 (push entry1689 (push entry1694 (push entry1699 (Four.empty model))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩

def slots5 : List ℕ := [1704, 1709, 1714, 1719, 1728, 1733, 1738, 1743, 1748, 1753, 1758, 1763, 1768, 1773, 1778, 1783, 1792, 1797, 1802, 1807, 1812, 1817, 1822, 1827, 1832, 1837, 1842, 1847, 1856, 1861, 1866, 1871, 1876, 1881, 1886, 1891, 1896, 1901, 1906, 1911, 1920, 1925, 1930, 1935, 1940, 1945, 1950, 1955, 1960, 1965, 1970, 1975, 1984, 1989, 1994, 1999, 2004, 2009, 2014, 2019, 2024, 2029, 2034, 2039]
noncomputable def bank5 : Four.Batch model :=
  ⟨[atOffset tile26 40, atOffset tile26 45, atOffset tile26 50, atOffset tile26 55, atOffset tile27 0, atOffset tile27 5, atOffset tile27 10, atOffset tile27 15, atOffset tile27 20, atOffset tile27 25, atOffset tile27 30, atOffset tile27 35, atOffset tile27 40, atOffset tile27 45, atOffset tile27 50, atOffset tile27 55, atOffset tile28 0, atOffset tile28 5, atOffset tile28 10, atOffset tile28 15, atOffset tile28 20, atOffset tile28 25, atOffset tile28 30, atOffset tile28 35, atOffset tile28 40, atOffset tile28 45, atOffset tile28 50, atOffset tile28 55, atOffset tile29 0, atOffset tile29 5, atOffset tile29 10, atOffset tile29 15, atOffset tile29 20, atOffset tile29 25, atOffset tile29 30, atOffset tile29 35, atOffset tile29 40, atOffset tile29 45, atOffset tile29 50, atOffset tile29 55, atOffset tile30 0, atOffset tile30 5, atOffset tile30 10, atOffset tile30 15, atOffset tile30 20, atOffset tile30 25, atOffset tile30 30, atOffset tile30 35, atOffset tile30 40, atOffset tile30 45, atOffset tile30 50, atOffset tile30 55, atOffset tile31 0, atOffset tile31 5, atOffset tile31 10, atOffset tile31 15, atOffset tile31 20, atOffset tile31 25, atOffset tile31 30, atOffset tile31 35, atOffset tile31 40, atOffset tile31 45, atOffset tile31 50, atOffset tile31 55], by decide +kernel, push entry1704 (push entry1709 (push entry1714 (push entry1719 (push entry1728 (push entry1733 (push entry1738 (push entry1743 (push entry1748 (push entry1753 (push entry1758 (push entry1763 (push entry1768 (push entry1773 (push entry1778 (push entry1783 (push entry1792 (push entry1797 (push entry1802 (push entry1807 (push entry1812 (push entry1817 (push entry1822 (push entry1827 (push entry1832 (push entry1837 (push entry1842 (push entry1847 (push entry1856 (push entry1861 (push entry1866 (push entry1871 (push entry1876 (push entry1881 (push entry1886 (push entry1891 (push entry1896 (push entry1901 (push entry1906 (push entry1911 (push entry1920 (push entry1925 (push entry1930 (push entry1935 (push entry1940 (push entry1945 (push entry1950 (push entry1955 (push entry1960 (push entry1965 (push entry1970 (push entry1975 (push entry1984 (push entry1989 (push entry1994 (push entry1999 (push entry2004 (push entry2009 (push entry2014 (push entry2019 (push entry2024 (push entry2029 (push entry2034 (push entry2039 (Four.empty model))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩

noncomputable def secondPortion : ℕ := by
  run_tac
    let read : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun slot => do
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.Enlarged.Dictionary ("tile" ++ toString (slot / 64))
      let some e := (← Lean.getConstInfo key).value? | throwError "missing packed lanes"
      let some packed := e.consumeMData.rawNatLit? | throwError "expected packed natural literal"
      return atOffset packed (slot % 64)
    let w ← proposed read [(0x2e7a8e28d7b5c6f5145d1718b0208292bbeeb789dbe60b28a5d1136253cbbca37902a523395ec825699e6f45f3a33b5ac55027995a1d825d8295135845b22f6b6c6eba9b9395a69655c6765b964702bd1c32b76257722d504766d7445614fa78071063cfa8f8f5ccc6895ef366bc76438409b92da58478b54ca30a7aeabd84a847c84ab4ccec90768b9a6ed4d69fc90084be76c7a192dc562036e65994ee570c, slots3), (0x65494ede1a5d2748d37541387e07661021722e96b790e5deeca778e8d77811346878dc19a26a33777e11922262abd7e749bb3c3166edd0c024ab1f1864b94816009dc6072b2041f1810da7ba19269f2f18bac77109a77a220e41eb27d0560ea6b53c58000703b22ba27acb602f191f3694e9ee759a5a146e083077a2e0633247b8d0ac5d232c70381814f17e610dbd42e4baeb8bab2b1b87d05454343c30068e, slots4), (0xab3406b0064672f8dfafd7410eb9805cf45ea2f41600eee8813f9c0e85a9a3d83952d5b9d4795ce96f870f6b5332e525faf394caf820fbebeeaac21496618908ce25ab3e92972ce8b1af67b226c8b0cb8f0e9e4f208c3a4a056ec1ac5ae52e8306e96551dcf81bb450999768b33c6e1682767c4ec32618c5c75c5a0e7d3bd22b79770402f4d0bb723214da7c370bcd542495ac6f172864de4d8a94892813864e, slots5)]
    Lean.Elab.Tactic.closeMainGoal `proposed (Lean.mkRawNatLit w)

private theorem secondPortionOK : Four.Done model secondPortion :=
  Four.verify checkedKit [(Four.inflate 0x2e7a8e28d7b5c6f5145d1718b0208292bbeeb789dbe60b28a5d1136253cbbca37902a523395ec825699e6f45f3a33b5ac55027995a1d825d8295135845b22f6b6c6eba9b9395a69655c6765b964702bd1c32b76257722d504766d7445614fa78071063cfa8f8f5ccc6895ef366bc76438409b92da58478b54ca30a7aeabd84a847c84ab4ccec90768b9a6ed4d69fc90084be76c7a192dc562036e65994ee570c, bank3), (Four.inflate 0x65494ede1a5d2748d37541387e07661021722e96b790e5deeca778e8d77811346878dc19a26a33777e11922262abd7e749bb3c3166edd0c024ab1f1864b94816009dc6072b2041f1810da7ba19269f2f18bac77109a77a220e41eb27d0560ea6b53c58000703b22ba27acb602f191f3694e9ee759a5a146e083077a2e0633247b8d0ac5d232c70381814f17e610dbd42e4baeb8bab2b1b87d05454343c30068e, bank4), (Four.inflate 0xab3406b0064672f8dfafd7410eb9805cf45ea2f41600eee8813f9c0e85a9a3d83952d5b9d4795ce96f870f6b5332e525faf394caf820fbebeeaac21496618908ce25ab3e92972ce8b1af67b226c8b0cb8f0e9e4f208c3a4a056ec1ac5ae52e8306e96551dcf81bb450999768b33c6e1682767c4ec32618c5c75c5a0e7d3bd22b79770402f4d0bb723214da7c370bcd542495ac6f172864de4d8a94892813864e, bank5)] (by decide +kernel) secondPortion (by decide +kernel)

noncomputable def tile32 : ℕ := by
  run_tac
    let mut total := 0
    for key in [``layerZeroTileZeroPartZero, ``secondPortion] do
      let some e := (← Lean.getConstInfo key).value? | throwError "missing partial vector"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal for partial"
      total := total + r
    Lean.Elab.Tactic.closeMainGoal `combined (Lean.mkRawNatLit (normalize total))

theorem tile32OK : Four.Done model tile32 :=
  Four.merge checkedKit [⟨layerZeroTileZeroPartZero,layerZeroTileZeroPartZeroOK⟩, ⟨secondPortion,secondPortionOK⟩] (by decide +kernel) tile32 (by decide +kernel)
theorem entry2048 : Good model (atOffset tile32 0) :=
  Four.recover (s:=model) ExactPrefix.fiveMask_ok tile32OK 0 (by decide)
theorem entry2064 : Good model (atOffset tile32 16) :=
  Four.recover (s:=model) ExactPrefix.fiveMask_ok tile32OK 1 (by decide)
theorem entry2080 : Good model (atOffset tile32 32) :=
  Four.recover (s:=model) ExactPrefix.fiveMask_ok tile32OK 2 (by decide)
theorem entry2096 : Good model (atOffset tile32 48) :=
  Four.recover (s:=model) ExactPrefix.fiveMask_ok tile32OK 3 (by decide)
#print axioms tile32OK
#print axioms entry2096
end MultiplicationBudget.BReflection.TransferWide.System019.Enlarged.Dictionary
