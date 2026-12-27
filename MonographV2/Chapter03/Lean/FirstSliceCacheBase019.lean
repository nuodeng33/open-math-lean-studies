module
public import FirstSliceCaps019
public import FirstSliceBulk019M00031
meta import FirstSliceCaps019
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.Enlarged.Dictionary
open MultiplicationBudget.BReflection.TransferWide.Packet
open MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
set_option maxHeartbeats 0
set_option maxRecDepth 180000

noncomputable def tile0 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([4300, 3635, 3669, 1896, 2526, 834, 1982, 1915, 803, 2408, 388, 3008] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry0 : Good model (atOffset tile0 0) :=
  adopt _ _ p426 (by decide +kernel)
theorem entry5 : Good model (atOffset tile0 5) :=
  adopt _ _ q3330 (by decide +kernel)
theorem entry10 : Good model (atOffset tile0 10) :=
  adopt _ _ q3364 (by decide +kernel)
theorem entry15 : Good model (atOffset tile0 15) :=
  adopt _ _ q1683 (by decide +kernel)
theorem entry20 : Good model (atOffset tile0 20) :=
  adopt _ _ q2230 (by decide +kernel)
theorem entry25 : Good model (atOffset tile0 25) :=
  adopt _ _ p111 (by decide +kernel)
theorem entry30 : Good model (atOffset tile0 30) :=
  adopt _ _ q1768 (by decide +kernel)
theorem entry35 : Good model (atOffset tile0 35) :=
  adopt _ _ q1701 (by decide +kernel)
theorem entry40 : Good model (atOffset tile0 40) :=
  adopt _ _ q693 (by decide +kernel)
theorem entry45 : Good model (atOffset tile0 45) :=
  adopt _ _ p290 (by decide +kernel)
theorem entry50 : Good model (atOffset tile0 50) :=
  adopt _ _ q316 (by decide +kernel)
theorem entry55 : Good model (atOffset tile0 55) :=
  adopt _ _ q2703 (by decide +kernel)

noncomputable def tile1 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([2984, 751, 500, 1402, 1241, 3568, 3435, 3713, 4704, 4602, 1314, 2874] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry64 : Good model (atOffset tile1 0) :=
  adopt _ _ q2679 (by decide +kernel)
theorem entry69 : Good model (atOffset tile1 5) :=
  adopt _ _ q641 (by decide +kernel)
theorem entry74 : Good model (atOffset tile1 10) :=
  adopt _ _ q415 (by decide +kernel)
theorem entry79 : Good model (atOffset tile1 15) :=
  adopt _ _ p175 (by decide +kernel)
theorem entry84 : Good model (atOffset tile1 20) :=
  adopt _ _ q1093 (by decide +kernel)
theorem entry89 : Good model (atOffset tile1 25) :=
  adopt _ _ q3263 (by decide +kernel)
theorem entry94 : Good model (atOffset tile1 30) :=
  adopt _ _ q3130 (by decide +kernel)
theorem entry99 : Good model (atOffset tile1 35) :=
  adopt _ _ q3407 (by decide +kernel)
theorem entry104 : Good model (atOffset tile1 40) :=
  adopt _ _ q4157 (by decide +kernel)
theorem entry109 : Good model (atOffset tile1 45) :=
  adopt _ _ q4077 (by decide +kernel)
theorem entry114 : Good model (atOffset tile1 50) :=
  adopt _ _ q1162 (by decide +kernel)
theorem entry119 : Good model (atOffset tile1 55) :=
  adopt _ _ q2569 (by decide +kernel)

noncomputable def tile2 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([2101, 4677, 785, 617, 2404, 891, 2905, 1310, 1287, 1480, 3878, 1931] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry128 : Good model (atOffset tile2 0) :=
  adopt _ _ q1882 (by decide +kernel)
theorem entry133 : Good model (atOffset tile2 5) :=
  adopt _ _ q4130 (by decide +kernel)
theorem entry138 : Good model (atOffset tile2 10) :=
  adopt _ _ q675 (by decide +kernel)
theorem entry143 : Good model (atOffset tile2 15) :=
  adopt _ _ q518 (by decide +kernel)
theorem entry148 : Good model (atOffset tile2 20) :=
  adopt _ _ p289 (by decide +kernel)
theorem entry153 : Good model (atOffset tile2 25) :=
  adopt _ _ q771 (by decide +kernel)
theorem entry158 : Good model (atOffset tile2 30) :=
  adopt _ _ q2600 (by decide +kernel)
theorem entry163 : Good model (atOffset tile2 35) :=
  adopt _ _ q1158 (by decide +kernel)
theorem entry168 : Good model (atOffset tile2 40) :=
  adopt _ _ q1135 (by decide +kernel)
theorem entry173 : Good model (atOffset tile2 45) :=
  adopt _ _ q1291 (by decide +kernel)
theorem entry178 : Good model (atOffset tile2 50) :=
  adopt _ _ q3553 (by decide +kernel)
theorem entry183 : Good model (atOffset tile2 55) :=
  adopt _ _ q1717 (by decide +kernel)

noncomputable def tile3 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([2661, 2525, 407, 1212, 347, 3691, 3357, 1054, 1031, 1113, 1879, 4148] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry192 : Good model (atOffset tile3 0) :=
  adopt _ _ q2363 (by decide +kernel)
theorem entry197 : Good model (atOffset tile3 5) :=
  adopt _ _ q2229 (by decide +kernel)
theorem entry202 : Good model (atOffset tile3 10) :=
  adopt _ _ q335 (by decide +kernel)
theorem entry207 : Good model (atOffset tile3 15) :=
  adopt _ _ p140 (by decide +kernel)
theorem entry212 : Good model (atOffset tile3 20) :=
  adopt _ _ q275 (by decide +kernel)
theorem entry217 : Good model (atOffset tile3 25) :=
  adopt _ _ q3386 (by decide +kernel)
theorem entry222 : Good model (atOffset tile3 30) :=
  adopt _ _ q3052 (by decide +kernel)
theorem entry227 : Good model (atOffset tile3 35) :=
  adopt _ _ q928 (by decide +kernel)
theorem entry232 : Good model (atOffset tile3 40) :=
  adopt _ _ q905 (by decide +kernel)
theorem entry237 : Good model (atOffset tile3 45) :=
  adopt _ _ q978 (by decide +kernel)
theorem entry242 : Good model (atOffset tile3 50) :=
  adopt _ _ q1666 (by decide +kernel)
theorem entry247 : Good model (atOffset tile3 55) :=
  adopt _ _ q3764 (by decide +kernel)

noncomputable def tile4 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([4399, 4090, 4070, 1482, 1559, 2003, 1960, 1918, 2687, 3141, 637, 622] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry256 : Good model (atOffset tile4 0) :=
  adopt _ _ q3941 (by decide +kernel)
theorem entry261 : Good model (atOffset tile4 5) :=
  adopt _ _ q3724 (by decide +kernel)
theorem entry266 : Good model (atOffset tile4 10) :=
  adopt _ _ q3705 (by decide +kernel)
theorem entry271 : Good model (atOffset tile4 15) :=
  adopt _ _ q1293 (by decide +kernel)
theorem entry276 : Good model (atOffset tile4 20) :=
  adopt _ _ q1366 (by decide +kernel)
theorem entry281 : Good model (atOffset tile4 25) :=
  adopt _ _ q1789 (by decide +kernel)
theorem entry286 : Good model (atOffset tile4 30) :=
  adopt _ _ q1746 (by decide +kernel)
theorem entry291 : Good model (atOffset tile4 35) :=
  adopt _ _ q1704 (by decide +kernel)
theorem entry296 : Good model (atOffset tile4 40) :=
  adopt _ _ q2389 (by decide +kernel)
theorem entry301 : Good model (atOffset tile4 45) :=
  adopt _ _ q2836 (by decide +kernel)
theorem entry306 : Good model (atOffset tile4 50) :=
  adopt _ _ q538 (by decide +kernel)
theorem entry311 : Good model (atOffset tile4 55) :=
  adopt _ _ q523 (by decide +kernel)

noncomputable def tile5 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([2379, 4759, 2107, 1553, 1099, 544, 365, 354, 336, 3688, 3601, 3520] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry320 : Good model (atOffset tile5 0) :=
  adopt _ _ q2092 (by decide +kernel)
theorem entry325 : Good model (atOffset tile5 5) :=
  adopt _ _ p567 (by decide +kernel)
theorem entry330 : Good model (atOffset tile5 10) :=
  adopt _ _ p221 (by decide +kernel)
theorem entry335 : Good model (atOffset tile5 15) :=
  adopt _ _ p192 (by decide +kernel)
theorem entry340 : Good model (atOffset tile5 20) :=
  adopt _ _ q966 (by decide +kernel)
theorem entry345 : Good model (atOffset tile5 25) :=
  adopt _ _ q459 (by decide +kernel)
theorem entry350 : Good model (atOffset tile5 30) :=
  adopt _ _ q293 (by decide +kernel)
theorem entry355 : Good model (atOffset tile5 35) :=
  adopt _ _ q282 (by decide +kernel)
theorem entry360 : Good model (atOffset tile5 40) :=
  adopt _ _ p70 (by decide +kernel)
theorem entry365 : Good model (atOffset tile5 45) :=
  adopt _ _ q3383 (by decide +kernel)
theorem entry370 : Good model (atOffset tile5 50) :=
  adopt _ _ q3296 (by decide +kernel)
theorem entry375 : Good model (atOffset tile5 55) :=
  adopt _ _ q3215 (by decide +kernel)

noncomputable def tile6 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([3367, 3328, 3322, 3291, 3280, 952, 997, 3029, 1117, 2965, 4772, 4237] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry384 : Good model (atOffset tile6 0) :=
  adopt _ _ q3062 (by decide +kernel)
theorem entry389 : Good model (atOffset tile6 5) :=
  adopt _ _ q3023 (by decide +kernel)
theorem entry394 : Good model (atOffset tile6 10) :=
  adopt _ _ q3017 (by decide +kernel)
theorem entry399 : Good model (atOffset tile6 15) :=
  adopt _ _ q2986 (by decide +kernel)
theorem entry404 : Good model (atOffset tile6 20) :=
  adopt _ _ q2975 (by decide +kernel)
theorem entry409 : Good model (atOffset tile6 25) :=
  adopt _ _ p120 (by decide +kernel)
theorem entry414 : Good model (atOffset tile6 30) :=
  adopt _ _ q871 (by decide +kernel)
theorem entry419 : Good model (atOffset tile6 35) :=
  adopt _ _ q2724 (by decide +kernel)
theorem entry424 : Good model (atOffset tile6 40) :=
  adopt _ _ q982 (by decide +kernel)
theorem entry429 : Good model (atOffset tile6 45) :=
  adopt _ _ q2660 (by decide +kernel)
theorem entry434 : Good model (atOffset tile6 50) :=
  adopt _ _ q4200 (by decide +kernel)
theorem entry439 : Good model (atOffset tile6 55) :=
  adopt _ _ q3829 (by decide +kernel)

noncomputable def tile7 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([1507, 1965, 1946, 1942, 1921, 4466, 2352, 3216, 806, 615, 614, 555] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry448 : Good model (atOffset tile7 0) :=
  adopt _ _ q1318 (by decide +kernel)
theorem entry453 : Good model (atOffset tile7 5) :=
  adopt _ _ q1751 (by decide +kernel)
theorem entry458 : Good model (atOffset tile7 10) :=
  adopt _ _ q1732 (by decide +kernel)
theorem entry463 : Good model (atOffset tile7 15) :=
  adopt _ _ q1728 (by decide +kernel)
theorem entry468 : Good model (atOffset tile7 20) :=
  adopt _ _ q1707 (by decide +kernel)
theorem entry473 : Good model (atOffset tile7 25) :=
  adopt _ _ q3988 (by decide +kernel)
theorem entry478 : Good model (atOffset tile7 30) :=
  adopt _ _ q2067 (by decide +kernel)
theorem entry483 : Good model (atOffset tile7 35) :=
  adopt _ _ q2911 (by decide +kernel)
theorem entry488 : Good model (atOffset tile7 40) :=
  adopt _ _ q696 (by decide +kernel)
theorem entry493 : Good model (atOffset tile7 45) :=
  adopt _ _ q516 (by decide +kernel)
theorem entry498 : Good model (atOffset tile7 50) :=
  adopt _ _ q515 (by decide +kernel)
theorem entry503 : Good model (atOffset tile7 55) :=
  adopt _ _ q470 (by decide +kernel)

noncomputable def tile8 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([3742, 408, 301, 3449, 3420, 3396, 3372, 3254, 3238, 3195, 3706, 4619] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry512 : Good model (atOffset tile8 0) :=
  adopt _ _ p310 (by decide +kernel)
theorem entry517 : Good model (atOffset tile8 5) :=
  adopt _ _ q336 (by decide +kernel)
theorem entry522 : Good model (atOffset tile8 10) :=
  adopt _ _ p67 (by decide +kernel)
theorem entry527 : Good model (atOffset tile8 15) :=
  adopt _ _ q3144 (by decide +kernel)
theorem entry532 : Good model (atOffset tile8 20) :=
  adopt _ _ q3115 (by decide +kernel)
theorem entry537 : Good model (atOffset tile8 25) :=
  adopt _ _ q3091 (by decide +kernel)
theorem entry542 : Good model (atOffset tile8 30) :=
  adopt _ _ q3067 (by decide +kernel)
theorem entry547 : Good model (atOffset tile8 35) :=
  adopt _ _ q2949 (by decide +kernel)
theorem entry552 : Good model (atOffset tile8 40) :=
  adopt _ _ q2933 (by decide +kernel)
theorem entry557 : Good model (atOffset tile8 45) :=
  adopt _ _ q2890 (by decide +kernel)
theorem entry562 : Good model (atOffset tile8 50) :=
  adopt _ _ q3400 (by decide +kernel)
theorem entry567 : Good model (atOffset tile8 55) :=
  adopt _ _ q4093 (by decide +kernel)

noncomputable def tile9 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([4606, 970, 985, 1118, 4414, 2970, 2927, 1897, 1885, 1863, 2081, 4226] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry576 : Good model (atOffset tile9 0) :=
  adopt _ _ q4081 (by decide +kernel)
theorem entry581 : Good model (atOffset tile9 5) :=
  adopt _ _ q846 (by decide +kernel)
theorem entry586 : Good model (atOffset tile9 10) :=
  adopt _ _ q859 (by decide +kernel)
theorem entry591 : Good model (atOffset tile9 15) :=
  adopt _ _ q983 (by decide +kernel)
theorem entry596 : Good model (atOffset tile9 20) :=
  adopt _ _ q3956 (by decide +kernel)
theorem entry601 : Good model (atOffset tile9 25) :=
  adopt _ _ q2665 (by decide +kernel)
theorem entry606 : Good model (atOffset tile9 30) :=
  adopt _ _ q2622 (by decide +kernel)
theorem entry611 : Good model (atOffset tile9 35) :=
  adopt _ _ q1684 (by decide +kernel)
theorem entry616 : Good model (atOffset tile9 40) :=
  adopt _ _ q1672 (by decide +kernel)
theorem entry621 : Good model (atOffset tile9 45) :=
  adopt _ _ q1650 (by decide +kernel)
theorem entry626 : Good model (atOffset tile9 50) :=
  adopt _ _ q1864 (by decide +kernel)
theorem entry631 : Good model (atOffset tile9 55) :=
  adopt _ _ q3818 (by decide +kernel)

noncomputable def tile10 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([4088, 2371, 1602, 1690, 1685, 1665, 1710, 2599, 3760, 3808, 3850, 3243] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry640 : Good model (atOffset tile10 0) :=
  adopt _ _ q3722 (by decide +kernel)
theorem entry645 : Good model (atOffset tile10 5) :=
  adopt _ _ q2085 (by decide +kernel)
theorem entry650 : Good model (atOffset tile10 10) :=
  adopt _ _ q1407 (by decide +kernel)
theorem entry655 : Good model (atOffset tile10 15) :=
  adopt _ _ q1488 (by decide +kernel)
theorem entry660 : Good model (atOffset tile10 20) :=
  adopt _ _ q1483 (by decide +kernel)
theorem entry665 : Good model (atOffset tile10 25) :=
  adopt _ _ q1463 (by decide +kernel)
theorem entry670 : Good model (atOffset tile10 30) :=
  adopt _ _ q1507 (by decide +kernel)
theorem entry675 : Good model (atOffset tile10 35) :=
  adopt _ _ q2301 (by decide +kernel)
theorem entry680 : Good model (atOffset tile10 40) :=
  adopt _ _ q3447 (by decide +kernel)
theorem entry685 : Good model (atOffset tile10 45) :=
  adopt _ _ q3491 (by decide +kernel)
theorem entry690 : Good model (atOffset tile10 50) :=
  adopt _ _ q3528 (by decide +kernel)
theorem entry695 : Good model (atOffset tile10 55) :=
  adopt _ _ q2938 (by decide +kernel)

noncomputable def tile11 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([3231, 1701, 633, 2234, 1633, 597, 514, 509, 1363, 1259, 374, 1190] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry704 : Good model (atOffset tile11 0) :=
  adopt _ _ q2926 (by decide +kernel)
theorem entry709 : Good model (atOffset tile11 5) :=
  adopt _ _ q1499 (by decide +kernel)
theorem entry714 : Good model (atOffset tile11 10) :=
  adopt _ _ q534 (by decide +kernel)
theorem entry719 : Good model (atOffset tile11 15) :=
  adopt _ _ p262 (by decide +kernel)
theorem entry724 : Good model (atOffset tile11 20) :=
  adopt _ _ q1433 (by decide +kernel)
theorem entry729 : Good model (atOffset tile11 25) :=
  adopt _ _ p92 (by decide +kernel)
theorem entry734 : Good model (atOffset tile11 30) :=
  adopt _ _ q429 (by decide +kernel)
theorem entry739 : Good model (atOffset tile11 35) :=
  adopt _ _ q424 (by decide +kernel)
theorem entry744 : Good model (atOffset tile11 40) :=
  adopt _ _ p161 (by decide +kernel)
theorem entry749 : Good model (atOffset tile11 45) :=
  adopt _ _ q1111 (by decide +kernel)
theorem entry754 : Good model (atOffset tile11 50) :=
  adopt _ _ q302 (by decide +kernel)
theorem entry759 : Good model (atOffset tile11 55) :=
  adopt _ _ q1055 (by decide +kernel)

noncomputable def tile12 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([335, 713, 3397, 3262, 926, 3128, 4600, 1009, 4383, 3072, 3048, 1163] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry768 : Good model (atOffset tile12 0) :=
  adopt _ _ q265 (by decide +kernel)
theorem entry773 : Good model (atOffset tile12 5) :=
  adopt _ _ q608 (by decide +kernel)
theorem entry778 : Good model (atOffset tile12 10) :=
  adopt _ _ q3092 (by decide +kernel)
theorem entry783 : Good model (atOffset tile12 15) :=
  adopt _ _ q2957 (by decide +kernel)
theorem entry788 : Good model (atOffset tile12 20) :=
  adopt _ _ q806 (by decide +kernel)
theorem entry793 : Good model (atOffset tile12 25) :=
  adopt _ _ q2823 (by decide +kernel)
theorem entry798 : Good model (atOffset tile12 30) :=
  adopt _ _ q4075 (by decide +kernel)
theorem entry803 : Good model (atOffset tile12 35) :=
  adopt _ _ q883 (by decide +kernel)
theorem entry808 : Good model (atOffset tile12 40) :=
  adopt _ _ q3928 (by decide +kernel)
theorem entry813 : Good model (atOffset tile12 45) :=
  adopt _ _ q2767 (by decide +kernel)
theorem entry818 : Good model (atOffset tile12 50) :=
  adopt _ _ q2743 (by decide +kernel)
theorem entry823 : Good model (atOffset tile12 55) :=
  adopt _ _ q1028 (by decide +kernel)

noncomputable def tile13 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([2991, 2947, 1308, 1791, 1764, 1757, 2035, 2084, 4411, 1514, 1493, 1475] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry832 : Good model (atOffset tile13 0) :=
  adopt _ _ q2686 (by decide +kernel)
theorem entry837 : Good model (atOffset tile13 5) :=
  adopt _ _ q2642 (by decide +kernel)
theorem entry842 : Good model (atOffset tile13 10) :=
  adopt _ _ q1156 (by decide +kernel)
theorem entry847 : Good model (atOffset tile13 15) :=
  adopt _ _ q1587 (by decide +kernel)
theorem entry852 : Good model (atOffset tile13 20) :=
  adopt _ _ q1560 (by decide +kernel)
theorem entry857 : Good model (atOffset tile13 25) :=
  adopt _ _ q1553 (by decide +kernel)
theorem entry862 : Good model (atOffset tile13 30) :=
  adopt _ _ q1820 (by decide +kernel)
theorem entry867 : Good model (atOffset tile13 35) :=
  adopt _ _ q1867 (by decide +kernel)
theorem entry872 : Good model (atOffset tile13 40) :=
  adopt _ _ q3953 (by decide +kernel)
theorem entry877 : Good model (atOffset tile13 45) :=
  adopt _ _ q1325 (by decide +kernel)
theorem entry882 : Good model (atOffset tile13 50) :=
  adopt _ _ q1304 (by decide +kernel)
theorem entry887 : Good model (atOffset tile13 55) :=
  adopt _ _ q1286 (by decide +kernel)

noncomputable def tile14 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([1459, 1451, 4202, 2168, 2114, 1681, 1751, 1750, 1736, 1999, 2705, 2202] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry896 : Good model (atOffset tile14 0) :=
  adopt _ _ q1270 (by decide +kernel)
theorem entry901 : Good model (atOffset tile14 5) :=
  adopt _ _ q1262 (by decide +kernel)
theorem entry906 : Good model (atOffset tile14 10) :=
  adopt _ _ q3803 (by decide +kernel)
theorem entry911 : Good model (atOffset tile14 15) :=
  adopt _ _ q1932 (by decide +kernel)
theorem entry916 : Good model (atOffset tile14 20) :=
  adopt _ _ q1892 (by decide +kernel)
theorem entry921 : Good model (atOffset tile14 25) :=
  adopt _ _ q1479 (by decide +kernel)
theorem entry926 : Good model (atOffset tile14 30) :=
  adopt _ _ q1547 (by decide +kernel)
theorem entry931 : Good model (atOffset tile14 35) :=
  adopt _ _ q1546 (by decide +kernel)
theorem entry936 : Good model (atOffset tile14 40) :=
  adopt _ _ q1532 (by decide +kernel)
theorem entry941 : Good model (atOffset tile14 45) :=
  adopt _ _ q1785 (by decide +kernel)
theorem entry946 : Good model (atOffset tile14 50) :=
  adopt _ _ q2407 (by decide +kernel)
theorem entry951 : Good model (atOffset tile14 55) :=
  adopt _ _ q1953 (by decide +kernel)

noncomputable def tile15 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([2396, 2818, 2469, 4385, 3794, 3918, 3927, 4118, 4390, 2378, 1585, 1258] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry960 : Good model (atOffset tile15 0) :=
  adopt _ _ q2107 (by decide +kernel)
theorem entry965 : Good model (atOffset tile15 5) :=
  adopt _ _ q2514 (by decide +kernel)
theorem entry970 : Good model (atOffset tile15 10) :=
  adopt _ _ q2177 (by decide +kernel)
theorem entry975 : Good model (atOffset tile15 15) :=
  adopt _ _ q3929 (by decide +kernel)
theorem entry980 : Good model (atOffset tile15 20) :=
  adopt _ _ q3477 (by decide +kernel)
theorem entry985 : Good model (atOffset tile15 25) :=
  adopt _ _ q3583 (by decide +kernel)
theorem entry990 : Good model (atOffset tile15 30) :=
  adopt _ _ q3589 (by decide +kernel)
theorem entry995 : Good model (atOffset tile15 35) :=
  adopt _ _ q3744 (by decide +kernel)
theorem entry1000 : Good model (atOffset tile15 40) :=
  adopt _ _ q3932 (by decide +kernel)
theorem entry1005 : Good model (atOffset tile15 45) :=
  adopt _ _ q2091 (by decide +kernel)
theorem entry1010 : Good model (atOffset tile15 50) :=
  adopt _ _ q1391 (by decide +kernel)
theorem entry1015 : Good model (atOffset tile15 55) :=
  adopt _ _ q1110 (by decide +kernel)

def slots0 : List ℕ := [0, 5, 10, 15, 20, 25, 30, 35, 40, 45, 50, 55, 64, 69, 74, 79, 84, 89, 94, 99, 104, 109, 114, 119, 128, 133, 138, 143, 148, 153, 158, 163, 168, 173, 178, 183, 192, 197, 202, 207, 212, 217, 222, 227, 232, 237, 242, 247, 256, 261, 266, 271, 276, 281, 286, 291, 296, 301, 306, 311, 320, 325, 330, 335]
noncomputable def bank0 : Four.Batch model :=
  ⟨[atOffset tile0 0, atOffset tile0 5, atOffset tile0 10, atOffset tile0 15, atOffset tile0 20, atOffset tile0 25, atOffset tile0 30, atOffset tile0 35, atOffset tile0 40, atOffset tile0 45, atOffset tile0 50, atOffset tile0 55, atOffset tile1 0, atOffset tile1 5, atOffset tile1 10, atOffset tile1 15, atOffset tile1 20, atOffset tile1 25, atOffset tile1 30, atOffset tile1 35, atOffset tile1 40, atOffset tile1 45, atOffset tile1 50, atOffset tile1 55, atOffset tile2 0, atOffset tile2 5, atOffset tile2 10, atOffset tile2 15, atOffset tile2 20, atOffset tile2 25, atOffset tile2 30, atOffset tile2 35, atOffset tile2 40, atOffset tile2 45, atOffset tile2 50, atOffset tile2 55, atOffset tile3 0, atOffset tile3 5, atOffset tile3 10, atOffset tile3 15, atOffset tile3 20, atOffset tile3 25, atOffset tile3 30, atOffset tile3 35, atOffset tile3 40, atOffset tile3 45, atOffset tile3 50, atOffset tile3 55, atOffset tile4 0, atOffset tile4 5, atOffset tile4 10, atOffset tile4 15, atOffset tile4 20, atOffset tile4 25, atOffset tile4 30, atOffset tile4 35, atOffset tile4 40, atOffset tile4 45, atOffset tile4 50, atOffset tile4 55, atOffset tile5 0, atOffset tile5 5, atOffset tile5 10, atOffset tile5 15], by decide +kernel, push entry0 (push entry5 (push entry10 (push entry15 (push entry20 (push entry25 (push entry30 (push entry35 (push entry40 (push entry45 (push entry50 (push entry55 (push entry64 (push entry69 (push entry74 (push entry79 (push entry84 (push entry89 (push entry94 (push entry99 (push entry104 (push entry109 (push entry114 (push entry119 (push entry128 (push entry133 (push entry138 (push entry143 (push entry148 (push entry153 (push entry158 (push entry163 (push entry168 (push entry173 (push entry178 (push entry183 (push entry192 (push entry197 (push entry202 (push entry207 (push entry212 (push entry217 (push entry222 (push entry227 (push entry232 (push entry237 (push entry242 (push entry247 (push entry256 (push entry261 (push entry266 (push entry271 (push entry276 (push entry281 (push entry286 (push entry291 (push entry296 (push entry301 (push entry306 (push entry311 (push entry320 (push entry325 (push entry330 (push entry335 (Four.empty model))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩

def slots1 : List ℕ := [340, 345, 350, 355, 360, 365, 370, 375, 384, 389, 394, 399, 404, 409, 414, 419, 424, 429, 434, 439, 448, 453, 458, 463, 468, 473, 478, 483, 488, 493, 498, 503, 512, 517, 522, 527, 532, 537, 542, 547, 552, 557, 562, 567, 576, 581, 586, 591, 596, 601, 606, 611, 616, 621, 626, 631, 640, 645, 650, 655, 660, 665, 670, 675]
noncomputable def bank1 : Four.Batch model :=
  ⟨[atOffset tile5 20, atOffset tile5 25, atOffset tile5 30, atOffset tile5 35, atOffset tile5 40, atOffset tile5 45, atOffset tile5 50, atOffset tile5 55, atOffset tile6 0, atOffset tile6 5, atOffset tile6 10, atOffset tile6 15, atOffset tile6 20, atOffset tile6 25, atOffset tile6 30, atOffset tile6 35, atOffset tile6 40, atOffset tile6 45, atOffset tile6 50, atOffset tile6 55, atOffset tile7 0, atOffset tile7 5, atOffset tile7 10, atOffset tile7 15, atOffset tile7 20, atOffset tile7 25, atOffset tile7 30, atOffset tile7 35, atOffset tile7 40, atOffset tile7 45, atOffset tile7 50, atOffset tile7 55, atOffset tile8 0, atOffset tile8 5, atOffset tile8 10, atOffset tile8 15, atOffset tile8 20, atOffset tile8 25, atOffset tile8 30, atOffset tile8 35, atOffset tile8 40, atOffset tile8 45, atOffset tile8 50, atOffset tile8 55, atOffset tile9 0, atOffset tile9 5, atOffset tile9 10, atOffset tile9 15, atOffset tile9 20, atOffset tile9 25, atOffset tile9 30, atOffset tile9 35, atOffset tile9 40, atOffset tile9 45, atOffset tile9 50, atOffset tile9 55, atOffset tile10 0, atOffset tile10 5, atOffset tile10 10, atOffset tile10 15, atOffset tile10 20, atOffset tile10 25, atOffset tile10 30, atOffset tile10 35], by decide +kernel, push entry340 (push entry345 (push entry350 (push entry355 (push entry360 (push entry365 (push entry370 (push entry375 (push entry384 (push entry389 (push entry394 (push entry399 (push entry404 (push entry409 (push entry414 (push entry419 (push entry424 (push entry429 (push entry434 (push entry439 (push entry448 (push entry453 (push entry458 (push entry463 (push entry468 (push entry473 (push entry478 (push entry483 (push entry488 (push entry493 (push entry498 (push entry503 (push entry512 (push entry517 (push entry522 (push entry527 (push entry532 (push entry537 (push entry542 (push entry547 (push entry552 (push entry557 (push entry562 (push entry567 (push entry576 (push entry581 (push entry586 (push entry591 (push entry596 (push entry601 (push entry606 (push entry611 (push entry616 (push entry621 (push entry626 (push entry631 (push entry640 (push entry645 (push entry650 (push entry655 (push entry660 (push entry665 (push entry670 (push entry675 (Four.empty model))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩

def slots2 : List ℕ := [680, 685, 690, 695, 704, 709, 714, 719, 724, 729, 734, 739, 744, 749, 754, 759, 768, 773, 778, 783, 788, 793, 798, 803, 808, 813, 818, 823, 832, 837, 842, 847, 852, 857, 862, 867, 872, 877, 882, 887, 896, 901, 906, 911, 916, 921, 926, 931, 936, 941, 946, 951, 960, 965, 970, 975, 980, 985, 990, 995, 1000, 1005, 1010, 1015]
noncomputable def bank2 : Four.Batch model :=
  ⟨[atOffset tile10 40, atOffset tile10 45, atOffset tile10 50, atOffset tile10 55, atOffset tile11 0, atOffset tile11 5, atOffset tile11 10, atOffset tile11 15, atOffset tile11 20, atOffset tile11 25, atOffset tile11 30, atOffset tile11 35, atOffset tile11 40, atOffset tile11 45, atOffset tile11 50, atOffset tile11 55, atOffset tile12 0, atOffset tile12 5, atOffset tile12 10, atOffset tile12 15, atOffset tile12 20, atOffset tile12 25, atOffset tile12 30, atOffset tile12 35, atOffset tile12 40, atOffset tile12 45, atOffset tile12 50, atOffset tile12 55, atOffset tile13 0, atOffset tile13 5, atOffset tile13 10, atOffset tile13 15, atOffset tile13 20, atOffset tile13 25, atOffset tile13 30, atOffset tile13 35, atOffset tile13 40, atOffset tile13 45, atOffset tile13 50, atOffset tile13 55, atOffset tile14 0, atOffset tile14 5, atOffset tile14 10, atOffset tile14 15, atOffset tile14 20, atOffset tile14 25, atOffset tile14 30, atOffset tile14 35, atOffset tile14 40, atOffset tile14 45, atOffset tile14 50, atOffset tile14 55, atOffset tile15 0, atOffset tile15 5, atOffset tile15 10, atOffset tile15 15, atOffset tile15 20, atOffset tile15 25, atOffset tile15 30, atOffset tile15 35, atOffset tile15 40, atOffset tile15 45, atOffset tile15 50, atOffset tile15 55], by decide +kernel, push entry680 (push entry685 (push entry690 (push entry695 (push entry704 (push entry709 (push entry714 (push entry719 (push entry724 (push entry729 (push entry734 (push entry739 (push entry744 (push entry749 (push entry754 (push entry759 (push entry768 (push entry773 (push entry778 (push entry783 (push entry788 (push entry793 (push entry798 (push entry803 (push entry808 (push entry813 (push entry818 (push entry823 (push entry832 (push entry837 (push entry842 (push entry847 (push entry852 (push entry857 (push entry862 (push entry867 (push entry872 (push entry877 (push entry882 (push entry887 (push entry896 (push entry901 (push entry906 (push entry911 (push entry916 (push entry921 (push entry926 (push entry931 (push entry936 (push entry941 (push entry946 (push entry951 (push entry960 (push entry965 (push entry970 (push entry975 (push entry980 (push entry985 (push entry990 (push entry995 (push entry1000 (push entry1005 (push entry1010 (push entry1015 (Four.empty model))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
#print axioms entry1015
end MultiplicationBudget.BReflection.TransferWide.System019.Enlarged.Dictionary
