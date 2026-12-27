module
public import FirstSliceCacheJoin019
meta import FirstSliceCacheJoin019
meta import FirstSliceCaps019
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.Enlarged.Dictionary
open MultiplicationBudget.BReflection.TransferWide.Packet
open MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
set_option maxHeartbeats 0
set_option maxRecDepth 180000

noncomputable def tile4096 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([1312, 1303, 1770, 1763, 2881, 2053, 1861, 2070, 4246, 1545, 1447, 2277] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry262144 : Good model (atOffset tile4096 0) :=
  adopt _ _ q1160 (by decide +kernel)
theorem entry262149 : Good model (atOffset tile4096 5) :=
  adopt _ _ q1151 (by decide +kernel)
theorem entry262154 : Good model (atOffset tile4096 10) :=
  adopt _ _ q1566 (by decide +kernel)
theorem entry262159 : Good model (atOffset tile4096 15) :=
  adopt _ _ q1559 (by decide +kernel)
theorem entry262164 : Good model (atOffset tile4096 20) :=
  adopt _ _ q2576 (by decide +kernel)
theorem entry262169 : Good model (atOffset tile4096 25) :=
  adopt _ _ q1838 (by decide +kernel)
theorem entry262174 : Good model (atOffset tile4096 30) :=
  adopt _ _ q1648 (by decide +kernel)
theorem entry262179 : Good model (atOffset tile4096 35) :=
  adopt _ _ q1853 (by decide +kernel)
theorem entry262184 : Good model (atOffset tile4096 40) :=
  adopt _ _ q3838 (by decide +kernel)
theorem entry262189 : Good model (atOffset tile4096 45) :=
  adopt _ _ q1355 (by decide +kernel)
theorem entry262194 : Good model (atOffset tile4096 50) :=
  adopt _ _ q1258 (by decide +kernel)
theorem entry262199 : Good model (atOffset tile4096 55) :=
  adopt _ _ q1997 (by decide +kernel)

noncomputable def tile4097 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([2151, 1580, 1648, 2697, 1927, 1909, 2669, 2664, 3862, 2647, 2176, 2593] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry262208 : Good model (atOffset tile4097 0) :=
  adopt _ _ q1917 (by decide +kernel)
theorem entry262213 : Good model (atOffset tile4097 5) :=
  adopt _ _ q1387 (by decide +kernel)
theorem entry262218 : Good model (atOffset tile4097 10) :=
  adopt _ _ q1446 (by decide +kernel)
theorem entry262223 : Good model (atOffset tile4097 15) :=
  adopt _ _ q2399 (by decide +kernel)
theorem entry262228 : Good model (atOffset tile4097 20) :=
  adopt _ _ q1713 (by decide +kernel)
theorem entry262233 : Good model (atOffset tile4097 25) :=
  adopt _ _ q1695 (by decide +kernel)
theorem entry262238 : Good model (atOffset tile4097 30) :=
  adopt _ _ q2371 (by decide +kernel)
theorem entry262243 : Good model (atOffset tile4097 35) :=
  adopt _ _ q2366 (by decide +kernel)
theorem entry262248 : Good model (atOffset tile4097 40) :=
  adopt _ _ q3538 (by decide +kernel)
theorem entry262253 : Good model (atOffset tile4097 45) :=
  adopt _ _ q2349 (by decide +kernel)
theorem entry262258 : Good model (atOffset tile4097 50) :=
  adopt _ _ q1937 (by decide +kernel)
theorem entry262263 : Good model (atOffset tile4097 55) :=
  adopt _ _ q2295 (by decide +kernel)

noncomputable def tile4098 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([2563, 2834, 4516, 4742, 4720, 4036, 2419, 2549, 2561, 2763, 3765, 3942] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry262272 : Good model (atOffset tile4098 0) :=
  adopt _ _ q2265 (by decide +kernel)
theorem entry262277 : Good model (atOffset tile4098 5) :=
  adopt _ _ q2530 (by decide +kernel)
theorem entry262282 : Good model (atOffset tile4098 10) :=
  adopt _ _ q4015 (by decide +kernel)
theorem entry262287 : Good model (atOffset tile4098 15) :=
  adopt _ _ q4182 (by decide +kernel)
theorem entry262292 : Good model (atOffset tile4098 20) :=
  adopt _ _ q4169 (by decide +kernel)
theorem entry262297 : Good model (atOffset tile4098 25) :=
  adopt _ _ q3674 (by decide +kernel)
theorem entry262302 : Good model (atOffset tile4098 30) :=
  adopt _ _ q2127 (by decide +kernel)
theorem entry262307 : Good model (atOffset tile4098 35) :=
  adopt _ _ q2252 (by decide +kernel)
theorem entry262312 : Good model (atOffset tile4098 40) :=
  adopt _ _ q2263 (by decide +kernel)
theorem entry262317 : Good model (atOffset tile4098 45) :=
  adopt _ _ q2461 (by decide +kernel)
theorem entry262322 : Good model (atOffset tile4098 50) :=
  adopt _ _ q3451 (by decide +kernel)
theorem entry262327 : Good model (atOffset tile4098 55) :=
  adopt _ _ q3600 (by decide +kernel)

noncomputable def tile4099 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([3951, 3996, 4124, 698, 2355, 2382, 1243, 299, 4607, 815, 809, 762] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry262336 : Good model (atOffset tile4099 0) :=
  adopt _ _ q3607 (by decide +kernel)
theorem entry262341 : Good model (atOffset tile4099 5) :=
  adopt _ _ q3641 (by decide +kernel)
theorem entry262346 : Good model (atOffset tile4099 10) :=
  adopt _ _ q3749 (by decide +kernel)
theorem entry262351 : Good model (atOffset tile4099 15) :=
  adopt _ _ q598 (by decide +kernel)
theorem entry262356 : Good model (atOffset tile4099 20) :=
  adopt _ _ q2070 (by decide +kernel)
theorem entry262361 : Good model (atOffset tile4099 25) :=
  adopt _ _ q2095 (by decide +kernel)
theorem entry262366 : Good model (atOffset tile4099 30) :=
  adopt _ _ q1095 (by decide +kernel)
theorem entry262371 : Good model (atOffset tile4099 35) :=
  adopt _ _ p66 (by decide +kernel)
theorem entry262376 : Good model (atOffset tile4099 40) :=
  adopt _ _ q4082 (by decide +kernel)
theorem entry262381 : Good model (atOffset tile4099 45) :=
  adopt _ _ q705 (by decide +kernel)
theorem entry262386 : Good model (atOffset tile4099 50) :=
  adopt _ _ q699 (by decide +kernel)
theorem entry262391 : Good model (atOffset tile4099 55) :=
  adopt _ _ q652 (by decide +kernel)

noncomputable def tile4100 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([755, 2306, 718, 694, 682, 678, 623, 2363, 4173, 2271, 2210, 1593] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry262400 : Good model (atOffset tile4100 0) :=
  adopt _ _ q645 (by decide +kernel)
theorem entry262405 : Good model (atOffset tile4100 5) :=
  adopt _ _ q2022 (by decide +kernel)
theorem entry262410 : Good model (atOffset tile4100 10) :=
  adopt _ _ p106 (by decide +kernel)
theorem entry262415 : Good model (atOffset tile4100 15) :=
  adopt _ _ p99 (by decide +kernel)
theorem entry262420 : Good model (atOffset tile4100 20) :=
  adopt _ _ q583 (by decide +kernel)
theorem entry262425 : Good model (atOffset tile4100 25) :=
  adopt _ _ q579 (by decide +kernel)
theorem entry262430 : Good model (atOffset tile4100 30) :=
  adopt _ _ q524 (by decide +kernel)
theorem entry262435 : Good model (atOffset tile4100 35) :=
  adopt _ _ q2078 (by decide +kernel)
theorem entry262440 : Good model (atOffset tile4100 40) :=
  adopt _ _ p386 (by decide +kernel)
theorem entry262445 : Good model (atOffset tile4100 45) :=
  adopt _ _ p277 (by decide +kernel)
theorem entry262450 : Good model (atOffset tile4100 50) :=
  adopt _ _ p252 (by decide +kernel)
theorem entry262455 : Good model (atOffset tile4100 55) :=
  adopt _ _ q1399 (by decide +kernel)

noncomputable def tile4101 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([1076, 519, 2063, 1358, 1329, 396, 391, 346, 342, 486, 476, 594] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry262464 : Good model (atOffset tile4101 0) :=
  adopt _ _ q948 (by decide +kernel)
theorem entry262469 : Good model (atOffset tile4101 5) :=
  adopt _ _ q434 (by decide +kernel)
theorem entry262474 : Good model (atOffset tile4101 10) :=
  adopt _ _ p215 (by decide +kernel)
theorem entry262479 : Good model (atOffset tile4101 15) :=
  adopt _ _ q1198 (by decide +kernel)
theorem entry262484 : Good model (atOffset tile4101 20) :=
  adopt _ _ q1176 (by decide +kernel)
theorem entry262489 : Good model (atOffset tile4101 25) :=
  adopt _ _ q324 (by decide +kernel)
theorem entry262494 : Good model (atOffset tile4101 30) :=
  adopt _ _ q319 (by decide +kernel)
theorem entry262499 : Good model (atOffset tile4101 35) :=
  adopt _ _ q274 (by decide +kernel)
theorem entry262504 : Good model (atOffset tile4101 40) :=
  adopt _ _ q270 (by decide +kernel)
theorem entry262509 : Good model (atOffset tile4101 45) :=
  adopt _ _ q402 (by decide +kernel)
theorem entry262514 : Good model (atOffset tile4101 50) :=
  adopt _ _ q392 (by decide +kernel)
theorem entry262519 : Good model (atOffset tile4101 55) :=
  adopt _ _ q503 (by decide +kernel)

noncomputable def tile4102 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([3693, 3670, 3649, 3618, 3617, 3529, 3497, 3444, 3424, 3347, 3316, 3261] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry262528 : Good model (atOffset tile4102 0) :=
  adopt _ _ q3388 (by decide +kernel)
theorem entry262533 : Good model (atOffset tile4102 5) :=
  adopt _ _ q3365 (by decide +kernel)
theorem entry262538 : Good model (atOffset tile4102 10) :=
  adopt _ _ q3344 (by decide +kernel)
theorem entry262543 : Good model (atOffset tile4102 15) :=
  adopt _ _ q3313 (by decide +kernel)
theorem entry262548 : Good model (atOffset tile4102 20) :=
  adopt _ _ q3312 (by decide +kernel)
theorem entry262553 : Good model (atOffset tile4102 25) :=
  adopt _ _ q3224 (by decide +kernel)
theorem entry262558 : Good model (atOffset tile4102 30) :=
  adopt _ _ q3192 (by decide +kernel)
theorem entry262563 : Good model (atOffset tile4102 35) :=
  adopt _ _ q3139 (by decide +kernel)
theorem entry262568 : Good model (atOffset tile4102 40) :=
  adopt _ _ q3119 (by decide +kernel)
theorem entry262573 : Good model (atOffset tile4102 45) :=
  adopt _ _ q3042 (by decide +kernel)
theorem entry262578 : Good model (atOffset tile4102 50) :=
  adopt _ _ q3011 (by decide +kernel)
theorem entry262583 : Good model (atOffset tile4102 55) :=
  adopt _ _ q2956 (by decide +kernel)

noncomputable def tile4103 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([3240, 3192, 904, 900, 1012, 1071, 994, 3103, 3096, 3093, 3012, 3011] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry262592 : Good model (atOffset tile4103 0) :=
  adopt _ _ q2935 (by decide +kernel)
theorem entry262597 : Good model (atOffset tile4103 5) :=
  adopt _ _ q2887 (by decide +kernel)
theorem entry262602 : Good model (atOffset tile4103 10) :=
  adopt _ _ q784 (by decide +kernel)
theorem entry262607 : Good model (atOffset tile4103 15) :=
  adopt _ _ q780 (by decide +kernel)
theorem entry262612 : Good model (atOffset tile4103 20) :=
  adopt _ _ q886 (by decide +kernel)
theorem entry262617 : Good model (atOffset tile4103 25) :=
  adopt _ _ q944 (by decide +kernel)
theorem entry262622 : Good model (atOffset tile4103 30) :=
  adopt _ _ q868 (by decide +kernel)
theorem entry262627 : Good model (atOffset tile4103 35) :=
  adopt _ _ q2798 (by decide +kernel)
theorem entry262632 : Good model (atOffset tile4103 40) :=
  adopt _ _ q2791 (by decide +kernel)
theorem entry262637 : Good model (atOffset tile4103 45) :=
  adopt _ _ q2788 (by decide +kernel)
theorem entry262642 : Good model (atOffset tile4103 50) :=
  adopt _ _ q2707 (by decide +kernel)
theorem entry262647 : Good model (atOffset tile4103 55) :=
  adopt _ _ q2706 (by decide +kernel)

noncomputable def tile4104 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([1078, 1171, 2992, 1116, 1115, 2964, 2922, 2894, 1282, 1886, 2052, 1859] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry262656 : Good model (atOffset tile4104 0) :=
  adopt _ _ q949 (by decide +kernel)
theorem entry262661 : Good model (atOffset tile4104 5) :=
  adopt _ _ q1036 (by decide +kernel)
theorem entry262666 : Good model (atOffset tile4104 10) :=
  adopt _ _ q2687 (by decide +kernel)
theorem entry262671 : Good model (atOffset tile4104 15) :=
  adopt _ _ q981 (by decide +kernel)
theorem entry262676 : Good model (atOffset tile4104 20) :=
  adopt _ _ q980 (by decide +kernel)
theorem entry262681 : Good model (atOffset tile4104 25) :=
  adopt _ _ q2659 (by decide +kernel)
theorem entry262686 : Good model (atOffset tile4104 30) :=
  adopt _ _ q2617 (by decide +kernel)
theorem entry262691 : Good model (atOffset tile4104 35) :=
  adopt _ _ q2589 (by decide +kernel)
theorem entry262696 : Good model (atOffset tile4104 40) :=
  adopt _ _ q1130 (by decide +kernel)
theorem entry262701 : Good model (atOffset tile4104 45) :=
  adopt _ _ q1673 (by decide +kernel)
theorem entry262706 : Good model (atOffset tile4104 50) :=
  adopt _ _ q1837 (by decide +kernel)
theorem entry262711 : Good model (atOffset tile4104 55) :=
  adopt _ _ q1646 (by decide +kernel)

noncomputable def tile4105 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([4266, 4239, 1529, 1524, 1495, 1465, 1463, 1456, 1454, 2319, 2309, 4361] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry262720 : Good model (atOffset tile4105 0) :=
  adopt _ _ q3855 (by decide +kernel)
theorem entry262725 : Good model (atOffset tile4105 5) :=
  adopt _ _ q3831 (by decide +kernel)
theorem entry262730 : Good model (atOffset tile4105 10) :=
  adopt _ _ q1340 (by decide +kernel)
theorem entry262735 : Good model (atOffset tile4105 15) :=
  adopt _ _ q1335 (by decide +kernel)
theorem entry262740 : Good model (atOffset tile4105 20) :=
  adopt _ _ q1306 (by decide +kernel)
theorem entry262745 : Good model (atOffset tile4105 25) :=
  adopt _ _ q1276 (by decide +kernel)
theorem entry262750 : Good model (atOffset tile4105 30) :=
  adopt _ _ q1274 (by decide +kernel)
theorem entry262755 : Good model (atOffset tile4105 35) :=
  adopt _ _ q1267 (by decide +kernel)
theorem entry262760 : Good model (atOffset tile4105 40) :=
  adopt _ _ q1265 (by decide +kernel)
theorem entry262765 : Good model (atOffset tile4105 45) :=
  adopt _ _ q2035 (by decide +kernel)
theorem entry262770 : Good model (atOffset tile4105 50) :=
  adopt _ _ q2025 (by decide +kernel)
theorem entry262775 : Good model (atOffset tile4105 55) :=
  adopt _ _ q3906 (by decide +kernel)

noncomputable def tile4106 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([2272, 2225, 2183, 1611, 2733, 1673, 1668, 1744, 2726, 1957, 1808, 2656] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry262784 : Good model (atOffset tile4106 0) :=
  adopt _ _ q1994 (by decide +kernel)
theorem entry262789 : Good model (atOffset tile4106 5) :=
  adopt _ _ q1966 (by decide +kernel)
theorem entry262794 : Good model (atOffset tile4106 10) :=
  adopt _ _ q1941 (by decide +kernel)
theorem entry262799 : Good model (atOffset tile4106 15) :=
  adopt _ _ q1413 (by decide +kernel)
theorem entry262804 : Good model (atOffset tile4106 20) :=
  adopt _ _ q2435 (by decide +kernel)
theorem entry262809 : Good model (atOffset tile4106 25) :=
  adopt _ _ q1471 (by decide +kernel)
theorem entry262814 : Good model (atOffset tile4106 30) :=
  adopt _ _ q1466 (by decide +kernel)
theorem entry262819 : Good model (atOffset tile4106 35) :=
  adopt _ _ q1540 (by decide +kernel)
theorem entry262824 : Good model (atOffset tile4106 40) :=
  adopt _ _ q2428 (by decide +kernel)
theorem entry262829 : Good model (atOffset tile4106 45) :=
  adopt _ _ q1743 (by decide +kernel)
theorem entry262834 : Good model (atOffset tile4106 50) :=
  adopt _ _ q1602 (by decide +kernel)
theorem entry262839 : Good model (atOffset tile4106 55) :=
  adopt _ _ q2358 (by decide +kernel)

noncomputable def tile4107 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([2635, 2577, 2825, 2806, 2799, 2769, 4303, 2489, 2521, 2514, 3831, 3729] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry262848 : Good model (atOffset tile4107 0) :=
  adopt _ _ q2337 (by decide +kernel)
theorem entry262853 : Good model (atOffset tile4107 5) :=
  adopt _ _ q2279 (by decide +kernel)
theorem entry262858 : Good model (atOffset tile4107 10) :=
  adopt _ _ q2521 (by decide +kernel)
theorem entry262863 : Good model (atOffset tile4107 15) :=
  adopt _ _ q2502 (by decide +kernel)
theorem entry262868 : Good model (atOffset tile4107 20) :=
  adopt _ _ q2495 (by decide +kernel)
theorem entry262873 : Good model (atOffset tile4107 25) :=
  adopt _ _ q2467 (by decide +kernel)
theorem entry262878 : Good model (atOffset tile4107 30) :=
  adopt _ _ q3875 (by decide +kernel)
theorem entry262883 : Good model (atOffset tile4107 35) :=
  adopt _ _ q2195 (by decide +kernel)
theorem entry262888 : Good model (atOffset tile4107 40) :=
  adopt _ _ q2225 (by decide +kernel)
theorem entry262893 : Good model (atOffset tile4107 45) :=
  adopt _ _ q2218 (by decide +kernel)
theorem entry262898 : Good model (atOffset tile4107 50) :=
  adopt _ _ q3514 (by decide +kernel)
theorem entry262903 : Good model (atOffset tile4107 55) :=
  adopt _ _ q3421 (by decide +kernel)

noncomputable def tile4108 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([3990, 4044, 2380, 4609, 799, 797, 3133, 779, 654, 2399, 2356, 2347] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry262912 : Good model (atOffset tile4108 0) :=
  adopt _ _ q3636 (by decide +kernel)
theorem entry262917 : Good model (atOffset tile4108 5) :=
  adopt _ _ q3679 (by decide +kernel)
theorem entry262922 : Good model (atOffset tile4108 10) :=
  adopt _ _ q2093 (by decide +kernel)
theorem entry262927 : Good model (atOffset tile4108 15) :=
  adopt _ _ q4084 (by decide +kernel)
theorem entry262932 : Good model (atOffset tile4108 20) :=
  adopt _ _ q689 (by decide +kernel)
theorem entry262937 : Good model (atOffset tile4108 25) :=
  adopt _ _ q687 (by decide +kernel)
theorem entry262942 : Good model (atOffset tile4108 30) :=
  adopt _ _ q2828 (by decide +kernel)
theorem entry262947 : Good model (atOffset tile4108 35) :=
  adopt _ _ q669 (by decide +kernel)
theorem entry262952 : Good model (atOffset tile4108 40) :=
  adopt _ _ q555 (by decide +kernel)
theorem entry262957 : Good model (atOffset tile4108 45) :=
  adopt _ _ q2110 (by decide +kernel)
theorem entry262962 : Good model (atOffset tile4108 50) :=
  adopt _ _ q2071 (by decide +kernel)
theorem entry262967 : Good model (atOffset tile4108 55) :=
  adopt _ _ q2062 (by decide +kernel)

noncomputable def tile4109 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([4656, 2229, 610, 1096, 533, 527, 3725, 1833, 1415, 1372, 1397, 1275] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry262976 : Good model (atOffset tile4109 0) :=
  adopt _ _ p540 (by decide +kernel)
theorem entry262981 : Good model (atOffset tile4109 5) :=
  adopt _ _ p260 (by decide +kernel)
theorem entry262986 : Good model (atOffset tile4109 10) :=
  adopt _ _ p98 (by decide +kernel)
theorem entry262991 : Good model (atOffset tile4109 15) :=
  adopt _ _ p132 (by decide +kernel)
theorem entry262996 : Good model (atOffset tile4109 20) :=
  adopt _ _ q448 (by decide +kernel)
theorem entry263001 : Good model (atOffset tile4109 25) :=
  adopt _ _ q442 (by decide +kernel)
theorem entry263006 : Good model (atOffset tile4109 30) :=
  adopt _ _ p307 (by decide +kernel)
theorem entry263011 : Good model (atOffset tile4109 35) :=
  adopt _ _ q1622 (by decide +kernel)
theorem entry263016 : Good model (atOffset tile4109 40) :=
  adopt _ _ p180 (by decide +kernel)
theorem entry263021 : Good model (atOffset tile4109 45) :=
  adopt _ _ p165 (by decide +kernel)
theorem entry263026 : Good model (atOffset tile4109 50) :=
  adopt _ _ p173 (by decide +kernel)
theorem entry263031 : Good model (atOffset tile4109 55) :=
  adopt _ _ q1124 (by decide +kernel)

noncomputable def tile4110 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([1253, 1242, 730, 349, 341, 312, 593, 330, 441, 449, 446, 3675] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry263040 : Good model (atOffset tile4110 0) :=
  adopt _ _ q1105 (by decide +kernel)
theorem entry263045 : Good model (atOffset tile4110 5) :=
  adopt _ _ q1094 (by decide +kernel)
theorem entry263050 : Good model (atOffset tile4110 10) :=
  adopt _ _ q622 (by decide +kernel)
theorem entry263055 : Good model (atOffset tile4110 15) :=
  adopt _ _ q277 (by decide +kernel)
theorem entry263060 : Good model (atOffset tile4110 20) :=
  adopt _ _ q269 (by decide +kernel)
theorem entry263065 : Good model (atOffset tile4110 25) :=
  adopt _ _ q244 (by decide +kernel)
theorem entry263070 : Good model (atOffset tile4110 30) :=
  adopt _ _ p90 (by decide +kernel)
theorem entry263075 : Good model (atOffset tile4110 35) :=
  adopt _ _ q261 (by decide +kernel)
theorem entry263080 : Good model (atOffset tile4110 40) :=
  adopt _ _ q364 (by decide +kernel)
theorem entry263085 : Good model (atOffset tile4110 45) :=
  adopt _ _ q371 (by decide +kernel)
theorem entry263090 : Good model (atOffset tile4110 50) :=
  adopt _ _ q368 (by decide +kernel)
theorem entry263095 : Good model (atOffset tile4110 55) :=
  adopt _ _ q3370 (by decide +kernel)

noncomputable def tile4111 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([3646, 3596, 3581, 3546, 3523, 3509, 3493, 3419, 3400, 3380, 3344, 3332] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry263104 : Good model (atOffset tile4111 0) :=
  adopt _ _ q3341 (by decide +kernel)
theorem entry263109 : Good model (atOffset tile4111 5) :=
  adopt _ _ q3291 (by decide +kernel)
theorem entry263114 : Good model (atOffset tile4111 10) :=
  adopt _ _ q3276 (by decide +kernel)
theorem entry263119 : Good model (atOffset tile4111 15) :=
  adopt _ _ q3241 (by decide +kernel)
theorem entry263124 : Good model (atOffset tile4111 20) :=
  adopt _ _ q3218 (by decide +kernel)
theorem entry263129 : Good model (atOffset tile4111 25) :=
  adopt _ _ q3204 (by decide +kernel)
theorem entry263134 : Good model (atOffset tile4111 30) :=
  adopt _ _ q3188 (by decide +kernel)
theorem entry263139 : Good model (atOffset tile4111 35) :=
  adopt _ _ q3114 (by decide +kernel)
theorem entry263144 : Good model (atOffset tile4111 40) :=
  adopt _ _ q3095 (by decide +kernel)
theorem entry263149 : Good model (atOffset tile4111 45) :=
  adopt _ _ q3075 (by decide +kernel)
theorem entry263154 : Good model (atOffset tile4111 50) :=
  adopt _ _ q3039 (by decide +kernel)
theorem entry263159 : Good model (atOffset tile4111 55) :=
  adopt _ _ q3027 (by decide +kernel)

noncomputable def tile4112 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([3319, 3306, 3292, 3274, 3224, 3219, 950, 934, 933, 881, 4601, 4593] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry263168 : Good model (atOffset tile4112 0) :=
  adopt _ _ q3014 (by decide +kernel)
theorem entry263173 : Good model (atOffset tile4112 5) :=
  adopt _ _ q3001 (by decide +kernel)
theorem entry263178 : Good model (atOffset tile4112 10) :=
  adopt _ _ q2987 (by decide +kernel)
theorem entry263183 : Good model (atOffset tile4112 15) :=
  adopt _ _ q2969 (by decide +kernel)
theorem entry263188 : Good model (atOffset tile4112 20) :=
  adopt _ _ q2919 (by decide +kernel)
theorem entry263193 : Good model (atOffset tile4112 25) :=
  adopt _ _ q2914 (by decide +kernel)
theorem entry263198 : Good model (atOffset tile4112 30) :=
  adopt _ _ q830 (by decide +kernel)
theorem entry263203 : Good model (atOffset tile4112 35) :=
  adopt _ _ q814 (by decide +kernel)
theorem entry263208 : Good model (atOffset tile4112 40) :=
  adopt _ _ q813 (by decide +kernel)
theorem entry263213 : Good model (atOffset tile4112 45) :=
  adopt _ _ q761 (by decide +kernel)
theorem entry263218 : Good model (atOffset tile4112 50) :=
  adopt _ _ q4076 (by decide +kernel)
theorem entry263223 : Good model (atOffset tile4112 55) :=
  adopt _ _ q4068 (by decide +kernel)

noncomputable def tile4113 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([1019, 986, 3069, 3036, 3031, 3017, 1189, 1184, 1154, 2983, 1122, 4362] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry263232 : Good model (atOffset tile4113 0) :=
  adopt _ _ q893 (by decide +kernel)
theorem entry263237 : Good model (atOffset tile4113 5) :=
  adopt _ _ q860 (by decide +kernel)
theorem entry263242 : Good model (atOffset tile4113 10) :=
  adopt _ _ q2764 (by decide +kernel)
theorem entry263247 : Good model (atOffset tile4113 15) :=
  adopt _ _ q2731 (by decide +kernel)
theorem entry263252 : Good model (atOffset tile4113 20) :=
  adopt _ _ q2726 (by decide +kernel)
theorem entry263257 : Good model (atOffset tile4113 25) :=
  adopt _ _ q2712 (by decide +kernel)
theorem entry263262 : Good model (atOffset tile4113 30) :=
  adopt _ _ q1054 (by decide +kernel)
theorem entry263267 : Good model (atOffset tile4113 35) :=
  adopt _ _ q1049 (by decide +kernel)
theorem entry263272 : Good model (atOffset tile4113 40) :=
  adopt _ _ q1019 (by decide +kernel)
theorem entry263277 : Good model (atOffset tile4113 45) :=
  adopt _ _ q2678 (by decide +kernel)
theorem entry263282 : Good model (atOffset tile4113 50) :=
  adopt _ _ q987 (by decide +kernel)
theorem entry263287 : Good model (atOffset tile4113 55) :=
  adopt _ _ q3907 (by decide +kernel)
#print axioms entry263287
end MultiplicationBudget.BReflection.TransferWide.System019.Enlarged.Dictionary
