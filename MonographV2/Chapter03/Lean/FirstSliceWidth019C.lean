module
public import FirstSliceWidth019B
meta import FirstSliceWidth019B
meta import FirstSliceCaps019
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.Enlarged.Dictionary
open MultiplicationBudget.BReflection.TransferWide.Packet
open MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
set_option maxHeartbeats 0
set_option maxRecDepth 180000

noncomputable def tile4132 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([4532, 3921, 3953, 4107, 3155, 1575, 1596, 3200, 3156, 4595, 826, 824] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry264448 : Good model (atOffset tile4132 0) :=
  adopt _ _ q4023 (by decide +kernel)
theorem entry264453 : Good model (atOffset tile4132 5) :=
  adopt _ _ q3585 (by decide +kernel)
theorem entry264458 : Good model (atOffset tile4132 10) :=
  adopt _ _ q3609 (by decide +kernel)
theorem entry264463 : Good model (atOffset tile4132 15) :=
  adopt _ _ q3737 (by decide +kernel)
theorem entry264468 : Good model (atOffset tile4132 20) :=
  adopt _ _ q2850 (by decide +kernel)
theorem entry264473 : Good model (atOffset tile4132 25) :=
  adopt _ _ q1382 (by decide +kernel)
theorem entry264478 : Good model (atOffset tile4132 30) :=
  adopt _ _ q1402 (by decide +kernel)
theorem entry264483 : Good model (atOffset tile4132 35) :=
  adopt _ _ q2895 (by decide +kernel)
theorem entry264488 : Good model (atOffset tile4132 40) :=
  adopt _ _ q2851 (by decide +kernel)
theorem entry264493 : Good model (atOffset tile4132 45) :=
  adopt _ _ q4070 (by decide +kernel)
theorem entry264498 : Good model (atOffset tile4132 50) :=
  adopt _ _ p110 (by decide +kernel)
theorem entry264503 : Good model (atOffset tile4132 55) :=
  adopt _ _ q714 (by decide +kernel)

noncomputable def tile4133 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([811, 786, 780, 772, 763, 744, 668, 968, 638, 625, 961, 2348] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry264512 : Good model (atOffset tile4133 0) :=
  adopt _ _ q701 (by decide +kernel)
theorem entry264517 : Good model (atOffset tile4133 5) :=
  adopt _ _ q676 (by decide +kernel)
theorem entry264522 : Good model (atOffset tile4133 10) :=
  adopt _ _ q670 (by decide +kernel)
theorem entry264527 : Good model (atOffset tile4133 15) :=
  adopt _ _ q662 (by decide +kernel)
theorem entry264532 : Good model (atOffset tile4133 20) :=
  adopt _ _ q653 (by decide +kernel)
theorem entry264537 : Good model (atOffset tile4133 25) :=
  adopt _ _ q634 (by decide +kernel)
theorem entry264542 : Good model (atOffset tile4133 30) :=
  adopt _ _ q569 (by decide +kernel)
theorem entry264547 : Good model (atOffset tile4133 35) :=
  adopt _ _ q845 (by decide +kernel)
theorem entry264552 : Good model (atOffset tile4133 40) :=
  adopt _ _ q539 (by decide +kernel)
theorem entry264557 : Good model (atOffset tile4133 45) :=
  adopt _ _ q526 (by decide +kernel)
theorem entry264562 : Good model (atOffset tile4133 50) :=
  adopt _ _ q839 (by decide +kernel)
theorem entry264567 : Good model (atOffset tile4133 55) :=
  adopt _ _ q2063 (by decide +kernel)

noncomputable def tile4134 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([2207, 2164, 1549, 563, 558, 1085, 525, 522, 515, 1066, 3767, 2094] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry264576 : Good model (atOffset tile4134 0) :=
  adopt _ _ p251 (by decide +kernel)
theorem entry264581 : Good model (atOffset tile4134 5) :=
  adopt _ _ q1929 (by decide +kernel)
theorem entry264586 : Good model (atOffset tile4134 10) :=
  adopt _ _ p191 (by decide +kernel)
theorem entry264591 : Good model (atOffset tile4134 15) :=
  adopt _ _ q478 (by decide +kernel)
theorem entry264596 : Good model (atOffset tile4134 20) :=
  adopt _ _ q473 (by decide +kernel)
theorem entry264601 : Good model (atOffset tile4134 25) :=
  adopt _ _ p130 (by decide +kernel)
theorem entry264606 : Good model (atOffset tile4134 30) :=
  adopt _ _ q440 (by decide +kernel)
theorem entry264611 : Good model (atOffset tile4134 35) :=
  adopt _ _ q437 (by decide +kernel)
theorem entry264616 : Good model (atOffset tile4134 40) :=
  adopt _ _ q430 (by decide +kernel)
theorem entry264621 : Good model (atOffset tile4134 45) :=
  adopt _ _ q940 (by decide +kernel)
theorem entry264626 : Good model (atOffset tile4134 50) :=
  adopt _ _ p314 (by decide +kernel)
theorem entry264631 : Good model (atOffset tile4134 55) :=
  adopt _ _ p218 (by decide +kernel)

noncomputable def tile4135 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([1822, 1818, 1399, 1354, 1274, 1222, 737, 403, 402, 434, 482, 838] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry264640 : Good model (atOffset tile4135 0) :=
  adopt _ _ q1614 (by decide +kernel)
theorem entry264645 : Good model (atOffset tile4135 5) :=
  adopt _ _ q1610 (by decide +kernel)
theorem entry264650 : Good model (atOffset tile4135 10) :=
  adopt _ _ p174 (by decide +kernel)
theorem entry264655 : Good model (atOffset tile4135 15) :=
  adopt _ _ q1194 (by decide +kernel)
theorem entry264660 : Good model (atOffset tile4135 20) :=
  adopt _ _ q1123 (by decide +kernel)
theorem entry264665 : Good model (atOffset tile4135 25) :=
  adopt _ _ p143 (by decide +kernel)
theorem entry264670 : Good model (atOffset tile4135 30) :=
  adopt _ _ p108 (by decide +kernel)
theorem entry264675 : Good model (atOffset tile4135 35) :=
  adopt _ _ q331 (by decide +kernel)
theorem entry264680 : Good model (atOffset tile4135 40) :=
  adopt _ _ q330 (by decide +kernel)
theorem entry264685 : Good model (atOffset tile4135 45) :=
  adopt _ _ q359 (by decide +kernel)
theorem entry264690 : Good model (atOffset tile4135 50) :=
  adopt _ _ q398 (by decide +kernel)
theorem entry264695 : Good model (atOffset tile4135 55) :=
  adopt _ _ q725 (by decide +kernel)

noncomputable def tile4136 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([3681, 3645, 3633, 3628, 3619, 3606, 3718, 3572, 3557, 3551, 3532, 3511] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry264704 : Good model (atOffset tile4136 0) :=
  adopt _ _ q3376 (by decide +kernel)
theorem entry264709 : Good model (atOffset tile4136 5) :=
  adopt _ _ q3340 (by decide +kernel)
theorem entry264714 : Good model (atOffset tile4136 10) :=
  adopt _ _ q3328 (by decide +kernel)
theorem entry264719 : Good model (atOffset tile4136 15) :=
  adopt _ _ q3323 (by decide +kernel)
theorem entry264724 : Good model (atOffset tile4136 20) :=
  adopt _ _ q3314 (by decide +kernel)
theorem entry264729 : Good model (atOffset tile4136 25) :=
  adopt _ _ q3301 (by decide +kernel)
theorem entry264734 : Good model (atOffset tile4136 30) :=
  adopt _ _ q3412 (by decide +kernel)
theorem entry264739 : Good model (atOffset tile4136 35) :=
  adopt _ _ q3267 (by decide +kernel)
theorem entry264744 : Good model (atOffset tile4136 40) :=
  adopt _ _ q3252 (by decide +kernel)
theorem entry264749 : Good model (atOffset tile4136 45) :=
  adopt _ _ q3246 (by decide +kernel)
theorem entry264754 : Good model (atOffset tile4136 50) :=
  adopt _ _ q3227 (by decide +kernel)
theorem entry264759 : Good model (atOffset tile4136 55) :=
  adopt _ _ q3206 (by decide +kernel)

noncomputable def tile4137 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([3500, 3482, 3464, 3450, 3426, 3417, 3415, 3405, 3385, 3371, 3363, 3360] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry264768 : Good model (atOffset tile4137 0) :=
  adopt _ _ q3195 (by decide +kernel)
theorem entry264773 : Good model (atOffset tile4137 5) :=
  adopt _ _ q3177 (by decide +kernel)
theorem entry264778 : Good model (atOffset tile4137 10) :=
  adopt _ _ q3159 (by decide +kernel)
theorem entry264783 : Good model (atOffset tile4137 15) :=
  adopt _ _ q3145 (by decide +kernel)
theorem entry264788 : Good model (atOffset tile4137 20) :=
  adopt _ _ q3121 (by decide +kernel)
theorem entry264793 : Good model (atOffset tile4137 25) :=
  adopt _ _ q3112 (by decide +kernel)
theorem entry264798 : Good model (atOffset tile4137 30) :=
  adopt _ _ q3110 (by decide +kernel)
theorem entry264803 : Good model (atOffset tile4137 35) :=
  adopt _ _ q3100 (by decide +kernel)
theorem entry264808 : Good model (atOffset tile4137 40) :=
  adopt _ _ q3080 (by decide +kernel)
theorem entry264813 : Good model (atOffset tile4137 45) :=
  adopt _ _ q3066 (by decide +kernel)
theorem entry264818 : Good model (atOffset tile4137 50) :=
  adopt _ _ q3058 (by decide +kernel)
theorem entry264823 : Good model (atOffset tile4137 55) :=
  adopt _ _ q3055 (by decide +kernel)

noncomputable def tile4138 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([3354, 3353, 3339, 3330, 3315, 3312, 3282, 3256, 3251, 3232, 3178, 3175] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry264832 : Good model (atOffset tile4138 0) :=
  adopt _ _ q3049 (by decide +kernel)
theorem entry264837 : Good model (atOffset tile4138 5) :=
  adopt _ _ q3048 (by decide +kernel)
theorem entry264842 : Good model (atOffset tile4138 10) :=
  adopt _ _ q3034 (by decide +kernel)
theorem entry264847 : Good model (atOffset tile4138 15) :=
  adopt _ _ q3025 (by decide +kernel)
theorem entry264852 : Good model (atOffset tile4138 20) :=
  adopt _ _ q3010 (by decide +kernel)
theorem entry264857 : Good model (atOffset tile4138 25) :=
  adopt _ _ q3007 (by decide +kernel)
theorem entry264862 : Good model (atOffset tile4138 30) :=
  adopt _ _ q2977 (by decide +kernel)
theorem entry264867 : Good model (atOffset tile4138 35) :=
  adopt _ _ q2951 (by decide +kernel)
theorem entry264872 : Good model (atOffset tile4138 40) :=
  adopt _ _ q2946 (by decide +kernel)
theorem entry264877 : Good model (atOffset tile4138 45) :=
  adopt _ _ q2927 (by decide +kernel)
theorem entry264882 : Good model (atOffset tile4138 50) :=
  adopt _ _ q2873 (by decide +kernel)
theorem entry264887 : Good model (atOffset tile4138 55) :=
  adopt _ _ q2870 (by decide +kernel)

noncomputable def tile4139 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([938, 909, 879, 870, 4680, 4622, 852, 4546, 3119, 1001, 1534, 3088] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry264896 : Good model (atOffset tile4139 0) :=
  adopt _ _ q818 (by decide +kernel)
theorem entry264901 : Good model (atOffset tile4139 5) :=
  adopt _ _ q789 (by decide +kernel)
theorem entry264906 : Good model (atOffset tile4139 10) :=
  adopt _ _ q759 (by decide +kernel)
theorem entry264911 : Good model (atOffset tile4139 15) :=
  adopt _ _ q750 (by decide +kernel)
theorem entry264916 : Good model (atOffset tile4139 20) :=
  adopt _ _ q4133 (by decide +kernel)
theorem entry264921 : Good model (atOffset tile4139 25) :=
  adopt _ _ q4096 (by decide +kernel)
theorem entry264926 : Good model (atOffset tile4139 30) :=
  adopt _ _ q733 (by decide +kernel)
theorem entry264931 : Good model (atOffset tile4139 35) :=
  adopt _ _ q4033 (by decide +kernel)
theorem entry264936 : Good model (atOffset tile4139 40) :=
  adopt _ _ q2814 (by decide +kernel)
theorem entry264941 : Good model (atOffset tile4139 45) :=
  adopt _ _ q875 (by decide +kernel)
theorem entry264946 : Good model (atOffset tile4139 50) :=
  adopt _ _ q1345 (by decide +kernel)
theorem entry264951 : Good model (atOffset tile4139 55) :=
  adopt _ _ q2783 (by decide +kernel)

noncomputable def tile4140 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([4376, 3055, 3026, 1181, 1178, 1172, 1145, 1137, 2979, 1120, 2973, 2952] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry264960 : Good model (atOffset tile4140 0) :=
  adopt _ _ q3921 (by decide +kernel)
theorem entry264965 : Good model (atOffset tile4140 5) :=
  adopt _ _ q2750 (by decide +kernel)
theorem entry264970 : Good model (atOffset tile4140 10) :=
  adopt _ _ q2721 (by decide +kernel)
theorem entry264975 : Good model (atOffset tile4140 15) :=
  adopt _ _ q1046 (by decide +kernel)
theorem entry264980 : Good model (atOffset tile4140 20) :=
  adopt _ _ q1043 (by decide +kernel)
theorem entry264985 : Good model (atOffset tile4140 25) :=
  adopt _ _ q1037 (by decide +kernel)
theorem entry264990 : Good model (atOffset tile4140 30) :=
  adopt _ _ q1010 (by decide +kernel)
theorem entry264995 : Good model (atOffset tile4140 35) :=
  adopt _ _ q1002 (by decide +kernel)
theorem entry265000 : Good model (atOffset tile4140 40) :=
  adopt _ _ q2674 (by decide +kernel)
theorem entry265005 : Good model (atOffset tile4140 45) :=
  adopt _ _ q985 (by decide +kernel)
theorem entry265010 : Good model (atOffset tile4140 50) :=
  adopt _ _ q2668 (by decide +kernel)
theorem entry265015 : Good model (atOffset tile4140 55) :=
  adopt _ _ q2647 (by decide +kernel)

noncomputable def tile4141 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([1220, 1317, 1316, 1315, 1304, 1779, 1777, 2884, 1362, 1374, 1396, 1420] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry265024 : Good model (atOffset tile4141 0) :=
  adopt _ _ q1077 (by decide +kernel)
theorem entry265029 : Good model (atOffset tile4141 5) :=
  adopt _ _ q1165 (by decide +kernel)
theorem entry265034 : Good model (atOffset tile4141 10) :=
  adopt _ _ q1164 (by decide +kernel)
theorem entry265039 : Good model (atOffset tile4141 15) :=
  adopt _ _ q1163 (by decide +kernel)
theorem entry265044 : Good model (atOffset tile4141 20) :=
  adopt _ _ q1152 (by decide +kernel)
theorem entry265049 : Good model (atOffset tile4141 25) :=
  adopt _ _ q1575 (by decide +kernel)
theorem entry265054 : Good model (atOffset tile4141 30) :=
  adopt _ _ q1573 (by decide +kernel)
theorem entry265059 : Good model (atOffset tile4141 35) :=
  adopt _ _ q2579 (by decide +kernel)
theorem entry265064 : Good model (atOffset tile4141 40) :=
  adopt _ _ q1201 (by decide +kernel)
theorem entry265069 : Good model (atOffset tile4141 45) :=
  adopt _ _ q1208 (by decide +kernel)
theorem entry265074 : Good model (atOffset tile4141 50) :=
  adopt _ _ q1223 (by decide +kernel)
theorem entry265079 : Good model (atOffset tile4141 55) :=
  adopt _ _ q1238 (by decide +kernel)

noncomputable def tile4142 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([1429, 1898, 1880, 1867, 1854, 1848, 1844, 4418, 4267, 4263, 4251, 4071] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry265088 : Good model (atOffset tile4142 0) :=
  adopt _ _ q1244 (by decide +kernel)
theorem entry265093 : Good model (atOffset tile4142 5) :=
  adopt _ _ q1685 (by decide +kernel)
theorem entry265098 : Good model (atOffset tile4142 10) :=
  adopt _ _ q1667 (by decide +kernel)
theorem entry265103 : Good model (atOffset tile4142 15) :=
  adopt _ _ q1654 (by decide +kernel)
theorem entry265108 : Good model (atOffset tile4142 20) :=
  adopt _ _ q1641 (by decide +kernel)
theorem entry265113 : Good model (atOffset tile4142 25) :=
  adopt _ _ q1635 (by decide +kernel)
theorem entry265118 : Good model (atOffset tile4142 30) :=
  adopt _ _ q1631 (by decide +kernel)
theorem entry265123 : Good model (atOffset tile4142 35) :=
  adopt _ _ q3959 (by decide +kernel)
theorem entry265128 : Good model (atOffset tile4142 40) :=
  adopt _ _ p411 (by decide +kernel)
theorem entry265133 : Good model (atOffset tile4142 45) :=
  adopt _ _ q3852 (by decide +kernel)
theorem entry265138 : Good model (atOffset tile4142 50) :=
  adopt _ _ q3843 (by decide +kernel)
theorem entry265143 : Good model (atOffset tile4142 55) :=
  adopt _ _ q3706 (by decide +kernel)

noncomputable def tile4143 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([1512, 4002, 1702, 1698, 1473, 1452, 2390, 2310, 2211, 1558, 2745, 1536] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry265152 : Good model (atOffset tile4143 0) :=
  adopt _ _ q1323 (by decide +kernel)
theorem entry265157 : Good model (atOffset tile4143 5) :=
  adopt _ _ q3647 (by decide +kernel)
theorem entry265162 : Good model (atOffset tile4143 10) :=
  adopt _ _ q1500 (by decide +kernel)
theorem entry265167 : Good model (atOffset tile4143 15) :=
  adopt _ _ q1496 (by decide +kernel)
theorem entry265172 : Good model (atOffset tile4143 20) :=
  adopt _ _ q1284 (by decide +kernel)
theorem entry265177 : Good model (atOffset tile4143 25) :=
  adopt _ _ q1263 (by decide +kernel)
theorem entry265182 : Good model (atOffset tile4143 30) :=
  adopt _ _ q2102 (by decide +kernel)
theorem entry265187 : Good model (atOffset tile4143 35) :=
  adopt _ _ q2026 (by decide +kernel)
theorem entry265192 : Good model (atOffset tile4143 40) :=
  adopt _ _ q1958 (by decide +kernel)
theorem entry265197 : Good model (atOffset tile4143 45) :=
  adopt _ _ q1365 (by decide +kernel)
theorem entry265202 : Good model (atOffset tile4143 50) :=
  adopt _ _ p299 (by decide +kernel)
theorem entry265207 : Good model (atOffset tile4143 55) :=
  adopt _ _ q1346 (by decide +kernel)

noncomputable def tile4144 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([1552, 1644, 2715, 1984, 1959, 1952, 1803, 1941, 3865, 2680, 2670, 2397] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry265216 : Good model (atOffset tile4144 0) :=
  adopt _ _ q1360 (by decide +kernel)
theorem entry265221 : Good model (atOffset tile4144 5) :=
  adopt _ _ q1442 (by decide +kernel)
theorem entry265226 : Good model (atOffset tile4144 10) :=
  adopt _ _ q2417 (by decide +kernel)
theorem entry265231 : Good model (atOffset tile4144 15) :=
  adopt _ _ q1770 (by decide +kernel)
theorem entry265236 : Good model (atOffset tile4144 20) :=
  adopt _ _ q1745 (by decide +kernel)
theorem entry265241 : Good model (atOffset tile4144 25) :=
  adopt _ _ q1738 (by decide +kernel)
theorem entry265246 : Good model (atOffset tile4144 30) :=
  adopt _ _ q1598 (by decide +kernel)
theorem entry265251 : Good model (atOffset tile4144 35) :=
  adopt _ _ q1727 (by decide +kernel)
theorem entry265256 : Good model (atOffset tile4144 40) :=
  adopt _ _ q3541 (by decide +kernel)
theorem entry265261 : Good model (atOffset tile4144 45) :=
  adopt _ _ q2382 (by decide +kernel)
theorem entry265266 : Good model (atOffset tile4144 50) :=
  adopt _ _ q2372 (by decide +kernel)
theorem entry265271 : Good model (atOffset tile4144 55) :=
  adopt _ _ q2108 (by decide +kernel)

noncomputable def tile4145 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([2634, 2618, 2613, 2607, 2573, 2571, 2837, 2824, 2801, 2474, 2465, 4454] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry265280 : Good model (atOffset tile4145 0) :=
  adopt _ _ q2336 (by decide +kernel)
theorem entry265285 : Good model (atOffset tile4145 5) :=
  adopt _ _ q2320 (by decide +kernel)
theorem entry265290 : Good model (atOffset tile4145 10) :=
  adopt _ _ q2315 (by decide +kernel)
theorem entry265295 : Good model (atOffset tile4145 15) :=
  adopt _ _ q2309 (by decide +kernel)
theorem entry265300 : Good model (atOffset tile4145 20) :=
  adopt _ _ q2275 (by decide +kernel)
theorem entry265305 : Good model (atOffset tile4145 25) :=
  adopt _ _ q2273 (by decide +kernel)
theorem entry265310 : Good model (atOffset tile4145 30) :=
  adopt _ _ q2533 (by decide +kernel)
theorem entry265315 : Good model (atOffset tile4145 35) :=
  adopt _ _ q2520 (by decide +kernel)
theorem entry265320 : Good model (atOffset tile4145 40) :=
  adopt _ _ q2497 (by decide +kernel)
theorem entry265325 : Good model (atOffset tile4145 45) :=
  adopt _ _ q2182 (by decide +kernel)
theorem entry265330 : Good model (atOffset tile4145 50) :=
  adopt _ _ q2173 (by decide +kernel)
theorem entry265335 : Good model (atOffset tile4145 55) :=
  adopt _ _ q3977 (by decide +kernel)

noncomputable def tile4146 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([2428, 2425, 2411, 2546, 3762, 3838, 3815, 3810, 3809, 3796, 3847, 4029] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry265344 : Good model (atOffset tile4146 0) :=
  adopt _ _ q2136 (by decide +kernel)
theorem entry265349 : Good model (atOffset tile4146 5) :=
  adopt _ _ q2133 (by decide +kernel)
theorem entry265354 : Good model (atOffset tile4146 10) :=
  adopt _ _ q2119 (by decide +kernel)
theorem entry265359 : Good model (atOffset tile4146 15) :=
  adopt _ _ q2249 (by decide +kernel)
theorem entry265364 : Good model (atOffset tile4146 20) :=
  adopt _ _ q3449 (by decide +kernel)
theorem entry265369 : Good model (atOffset tile4146 25) :=
  adopt _ _ q3520 (by decide +kernel)
theorem entry265374 : Good model (atOffset tile4146 30) :=
  adopt _ _ q3498 (by decide +kernel)
theorem entry265379 : Good model (atOffset tile4146 35) :=
  adopt _ _ q3493 (by decide +kernel)
theorem entry265384 : Good model (atOffset tile4146 40) :=
  adopt _ _ q3492 (by decide +kernel)
theorem entry265389 : Good model (atOffset tile4146 45) :=
  adopt _ _ q3479 (by decide +kernel)
theorem entry265394 : Good model (atOffset tile4146 50) :=
  adopt _ _ q3526 (by decide +kernel)
theorem entry265399 : Good model (atOffset tile4146 55) :=
  adopt _ _ q3669 (by decide +kernel)

noncomputable def tile4147 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([4357, 427, 4358, 3246, 837, 766, 757, 749, 4080, 2369, 661, 653] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry265408 : Good model (atOffset tile4147 0) :=
  adopt _ _ q3903 (by decide +kernel)
theorem entry265413 : Good model (atOffset tile4147 5) :=
  adopt _ _ q353 (by decide +kernel)
theorem entry265418 : Good model (atOffset tile4147 10) :=
  adopt _ _ q3904 (by decide +kernel)
theorem entry265423 : Good model (atOffset tile4147 15) :=
  adopt _ _ q2941 (by decide +kernel)
theorem entry265428 : Good model (atOffset tile4147 20) :=
  adopt _ _ p112 (by decide +kernel)
theorem entry265433 : Good model (atOffset tile4147 25) :=
  adopt _ _ q656 (by decide +kernel)
theorem entry265438 : Good model (atOffset tile4147 30) :=
  adopt _ _ q647 (by decide +kernel)
theorem entry265443 : Good model (atOffset tile4147 35) :=
  adopt _ _ q639 (by decide +kernel)
theorem entry265448 : Good model (atOffset tile4147 40) :=
  adopt _ _ q3715 (by decide +kernel)
theorem entry265453 : Good model (atOffset tile4147 45) :=
  adopt _ _ q2083 (by decide +kernel)
theorem entry265458 : Good model (atOffset tile4147 50) :=
  adopt _ _ q562 (by decide +kernel)
theorem entry265463 : Good model (atOffset tile4147 55) :=
  adopt _ _ q554 (by decide +kernel)

noncomputable def tile4148 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([647, 4560, 4030, 2262, 2189, 2132, 1546, 548, 1084, 530, 1067, 507] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry265472 : Good model (atOffset tile4148 0) :=
  adopt _ _ q548 (by decide +kernel)
theorem entry265477 : Good model (atOffset tile4148 5) :=
  adopt _ _ p518 (by decide +kernel)
theorem entry265482 : Good model (atOffset tile4148 10) :=
  adopt _ _ p360 (by decide +kernel)
theorem entry265487 : Good model (atOffset tile4148 15) :=
  adopt _ _ p274 (by decide +kernel)
theorem entry265492 : Good model (atOffset tile4148 20) :=
  adopt _ _ p243 (by decide +kernel)
theorem entry265497 : Good model (atOffset tile4148 25) :=
  adopt _ _ p225 (by decide +kernel)
theorem entry265502 : Good model (atOffset tile4148 30) :=
  adopt _ _ p190 (by decide +kernel)
theorem entry265507 : Good model (atOffset tile4148 35) :=
  adopt _ _ q463 (by decide +kernel)
theorem entry265512 : Good model (atOffset tile4148 40) :=
  adopt _ _ q954 (by decide +kernel)
theorem entry265517 : Good model (atOffset tile4148 45) :=
  adopt _ _ q445 (by decide +kernel)
theorem entry265522 : Good model (atOffset tile4148 50) :=
  adopt _ _ q941 (by decide +kernel)
theorem entry265527 : Good model (atOffset tile4148 55) :=
  adopt _ _ q422 (by decide +kernel)

noncomputable def tile4149 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([1412, 1430, 1383, 1357] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry265536 : Good model (atOffset tile4149 0) :=
  adopt _ _ p179 (by decide +kernel)
theorem entry265541 : Good model (atOffset tile4149 5) :=
  adopt _ _ p185 (by decide +kernel)
theorem entry265546 : Good model (atOffset tile4149 10) :=
  adopt _ _ p169 (by decide +kernel)
theorem entry265551 : Good model (atOffset tile4149 15) :=
  adopt _ _ q1197 (by decide +kernel)
#print axioms entry265551
end MultiplicationBudget.BReflection.TransferWide.System019.Enlarged.Dictionary
