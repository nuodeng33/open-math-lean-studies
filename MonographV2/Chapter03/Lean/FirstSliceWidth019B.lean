module
public import FirstSliceWidth019A
meta import FirstSliceWidth019A
meta import FirstSliceCaps019
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.Enlarged.Dictionary
open MultiplicationBudget.BReflection.TransferWide.Packet
open MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
set_option maxHeartbeats 0
set_option maxRecDepth 180000

noncomputable def tile4114 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([4167, 4162, 1388, 1798, 2057, 2882, 1866, 2022, 4296, 4265, 4345, 4175] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry263296 : Good model (atOffset tile4114 0) :=
  adopt _ _ q3783 (by decide +kernel)
theorem entry263301 : Good model (atOffset tile4114 5) :=
  adopt _ _ q3778 (by decide +kernel)
theorem entry263306 : Good model (atOffset tile4114 10) :=
  adopt _ _ q1218 (by decide +kernel)
theorem entry263311 : Good model (atOffset tile4114 15) :=
  adopt _ _ q1594 (by decide +kernel)
theorem entry263316 : Good model (atOffset tile4114 20) :=
  adopt _ _ q1842 (by decide +kernel)
theorem entry263321 : Good model (atOffset tile4114 25) :=
  adopt _ _ q2577 (by decide +kernel)
theorem entry263326 : Good model (atOffset tile4114 30) :=
  adopt _ _ q1653 (by decide +kernel)
theorem entry263331 : Good model (atOffset tile4114 35) :=
  adopt _ _ q1807 (by decide +kernel)
theorem entry263336 : Good model (atOffset tile4114 40) :=
  adopt _ _ p424 (by decide +kernel)
theorem entry263341 : Good model (atOffset tile4114 45) :=
  adopt _ _ q3854 (by decide +kernel)
theorem entry263346 : Good model (atOffset tile4114 50) :=
  adopt _ _ p448 (by decide +kernel)
theorem entry263351 : Good model (atOffset tile4114 55) :=
  adopt _ _ p387 (by decide +kernel)

noncomputable def tile4115 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([1523, 3867, 2391, 2111, 2103, 1687, 1678, 1713, 1641, 1748, 1724, 1722] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry263360 : Good model (atOffset tile4115 0) :=
  adopt _ _ q1334 (by decide +kernel)
theorem entry263365 : Good model (atOffset tile4115 5) :=
  adopt _ _ q3543 (by decide +kernel)
theorem entry263370 : Good model (atOffset tile4115 10) :=
  adopt _ _ q2103 (by decide +kernel)
theorem entry263375 : Good model (atOffset tile4115 15) :=
  adopt _ _ q1889 (by decide +kernel)
theorem entry263380 : Good model (atOffset tile4115 20) :=
  adopt _ _ q1883 (by decide +kernel)
theorem entry263385 : Good model (atOffset tile4115 25) :=
  adopt _ _ q1485 (by decide +kernel)
theorem entry263390 : Good model (atOffset tile4115 30) :=
  adopt _ _ q1476 (by decide +kernel)
theorem entry263395 : Good model (atOffset tile4115 35) :=
  adopt _ _ q1510 (by decide +kernel)
theorem entry263400 : Good model (atOffset tile4115 40) :=
  adopt _ _ q1439 (by decide +kernel)
theorem entry263405 : Good model (atOffset tile4115 45) :=
  adopt _ _ q1544 (by decide +kernel)
theorem entry263410 : Good model (atOffset tile4115 50) :=
  adopt _ _ q1520 (by decide +kernel)
theorem entry263415 : Good model (atOffset tile4115 55) :=
  adopt _ _ q1518 (by decide +kernel)

noncomputable def tile4116 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([2723, 2721, 2002, 1996, 3882, 1967, 1954, 1923, 2684, 2663, 2007, 2620] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry263424 : Good model (atOffset tile4116 0) :=
  adopt _ _ q2425 (by decide +kernel)
theorem entry263429 : Good model (atOffset tile4116 5) :=
  adopt _ _ q2423 (by decide +kernel)
theorem entry263434 : Good model (atOffset tile4116 10) :=
  adopt _ _ q1788 (by decide +kernel)
theorem entry263439 : Good model (atOffset tile4116 15) :=
  adopt _ _ q1782 (by decide +kernel)
theorem entry263444 : Good model (atOffset tile4116 20) :=
  adopt _ _ q3557 (by decide +kernel)
theorem entry263449 : Good model (atOffset tile4116 25) :=
  adopt _ _ q1753 (by decide +kernel)
theorem entry263454 : Good model (atOffset tile4116 30) :=
  adopt _ _ q1740 (by decide +kernel)
theorem entry263459 : Good model (atOffset tile4116 35) :=
  adopt _ _ q1709 (by decide +kernel)
theorem entry263464 : Good model (atOffset tile4116 40) :=
  adopt _ _ q2386 (by decide +kernel)
theorem entry263469 : Good model (atOffset tile4116 45) :=
  adopt _ _ q2365 (by decide +kernel)
theorem entry263474 : Good model (atOffset tile4116 50) :=
  adopt _ _ q1792 (by decide +kernel)
theorem entry263479 : Good model (atOffset tile4116 55) :=
  adopt _ _ q2322 (by decide +kernel)

noncomputable def tile4117 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([2587, 2844, 3861, 2816, 2785, 2495, 2490, 2767, 3727, 3761, 3745, 3839] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry263488 : Good model (atOffset tile4117 0) :=
  adopt _ _ q2289 (by decide +kernel)
theorem entry263493 : Good model (atOffset tile4117 5) :=
  adopt _ _ q2540 (by decide +kernel)
theorem entry263498 : Good model (atOffset tile4117 10) :=
  adopt _ _ q3537 (by decide +kernel)
theorem entry263503 : Good model (atOffset tile4117 15) :=
  adopt _ _ q2512 (by decide +kernel)
theorem entry263508 : Good model (atOffset tile4117 20) :=
  adopt _ _ q2481 (by decide +kernel)
theorem entry263513 : Good model (atOffset tile4117 25) :=
  adopt _ _ q2201 (by decide +kernel)
theorem entry263518 : Good model (atOffset tile4117 30) :=
  adopt _ _ q2196 (by decide +kernel)
theorem entry263523 : Good model (atOffset tile4117 35) :=
  adopt _ _ q2465 (by decide +kernel)
theorem entry263528 : Good model (atOffset tile4117 40) :=
  adopt _ _ q3419 (by decide +kernel)
theorem entry263533 : Good model (atOffset tile4117 45) :=
  adopt _ _ q3448 (by decide +kernel)
theorem entry263538 : Good model (atOffset tile4117 50) :=
  adopt _ _ q3434 (by decide +kernel)
theorem entry263543 : Good model (atOffset tile4117 55) :=
  adopt _ _ q3521 (by decide +kernel)

noncomputable def tile4118 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([3819, 3814, 4489, 4766, 3844, 3854, 3899, 3949, 3164, 4582, 608, 3211] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry263552 : Good model (atOffset tile4118 0) :=
  adopt _ _ q3502 (by decide +kernel)
theorem entry263557 : Good model (atOffset tile4118 5) :=
  adopt _ _ q3497 (by decide +kernel)
theorem entry263562 : Good model (atOffset tile4118 10) :=
  adopt _ _ q4001 (by decide +kernel)
theorem entry263567 : Good model (atOffset tile4118 15) :=
  adopt _ _ q4195 (by decide +kernel)
theorem entry263572 : Good model (atOffset tile4118 20) :=
  adopt _ _ q3524 (by decide +kernel)
theorem entry263577 : Good model (atOffset tile4118 25) :=
  adopt _ _ q3531 (by decide +kernel)
theorem entry263582 : Good model (atOffset tile4118 30) :=
  adopt _ _ q3569 (by decide +kernel)
theorem entry263587 : Good model (atOffset tile4118 35) :=
  adopt _ _ q3605 (by decide +kernel)
theorem entry263592 : Good model (atOffset tile4118 40) :=
  adopt _ _ q2859 (by decide +kernel)
theorem entry263597 : Good model (atOffset tile4118 45) :=
  adopt _ _ q4057 (by decide +kernel)
theorem entry263602 : Good model (atOffset tile4118 50) :=
  adopt _ _ p97 (by decide +kernel)
theorem entry263607 : Good model (atOffset tile4118 55) :=
  adopt _ _ q2906 (by decide +kernel)

noncomputable def tile4119 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([3166, 3148, 4678, 4196, 845, 817, 813, 3127, 829, 748, 4074, 4078] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry263616 : Good model (atOffset tile4119 0) :=
  adopt _ _ q2861 (by decide +kernel)
theorem entry263621 : Good model (atOffset tile4119 5) :=
  adopt _ _ q2843 (by decide +kernel)
theorem entry263626 : Good model (atOffset tile4119 10) :=
  adopt _ _ q4131 (by decide +kernel)
theorem entry263631 : Good model (atOffset tile4119 15) :=
  adopt _ _ q3799 (by decide +kernel)
theorem entry263636 : Good model (atOffset tile4119 20) :=
  adopt _ _ p115 (by decide +kernel)
theorem entry263641 : Good model (atOffset tile4119 25) :=
  adopt _ _ q707 (by decide +kernel)
theorem entry263646 : Good model (atOffset tile4119 30) :=
  adopt _ _ q703 (by decide +kernel)
theorem entry263651 : Good model (atOffset tile4119 35) :=
  adopt _ _ q2822 (by decide +kernel)
theorem entry263656 : Good model (atOffset tile4119 40) :=
  adopt _ _ q718 (by decide +kernel)
theorem entry263661 : Good model (atOffset tile4119 45) :=
  adopt _ _ q638 (by decide +kernel)
theorem entry263666 : Good model (atOffset tile4119 50) :=
  adopt _ _ q3709 (by decide +kernel)
theorem entry263671 : Good model (atOffset tile4119 55) :=
  adopt _ _ q3713 (by decide +kernel)

noncomputable def tile4120 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([4076, 2316, 2110, 1579, 4011, 4007, 659, 652, 645, 631, 963, 616] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry263680 : Good model (atOffset tile4120 0) :=
  adopt _ _ q3711 (by decide +kernel)
theorem entry263685 : Good model (atOffset tile4120 5) :=
  adopt _ _ q2032 (by decide +kernel)
theorem entry263690 : Good model (atOffset tile4120 10) :=
  adopt _ _ q1888 (by decide +kernel)
theorem entry263695 : Good model (atOffset tile4120 15) :=
  adopt _ _ q1386 (by decide +kernel)
theorem entry263700 : Good model (atOffset tile4120 20) :=
  adopt _ _ q3656 (by decide +kernel)
theorem entry263705 : Good model (atOffset tile4120 25) :=
  adopt _ _ q3652 (by decide +kernel)
theorem entry263710 : Good model (atOffset tile4120 30) :=
  adopt _ _ q560 (by decide +kernel)
theorem entry263715 : Good model (atOffset tile4120 35) :=
  adopt _ _ q553 (by decide +kernel)
theorem entry263720 : Good model (atOffset tile4120 40) :=
  adopt _ _ q546 (by decide +kernel)
theorem entry263725 : Good model (atOffset tile4120 45) :=
  adopt _ _ q532 (by decide +kernel)
theorem entry263730 : Good model (atOffset tile4120 50) :=
  adopt _ _ q841 (by decide +kernel)
theorem entry263735 : Good model (atOffset tile4120 55) :=
  adopt _ _ q517 (by decide +kernel)

noncomputable def tile4121 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([2350, 2293, 2178, 2162, 2125, 603, 581, 566, 549, 545, 529, 524] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry263744 : Good model (atOffset tile4121 0) :=
  adopt _ _ q2065 (by decide +kernel)
theorem entry263749 : Good model (atOffset tile4121 5) :=
  adopt _ _ q2010 (by decide +kernel)
theorem entry263754 : Good model (atOffset tile4121 10) :=
  adopt _ _ p239 (by decide +kernel)
theorem entry263759 : Good model (atOffset tile4121 15) :=
  adopt _ _ q1927 (by decide +kernel)
theorem entry263764 : Good model (atOffset tile4121 20) :=
  adopt _ _ q1902 (by decide +kernel)
theorem entry263769 : Good model (atOffset tile4121 25) :=
  adopt _ _ p95 (by decide +kernel)
theorem entry263774 : Good model (atOffset tile4121 30) :=
  adopt _ _ q494 (by decide +kernel)
theorem entry263779 : Good model (atOffset tile4121 35) :=
  adopt _ _ q481 (by decide +kernel)
theorem entry263784 : Good model (atOffset tile4121 40) :=
  adopt _ _ q464 (by decide +kernel)
theorem entry263789 : Good model (atOffset tile4121 45) :=
  adopt _ _ q460 (by decide +kernel)
theorem entry263794 : Good model (atOffset tile4121 50) :=
  adopt _ _ q444 (by decide +kernel)
theorem entry263799 : Good model (atOffset tile4121 55) :=
  adopt _ _ q439 (by decide +kernel)

noncomputable def tile4122 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([506, 499, 3719, 1834, 1380, 1272, 1236, 398, 728, 353, 695, 307] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry263808 : Good model (atOffset tile4122 0) :=
  adopt _ _ q421 (by decide +kernel)
theorem entry263813 : Good model (atOffset tile4122 5) :=
  adopt _ _ q414 (by decide +kernel)
theorem entry263818 : Good model (atOffset tile4122 10) :=
  adopt _ _ p306 (by decide +kernel)
theorem entry263823 : Good model (atOffset tile4122 15) :=
  adopt _ _ p211 (by decide +kernel)
theorem entry263828 : Good model (atOffset tile4122 20) :=
  adopt _ _ p168 (by decide +kernel)
theorem entry263833 : Good model (atOffset tile4122 25) :=
  adopt _ _ q1121 (by decide +kernel)
theorem entry263838 : Good model (atOffset tile4122 30) :=
  adopt _ _ p147 (by decide +kernel)
theorem entry263843 : Good model (atOffset tile4122 35) :=
  adopt _ _ q326 (by decide +kernel)
theorem entry263848 : Good model (atOffset tile4122 40) :=
  adopt _ _ q620 (by decide +kernel)
theorem entry263853 : Good model (atOffset tile4122 45) :=
  adopt _ _ q281 (by decide +kernel)
theorem entry263858 : Good model (atOffset tile4122 50) :=
  adopt _ _ q595 (by decide +kernel)
theorem entry263863 : Good model (atOffset tile4122 55) :=
  adopt _ _ q239 (by decide +kernel)

noncomputable def tile4123 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([327, 3622, 3621, 3609, 3602, 3584, 3530, 3513, 3486, 3432, 3427, 3342] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry263872 : Good model (atOffset tile4123 0) :=
  adopt _ _ q258 (by decide +kernel)
theorem entry263877 : Good model (atOffset tile4123 5) :=
  adopt _ _ q3317 (by decide +kernel)
theorem entry263882 : Good model (atOffset tile4123 10) :=
  adopt _ _ q3316 (by decide +kernel)
theorem entry263887 : Good model (atOffset tile4123 15) :=
  adopt _ _ q3304 (by decide +kernel)
theorem entry263892 : Good model (atOffset tile4123 20) :=
  adopt _ _ q3297 (by decide +kernel)
theorem entry263897 : Good model (atOffset tile4123 25) :=
  adopt _ _ q3279 (by decide +kernel)
theorem entry263902 : Good model (atOffset tile4123 30) :=
  adopt _ _ q3225 (by decide +kernel)
theorem entry263907 : Good model (atOffset tile4123 35) :=
  adopt _ _ q3208 (by decide +kernel)
theorem entry263912 : Good model (atOffset tile4123 40) :=
  adopt _ _ q3181 (by decide +kernel)
theorem entry263917 : Good model (atOffset tile4123 45) :=
  adopt _ _ q3127 (by decide +kernel)
theorem entry263922 : Good model (atOffset tile4123 50) :=
  adopt _ _ q3122 (by decide +kernel)
theorem entry263927 : Good model (atOffset tile4123 55) :=
  adopt _ _ q3037 (by decide +kernel)

noncomputable def tile4124 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([3326, 3708, 3298, 3279, 3258, 3239, 3167, 912, 906, 902, 884, 4804] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry263936 : Good model (atOffset tile4124 0) :=
  adopt _ _ q3021 (by decide +kernel)
theorem entry263941 : Good model (atOffset tile4124 5) :=
  adopt _ _ q3402 (by decide +kernel)
theorem entry263946 : Good model (atOffset tile4124 10) :=
  adopt _ _ q2993 (by decide +kernel)
theorem entry263951 : Good model (atOffset tile4124 15) :=
  adopt _ _ q2974 (by decide +kernel)
theorem entry263956 : Good model (atOffset tile4124 20) :=
  adopt _ _ q2953 (by decide +kernel)
theorem entry263961 : Good model (atOffset tile4124 25) :=
  adopt _ _ q2934 (by decide +kernel)
theorem entry263966 : Good model (atOffset tile4124 30) :=
  adopt _ _ q2862 (by decide +kernel)
theorem entry263971 : Good model (atOffset tile4124 35) :=
  adopt _ _ q792 (by decide +kernel)
theorem entry263976 : Good model (atOffset tile4124 40) :=
  adopt _ _ q786 (by decide +kernel)
theorem entry263981 : Good model (atOffset tile4124 45) :=
  adopt _ _ q782 (by decide +kernel)
theorem entry263986 : Good model (atOffset tile4124 50) :=
  adopt _ _ q764 (by decide +kernel)
theorem entry263991 : Good model (atOffset tile4124 55) :=
  adopt _ _ p583 (by decide +kernel)

noncomputable def tile4125 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([4786, 4784, 4734, 4727, 4715, 4696, 4617, 1062, 1041, 3121, 989, 3111] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry264000 : Good model (atOffset tile4125 0) :=
  adopt _ _ p575 (by decide +kernel)
theorem entry264005 : Good model (atOffset tile4125 5) :=
  adopt _ _ p574 (by decide +kernel)
theorem entry264010 : Good model (atOffset tile4125 10) :=
  adopt _ _ p556 (by decide +kernel)
theorem entry264015 : Good model (atOffset tile4125 15) :=
  adopt _ _ p553 (by decide +kernel)
theorem entry264020 : Good model (atOffset tile4125 20) :=
  adopt _ _ p548 (by decide +kernel)
theorem entry264025 : Good model (atOffset tile4125 25) :=
  adopt _ _ q4149 (by decide +kernel)
theorem entry264030 : Good model (atOffset tile4125 30) :=
  adopt _ _ q4091 (by decide +kernel)
theorem entry264035 : Good model (atOffset tile4125 35) :=
  adopt _ _ q936 (by decide +kernel)
theorem entry264040 : Good model (atOffset tile4125 40) :=
  adopt _ _ q915 (by decide +kernel)
theorem entry264045 : Good model (atOffset tile4125 45) :=
  adopt _ _ q2816 (by decide +kernel)
theorem entry264050 : Good model (atOffset tile4125 50) :=
  adopt _ _ q863 (by decide +kernel)
theorem entry264055 : Good model (atOffset tile4125 55) :=
  adopt _ _ q2806 (by decide +kernel)

noncomputable def tile4126 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([3095, 3074, 3052, 3051, 3041, 3033, 3030, 1086, 1175, 1157, 1155, 1151] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry264064 : Good model (atOffset tile4126 0) :=
  adopt _ _ q2790 (by decide +kernel)
theorem entry264069 : Good model (atOffset tile4126 5) :=
  adopt _ _ q2769 (by decide +kernel)
theorem entry264074 : Good model (atOffset tile4126 10) :=
  adopt _ _ q2747 (by decide +kernel)
theorem entry264079 : Good model (atOffset tile4126 15) :=
  adopt _ _ q2746 (by decide +kernel)
theorem entry264084 : Good model (atOffset tile4126 20) :=
  adopt _ _ q2736 (by decide +kernel)
theorem entry264089 : Good model (atOffset tile4126 25) :=
  adopt _ _ q2728 (by decide +kernel)
theorem entry264094 : Good model (atOffset tile4126 30) :=
  adopt _ _ q2725 (by decide +kernel)
theorem entry264099 : Good model (atOffset tile4126 35) :=
  adopt _ _ q955 (by decide +kernel)
theorem entry264104 : Good model (atOffset tile4126 40) :=
  adopt _ _ q1040 (by decide +kernel)
theorem entry264109 : Good model (atOffset tile4126 45) :=
  adopt _ _ q1022 (by decide +kernel)
theorem entry264114 : Good model (atOffset tile4126 50) :=
  adopt _ _ q1020 (by decide +kernel)
theorem entry264119 : Good model (atOffset tile4126 55) :=
  adopt _ _ q1016 (by decide +kernel)

noncomputable def tile4127 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([2990, 1132, 2961, 2960, 2953, 2946, 2940, 4157, 2907, 1319, 1318, 2885] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry264128 : Good model (atOffset tile4127 0) :=
  adopt _ _ q2685 (by decide +kernel)
theorem entry264133 : Good model (atOffset tile4127 5) :=
  adopt _ _ q997 (by decide +kernel)
theorem entry264138 : Good model (atOffset tile4127 10) :=
  adopt _ _ q2656 (by decide +kernel)
theorem entry264143 : Good model (atOffset tile4127 15) :=
  adopt _ _ q2655 (by decide +kernel)
theorem entry264148 : Good model (atOffset tile4127 20) :=
  adopt _ _ q2648 (by decide +kernel)
theorem entry264153 : Good model (atOffset tile4127 25) :=
  adopt _ _ q2641 (by decide +kernel)
theorem entry264158 : Good model (atOffset tile4127 30) :=
  adopt _ _ q2635 (by decide +kernel)
theorem entry264163 : Good model (atOffset tile4127 35) :=
  adopt _ _ q3773 (by decide +kernel)
theorem entry264168 : Good model (atOffset tile4127 40) :=
  adopt _ _ q2602 (by decide +kernel)
theorem entry264173 : Good model (atOffset tile4127 45) :=
  adopt _ _ q1167 (by decide +kernel)
theorem entry264178 : Good model (atOffset tile4127 50) :=
  adopt _ _ q1166 (by decide +kernel)
theorem entry264183 : Good model (atOffset tile4127 55) :=
  adopt _ _ q2580 (by decide +kernel)

noncomputable def tile4128 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([1805, 1226, 1382, 1888, 2041, 2021, 2072, 4351, 4242, 4241, 4093, 1513] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry264192 : Good model (atOffset tile4128 0) :=
  adopt _ _ q1600 (by decide +kernel)
theorem entry264197 : Good model (atOffset tile4128 5) :=
  adopt _ _ q1082 (by decide +kernel)
theorem entry264202 : Good model (atOffset tile4128 10) :=
  adopt _ _ q1213 (by decide +kernel)
theorem entry264207 : Good model (atOffset tile4128 15) :=
  adopt _ _ q1675 (by decide +kernel)
theorem entry264212 : Good model (atOffset tile4128 20) :=
  adopt _ _ q1826 (by decide +kernel)
theorem entry264217 : Good model (atOffset tile4128 25) :=
  adopt _ _ q1806 (by decide +kernel)
theorem entry264222 : Good model (atOffset tile4128 30) :=
  adopt _ _ q1855 (by decide +kernel)
theorem entry264227 : Good model (atOffset tile4128 35) :=
  adopt _ _ p451 (by decide +kernel)
theorem entry264232 : Good model (atOffset tile4128 40) :=
  adopt _ _ q3834 (by decide +kernel)
theorem entry264237 : Good model (atOffset tile4128 45) :=
  adopt _ _ q3833 (by decide +kernel)
theorem entry264242 : Good model (atOffset tile4128 50) :=
  adopt _ _ q3726 (by decide +kernel)
theorem entry264247 : Good model (atOffset tile4128 55) :=
  adopt _ _ q1324 (by decide +kernel)

noncomputable def tile4129 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([1471, 1692, 1458, 1450, 2199, 2128, 1650, 2727, 2714, 2713, 2708, 2001] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry264256 : Good model (atOffset tile4129 0) :=
  adopt _ _ q1282 (by decide +kernel)
theorem entry264261 : Good model (atOffset tile4129 5) :=
  adopt _ _ q1490 (by decide +kernel)
theorem entry264266 : Good model (atOffset tile4129 10) :=
  adopt _ _ q1269 (by decide +kernel)
theorem entry264271 : Good model (atOffset tile4129 15) :=
  adopt _ _ q1261 (by decide +kernel)
theorem entry264276 : Good model (atOffset tile4129 20) :=
  adopt _ _ q1951 (by decide +kernel)
theorem entry264281 : Good model (atOffset tile4129 25) :=
  adopt _ _ q1904 (by decide +kernel)
theorem entry264286 : Good model (atOffset tile4129 30) :=
  adopt _ _ q1448 (by decide +kernel)
theorem entry264291 : Good model (atOffset tile4129 35) :=
  adopt _ _ q2429 (by decide +kernel)
theorem entry264296 : Good model (atOffset tile4129 40) :=
  adopt _ _ q2416 (by decide +kernel)
theorem entry264301 : Good model (atOffset tile4129 45) :=
  adopt _ _ q2415 (by decide +kernel)
theorem entry264306 : Good model (atOffset tile4129 50) :=
  adopt _ _ q2410 (by decide +kernel)
theorem entry264311 : Good model (atOffset tile4129 55) :=
  adopt _ _ q1787 (by decide +kernel)

noncomputable def tile4130 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([3884, 1979, 1968, 1950, 2648, 2255, 2275, 2645, 2638, 2585, 2864, 2787] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry264320 : Good model (atOffset tile4130 0) :=
  adopt _ _ q3559 (by decide +kernel)
theorem entry264325 : Good model (atOffset tile4130 5) :=
  adopt _ _ q1765 (by decide +kernel)
theorem entry264330 : Good model (atOffset tile4130 10) :=
  adopt _ _ q1754 (by decide +kernel)
theorem entry264335 : Good model (atOffset tile4130 15) :=
  adopt _ _ q1736 (by decide +kernel)
theorem entry264340 : Good model (atOffset tile4130 20) :=
  adopt _ _ q2350 (by decide +kernel)
theorem entry264345 : Good model (atOffset tile4130 25) :=
  adopt _ _ q1984 (by decide +kernel)
theorem entry264350 : Good model (atOffset tile4130 30) :=
  adopt _ _ q1996 (by decide +kernel)
theorem entry264355 : Good model (atOffset tile4130 35) :=
  adopt _ _ q2347 (by decide +kernel)
theorem entry264360 : Good model (atOffset tile4130 40) :=
  adopt _ _ q2340 (by decide +kernel)
theorem entry264365 : Good model (atOffset tile4130 45) :=
  adopt _ _ q2287 (by decide +kernel)
theorem entry264370 : Good model (atOffset tile4130 50) :=
  adopt _ _ q2559 (by decide +kernel)
theorem entry264375 : Good model (atOffset tile4130 55) :=
  adopt _ _ q2483 (by decide +kernel)

noncomputable def tile4131 : ℕ := by
  run_tac
    let load : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return Short.expand stream stride initialCells[n]!
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo key).value? | throwError "missing old coefficient row"
      let some r := e.consumeMData.rawNatLit? | throwError "expected literal raw vector"
      return Short.expand stream stride r
    let items ← ([2784, 2782, 4457, 2448, 2436, 2433, 2432, 2424, 2414, 2543, 3829, 3805] : List ℕ).mapM load
    Lean.Elab.Tactic.closeMainGoal `table (Lean.mkRawNatLit (combine items))
theorem entry264384 : Good model (atOffset tile4131 0) :=
  adopt _ _ q2480 (by decide +kernel)
theorem entry264389 : Good model (atOffset tile4131 5) :=
  adopt _ _ q2478 (by decide +kernel)
theorem entry264394 : Good model (atOffset tile4131 10) :=
  adopt _ _ q3980 (by decide +kernel)
theorem entry264399 : Good model (atOffset tile4131 15) :=
  adopt _ _ q2156 (by decide +kernel)
theorem entry264404 : Good model (atOffset tile4131 20) :=
  adopt _ _ q2144 (by decide +kernel)
theorem entry264409 : Good model (atOffset tile4131 25) :=
  adopt _ _ q2141 (by decide +kernel)
theorem entry264414 : Good model (atOffset tile4131 30) :=
  adopt _ _ q2140 (by decide +kernel)
theorem entry264419 : Good model (atOffset tile4131 35) :=
  adopt _ _ q2132 (by decide +kernel)
theorem entry264424 : Good model (atOffset tile4131 40) :=
  adopt _ _ q2122 (by decide +kernel)
theorem entry264429 : Good model (atOffset tile4131 45) :=
  adopt _ _ q2246 (by decide +kernel)
theorem entry264434 : Good model (atOffset tile4131 50) :=
  adopt _ _ q3512 (by decide +kernel)
theorem entry264439 : Good model (atOffset tile4131 55) :=
  adopt _ _ q3488 (by decide +kernel)
#print axioms entry264439
end MultiplicationBudget.BReflection.TransferWide.System019.Enlarged.Dictionary
