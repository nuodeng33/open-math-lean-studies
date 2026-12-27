module
public import FirstSliceBulk019M00017
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
def rawCell2685 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 972)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2387 : ℕ := Short.expand stream stride rawCell2685
def rawCell2686 : ℕ := by
  run_tac
    let w := short (thin 10 0x10c4a18f7eae94c4332c484e74dad2ab41a50482a96b06ab19a0a6e401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2388 : ℕ := Short.expand stream stride rawCell2686
def rawCell2687 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 650)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2389 : ℕ := Short.expand stream stride rawCell2687
def rawCell2688 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 651)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2390 : ℕ := Short.expand stream stride rawCell2688
def rawCell2689 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 652)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2391 : ℕ := Short.expand stream stride rawCell2689
def rawCell2690 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 977)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2392 : ℕ := Short.expand stream stride rawCell2690
def rawCell2691 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 653)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2393 : ℕ := Short.expand stream stride rawCell2691
def rawCell2692 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 1701)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2394 : ℕ := Short.expand stream stride rawCell2692
def rawCell2693 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 666)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2395 : ℕ := Short.expand stream stride rawCell2693
def rawCell2694 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 730)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2396 : ℕ := Short.expand stream stride rawCell2694
def rawCell2695 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 731)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2397 : ℕ := Short.expand stream stride rawCell2695
def rawCell2696 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 674)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2398 : ℕ := Short.expand stream stride rawCell2696
def rawCell2697 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 732)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2399 : ℕ := Short.expand stream stride rawCell2697
def rawCell2698 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 733)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2400 : ℕ := Short.expand stream stride rawCell2698
def rawCell2699 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1215)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2401 : ℕ := Short.expand stream stride rawCell2699
def rawCell2700 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 735)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2402 : ℕ := Short.expand stream stride rawCell2700
def rawCell2701 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1218)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2403 : ℕ := Short.expand stream stride rawCell2701
def rawCell2702 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1227)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2404 : ℕ := Short.expand stream stride rawCell2702
def rawCell2703 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 736)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2405 : ℕ := Short.expand stream stride rawCell2703
def rawCell2704 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 737)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2406 : ℕ := Short.expand stream stride rawCell2704
def rawCell2705 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1222)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2407 : ℕ := Short.expand stream stride rawCell2705
def rawCell2706 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1230)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2408 : ℕ := Short.expand stream stride rawCell2706
def rawCell2707 : ℕ := by
  run_tac
    let w := short (thin 28 0x7c8950a82514210ae0341490b72a429dad4b1f55188eaf051d7132a8367d50d00b6a75f740ac6880a5790b327a0d9d641a88f0615f5abac634f4b881200b04d3ea09d3335b6336a7536d5126a02d52b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2409 : ℕ := Short.expand stream stride rawCell2707
def rawCell2708 : ℕ := by
  run_tac
    let w := short (thin 10 0x24b4a18e46ae15cd7276bacca960d17441a70e82aee3069dba0086b0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2410 : ℕ := Short.expand stream stride rawCell2708
def rawCell2709 : ℕ := by
  run_tac
    let w := short (thin 10 0x1c9ca189deae357d722b9accb060d37641a2e882a1e42e9dc600bb7401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2411 : ℕ := Short.expand stream stride rawCell2709
def rawCell2710 : ℕ := by
  run_tac
    let w := short (thin 28 0x6c429007c8160fcae39394992d2a4c4fad5ae35526ceaf2c7d70277ab47235d22b6a70e1d4a307a88d5f5b0ae6ad3b5d5ad1d060b060b952c0f6ec8125d104dc3a09b6bc1b2d4826e090503c852bb8c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2412 : ℕ := Short.expand stream stride rawCell2710
def rawCell2711 : ℕ := by
  run_tac
    let w := short (thin 40 0x9fad6007c82a0fcac39395792d294dec81d89f593496bd7d7d46d71ac9afb54bd36b2168d70211ab42675c8fcea24d9d7c58fabc4ef5b0e46b0456d461c3ab460f5c1abea815cd5a76baf5a3a0315a4032a680c583048a960bb804092dc836e41008ba20138740b6d78025a900dc12058790a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2413 : ℕ := Short.expand stream stride rawCell2711
def rawCell2712 : ℕ := by
  run_tac
    let w := short (thin 10 0x20fca1963eae0e1d72307acda560d15d41a2b182adaf068b5200b82401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2414 : ℕ := Short.expand stream stride rawCell2712
def rawCell2713 : ℕ := by
  run_tac
    let w := short (thin 35 0xd8850a36cae01f20483f2b6e4e55a4b4a6b7b215627d54d25aa9ae35a8b46b8099d4a3f3a8936759963ea913bd70391ac515b5a070ea2183d586afa98573559daeab68e80ed2b061c020d96e413720828575060ac608b7640e2e8816e1d02db5e0e16a401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2415 : ℕ := Short.expand stream stride rawCell2713
def rawCell2714 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1824)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2416 : ℕ := Short.expand stream stride rawCell2714
def rawCell2715 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1827)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2417 : ℕ := Short.expand stream stride rawCell2715
def rawCell2716 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1830)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2418 : ℕ := Short.expand stream stride rawCell2716
def rawCell2717 : ℕ := by
  run_tac
    let w := short (thin 10 0xf901a6ceae13bd72391accafe0d39341a6f682add9068ba200b87401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2419 : ℕ := Short.expand stream stride rawCell2717
def rawCell2718 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1834)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2420 : ℕ := Short.expand stream stride rawCell2718
def rawCell2719 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1838)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2421 : ℕ := Short.expand stream stride rawCell2719
def rawCell2720 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1906)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2422 : ℕ := Short.expand stream stride rawCell2720
def rawCell2721 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2063)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2423 : ℕ := Short.expand stream stride rawCell2721
def rawCell2722 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2067)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2424 : ℕ := Short.expand stream stride rawCell2722
def rawCell2723 : ℕ := by
  run_tac
    let w := short (thin 10 0x236ca18b46ae099d723f3acda0e0d15a41a2a682ae01068b7200b90401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2425 : ℕ := Short.expand stream stride rawCell2723
def rawCell2724 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2090)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2426 : ℕ := Short.expand stream stride rawCell2724
def rawCell2725 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2094)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2427 : ℕ := Short.expand stream stride rawCell2725
def rawCell2726 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 962)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2428 : ℕ := Short.expand stream stride rawCell2726
def rawCell2727 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 963)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2429 : ℕ := Short.expand stream stride rawCell2727
def rawCell2728 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 964)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2430 : ℕ := Short.expand stream stride rawCell2728
def rawCell2729 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 967)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2431 : ℕ := Short.expand stream stride rawCell2729
def rawCell2730 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 968)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2432 : ℕ := Short.expand stream stride rawCell2730
def rawCell2731 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 969)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2433 : ℕ := Short.expand stream stride rawCell2731
def rawCell2732 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 972)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2434 : ℕ := Short.expand stream stride rawCell2732
def rawCell2733 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1535)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2435 : ℕ := Short.expand stream stride rawCell2733
def rawCell2734 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1546)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2436 : ℕ := Short.expand stream stride rawCell2734
def rawCell2735 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1549)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2437 : ℕ := Short.expand stream stride rawCell2735
def rawCell2736 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x5c000000000000000000000000000000000001106c00080000000008005,24), (0x9662e89e220d820121d70751289c7220000000000000028000000000000000000b00000001d00000,25), (0xf355dc98e7aae40001559d5d1f0bc00000000000000000629d5a648f7964d90e5b75d20168604b06,26), (0x19ade9a747b610dad8958858a3c60d0c2bf71,27), (0x80023900018000000600000000002ca00020048da00018300000000000000,28), (0x8ef08e1e5eb2c4000000000000000000000000000000000000000000000000000000000000000000,29), (0x3bfb2a726c714762cd1c8e9c2496ab9616c2f11a0c34c5b0a8db0e259364bb9d028f03474b75063c,30), (0x202787e99ce264378598b660caca33,31), (0x440000000000000000d000000000000000000000000000000003a000000000000000000000,32), (0xb0000000000000d00000000000000000140000000000e000000800000000000000000000000,33), (0x400001600000000000000000040000000001600000001c0000000003c000000a00000000000398,34), (0xd8000000000000000000a80000280000006000000000050000000100000020000,35), (0x2a1a162b9d000000000000000000000000000000,36), (0x80edea754dc1cd5db48d525e0880003000000000002e900000000000000000000001600000000000,37), (0x6e491f2d9906b1b00002b445e49fa2353075fa2611a753de9d24dece7069c8e327555765507c4e92,38), (0x822e850a7ad042258a16719fac9a5b465739831c287544e6be64926c76662d815a031d019f490171,39), (0x510a3cd5db62b981ad96e6ba8ae326d306c42c5e1db715bb636b11a12da989ef1943635336624bc2,40), (0xc9223c8b27c1dbc656b56172d09f8b38aeb33c430b031345b875dfa5f244391c1f26dccf728b946a,41), (0x7be23a6cf5e325b1d656971ea833b229e7ec69148ac5e19c50c5d070ae53,42)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v298 : ℕ := Short.expand stream stride rawCell2736
def rawCell2737 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 2367)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2438 : ℕ := Short.expand stream stride rawCell2737
def rawCell2738 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 552)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2439 : ℕ := Short.expand stream stride rawCell2738
def rawCell2739 : ℕ := by
  run_tac
    let w := short (thin 10 0x18c4a19b56ae0cdd72141ace5060d502c1a9b982b3bf0691de00cd2401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2440 : ℕ := Short.expand stream stride rawCell2739
def rawCell2740 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 2381)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2441 : ℕ := Short.expand stream stride rawCell2740
def rawCell2741 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 2385)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2442 : ℕ := Short.expand stream stride rawCell2741
def rawCell2742 : ℕ := by
  run_tac
    let w := short (thin 40 0x5b42a0c4c529928ac37395769929435e81df6909180ebda9b4074ee8480cb548246b2331d706cdab4e835c9c6ea2327d7c0dbabc33f5b04beb033dd461a5ab43575c1c7ea811dd5a6a7af52a0534b7c0395880d23904a4ea0ba240a99cb8367ee28919e014a4c0b99780285300e5f205a978a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2443 : ℕ := Short.expand stream stride rawCell2742
def rawCell2743 : ℕ := by
  run_tac
    let w := short (thin 10 0x50a1cf520ea6d432d3c84c2c60d33141a14382acb90685ce008bf401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2444 : ℕ := Short.expand stream stride rawCell2743
def rawCell2744 : ℕ := by
  run_tac
    let w := short (thin 28 0x6a09509b2514084ae03a9490ab2a527c8553ad0514feafaa643148683697d0d52020762540ad0080a7a90b33ca0da3b41a13e2e03020b87c40f66b81228104d8d609862c1b70f6a61c305198a028a1c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2445 : ℕ := Short.expand stream stride rawCell2744
def rawCell2745 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x1203800300000000048810,24), (0x5f0a36e5dd3496b1c3a563e0976397d8000000000000010000000000000000000b00000000000000,25), (0xdf619e17742100002b55a94b7642000000000000000001c3cb6b37a4139e33d5209ad02cab0364d,26), (0x9f1059f2f35dddfd56e0a43291ebf9b429c8,27), (0x130006e00007000e001c00000000000c002c002a8400007000000000000000,28), (0xe18e103de795b0900000000000000000000000000000000000000000000000000000000000000000,29), (0xb207dda8c31d7716cf674d8a0d8fa408bcf5ab3a235fc3e50966e9be3b92450daa404b6d810f2864,30), (0x3801bd0085493baf10fe50d874408f,31), (0x100000000000000000c0000000000000000000000000000000038000000000000000000000,32), (0xb00000000000005000000000000000000200000000004000005800000000000000000000000,33), (0x6800002800000000000000000600000000003600000002400000000008000000000000000000236,34), (0x28000000000000000000500000780000019000000000090000000110000058000,35), (0xacc6ed3445000000000000000000000000000000,36), (0x1335b95d351f3167d615497a03000058000000000028900000000000000000000002a00000000000,37), (0xa9e06db62702c6f00008d191b2f2e8c487c6ecd8461d6e7a5783bb19cd853b0cacd93e8d83c1ba4a,38), (0x2a6604a1cb590886a05ace3ab3e14f09f4e401b0a89b374304f138a7edad0e41690077063b2501a6,39), (0xf74e1c1eebef49b006c315c0bdc868ba6f0ad50ee90a82a6bc6f3a7933619609e57462ce916bb058,40), (0xe6ae32f9fc6ae50e917a6ace900ba0318517d2792b49c98000036a4adfa70177ae1076e5a6c85025,41), (0x113b0298c9bd841dc5930a1cda4e29a968e157cc4dd618109927be15a7915ddd92426001,42)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v299 : ℕ := Short.expand stream stride rawCell2745
def rawCell2746 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 2408)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2446 : ℕ := Short.expand stream stride rawCell2746
def rawCell2747 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1093)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2447 : ℕ := Short.expand stream stride rawCell2747
def rawCell2748 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1094)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2448 : ℕ := Short.expand stream stride rawCell2748
def rawCell2749 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 2383)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2449 : ℕ := Short.expand stream stride rawCell2749
def rawCell2750 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1095)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2450 : ℕ := Short.expand stream stride rawCell2750
def rawCell2751 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1099)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2451 : ℕ := Short.expand stream stride rawCell2751
def rawCell2752 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1104)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2452 : ℕ := Short.expand stream stride rawCell2752
def rawCell2753 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1105)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2453 : ℕ := Short.expand stream stride rawCell2753
def rawCell2754 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1546)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2454 : ℕ := Short.expand stream stride rawCell2754
def rawCell2755 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1549)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2455 : ℕ := Short.expand stream stride rawCell2755
def rawCell2756 : ℕ := by
  run_tac
    let w := short (thin 10 0x1a54a18226ae081d72651acca7a0d1b941a86882b1cd06a362009b18a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2456 : ℕ := Short.expand stream stride rawCell2756
def rawCell2757 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xf421d91b3c4aac91bc694e420b000000000000000000000000000000000000000000000000000000,37), (0x63fd38d22b0010f0000749448c8dc9d7a04df5eb75afdc81ed0bd40c6253bd697587c72e672815ae,38), (0xa18a01d86ef2851168fa6c0d85bf4f6bdad380d57d810dc2a23901bd02262880c97aea7cb26680f3,39), (0x3372,40), (0x6d5021e40000ee1200c0000000000000000000000000000000000000000000000000000000000000,42), (0x11f7975,43)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v300 : ℕ := Short.expand stream stride rawCell2757
def rawCell2758 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 2404)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2457 : ℕ := Short.expand stream stride rawCell2758
def rawCell2759 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 2366)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2458 : ℕ := Short.expand stream stride rawCell2759
def rawCell2760 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xe2a23e803edd8aabd612956601800000000000000000000000000000000000000000000000000000,37), (0x2f2f22b88806a1b0000f93abb171bd8782031fa943961ee399b7806202d78bcf6c1744c998ab4914,38), (0x180ab028bd21c736ac41170a32239330b1000dadab36e94c6815b898f03641a0a126d91a8e81a3,39), (0x2661,40), (0x36e03a00000790a72c00000000000000000000000000000000000000000000000000000000000000,42), (0x26e5d6c30e,43)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v301 : ℕ := Short.expand stream stride rawCell2760
def rawCell2761 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 2408)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2459 : ℕ := Short.expand stream stride rawCell2761
def rawCell2762 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 544)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2460 : ℕ := Short.expand stream stride rawCell2762
def rawCell2763 : ℕ := by
  run_tac
    let w := short (thin 10 0x87ca18506ae81743217daccf360d23bc1a9a482a9c906931e00cf4c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2461 : ℕ := Short.expand stream stride rawCell2763
def rawCell2764 : ℕ := by
  run_tac
    let w := short (thin 10 0x95ca1866eae0c3d7302e84ceca0d4efc1a47782b42306939200a63c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2462 : ℕ := Short.expand stream stride rawCell2764
def rawCell2765 : ℕ := by
  run_tac
    let w := short (thin 28 0x7c3950c6251451cae12b94921f2a484c855b75051b56af0b3d7019bab42835d02bea77f440afcc80830f5b40ba0d0bed5a6d42e0eca0b9e6c0f9df8128ef04e69209a37c1ba886a68d105284602a72401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2463 : ℕ := Short.expand stream stride rawCell2765
def rawCell2766 : ℕ := by
  run_tac
    let w := short (thin 40 0x1382a0c6252851cac12b95721f294f4e51d0990954da1dabf406dba849d3904ba2212327d700dbab433f5c84bea236ad7c167abc3375b0506b0057d46fe8835f990c061ea881741a17daf4da8534a3c0397680c765048f360bccd4094678372930091de014d240b46f803510d0d1a205d08c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2464 : ℕ := Short.expand stream stride rawCell2766
def rawCell2767 : ℕ := by
  run_tac
    let w := short (thin 10 0x51ca1859eae7f4432fcc84e3720d23dc1a44082a8df06aa21a0a34401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2465 : ℕ := Short.expand stream stride rawCell2767
def rawCell2768 : ℕ := by
  run_tac
    let w := short (thin 35 0xf87289898ae3189441472b64ae55887ca6bd3955426415536829b750a993eb80cfd4a12fa88dab59859ea90cdd70141ac415f5a3fa2027e6418187a9a05d0585f6ab36a14f1b906266a0da33c139498288f706110208cefc0e47781734902d1be0e544341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2466 : ℕ := Short.expand stream stride rawCell2768
def rawCell2769 : ℕ := by
  run_tac
    let w := short (thin 10 0x2b9019a76ae39bd72709acc4b45d37e41a74782a55e2e9fd6008f78a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2467 : ℕ := Short.expand stream stride rawCell2769
def rawCell2770 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xba36a851c601e6e6bf95d15207800000000000000000000000000000000000000000000000000000,37), (0x1de94edd90261b0001140aeee486ea2df85ea1a4ad04671f071bc17ccf9d0afc43276e8771ec825,38), (0x464a06df79c702a1473d6c9acb9eb7b34b4580061a95d076ade8d37b75323cc162a66c668dac026c,39), (0x2187,40), (0x48a5c580000268d52c00000000000000000000000000000000000000000000000000000000000000,42), (0x2d3f572c2d922e0040f20b9,43)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v302 : ℕ := Short.expand stream stride rawCell2770
def rawCell2771 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 2404)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2468 : ℕ := Short.expand stream stride rawCell2771
def rawCell2772 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 2358)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2469 : ℕ := Short.expand stream stride rawCell2772
def rawCell2773 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1091)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2470 : ℕ := Short.expand stream stride rawCell2773
def rawCell2774 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1092)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2471 : ℕ := Short.expand stream stride rawCell2774
def rawCell2775 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x35f59a353b10088e434e912c00000000000000000000000000000000000000000000000000000000,37), (0x861455851a053a2000166d0538ee370a76e9d421495690737cf3947e73876525e6937ca17032779c,38), (0xb2000f04d12da85cac37d4ee1c4daeb226e0019073286403e929e1947800cc08e26af1f59c08020,39), (0x1730,40), (0x8bb76a0000028d32c000000000000000000000000000000000000000000000000000000000000000,42), (0x423936147174438781cd804075716,43)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v303 : ℕ := Short.expand stream stride rawCell2775
def rawCell2776 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 2408)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2472 : ℕ := Short.expand stream stride rawCell2776
def rawCell2777 : ℕ := by
  run_tac
    let w := short (thin 35 0xeb7289928ae0a394460b2b64585587bca6b8e1553fb4154ee82aa190a836eb80d2d4a1aba882cf5982bea97f4430fcc844d8b5a05c6a20aed5817ba9a071058436ab80f80e7ca2e265e0da14c1397c82890506125e08a37c0ea886968d102e7020e264c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2473 : ℕ := Short.expand stream stride rawCell2777
def rawCell2778 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d10a1d5ba0e3bdd726adacc6b60d3ddc1a73082a7bc2e8efc509e00a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2474 : ℕ := Short.expand stream stride rawCell2778
def rawCell2779 : ℕ := by
  run_tac
    let w := short (thin 10 0x1c94a1d5ca0e359d7277bacc5160d3d641a7bb82a8022e8f78509df8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2475 : ℕ := Short.expand stream stride rawCell2779
def rawCell2780 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d08a1d5520e368d726b3acc5aa0d3cb41a7ac82a7882e9004509ef0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2476 : ℕ := Short.expand stream stride rawCell2780
def rawCell2781 : ℕ := by
  run_tac
    let w := short (thin 10 0x34101957eae545d726d1acd96a0d0ef8ba79682b28a2e8f1050a008a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2477 : ℕ := Short.expand stream stride rawCell2781
def rawCell2782 : ℕ := by
  run_tac
    let w := short (thin 28 0x1f0290a7c515664ae0682097422a48fdad63dd0514ceafa6943055fab6aa90d165ea72d5d4a025a895175b1b46ad359d5acbb06196a0b8b540f1df152f2d04deb2098ff0bb736826f5f052514529e20a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2478 : ℕ := Short.expand stream stride rawCell2782
def rawCell2783 : ℕ := by
  run_tac
    let w := short (thin 40 0x3c22a0a7c529664ac068217742294b5481d1fb5943e21d9454071ee8487d754ccca12a6d431402834a275cd31202299d7d4d283cabf5b5552102cbd465abab404b5c2a2ea8368d5a6b3af59760332e40317380ccb50485aa0b8e08a9731836ebb009e5a013d640b1fe142e6d00debe05ca28a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2479 : ℕ := Short.expand stream stride rawCell2783
def rawCell2784 : ℕ := by
  run_tac
    let w := short (thin 10 0x654a1b72a0eac0432079acc52e0d0f341a1de82af5f069d7200bc8401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2480 : ℕ := Short.expand stream stride rawCell2784
def rawCell2785 : ℕ := by
  run_tac
    let w := short (thin 10 0x4e4a1b6b20e012d7358084c67a0d0f0c1a1e682ae6d069ebe00bae401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2481 : ℕ := Short.expand stream stride rawCell2785
def rawCell2786 : ℕ := by
  run_tac
    let w := short (thin 10 0x1664a1d34a0e2d5d72025acd8d20d37341a1e182a3fc2e9cda00bd7c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2482 : ℕ := Short.expand stream stride rawCell2786
def rawCell2787 : ℕ := by
  run_tac
    let w := short (thin 28 0x79c9501c65156b0ae2cc9491392a43b1ad65b10552c20fa874314d2835b590d17c6a72cbd4a017a88b575b0096adac041a1630618d20b8cf40f6e68123c304c79a098fb8bb744826ef30507f852b9b401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2483 : ℕ := Short.expand stream stride rawCell2787
def rawCell2788 : ℕ := by
  run_tac
    let w := short (thin 40 0xa729601c65296b0ac2cc95713929556e51c76359256a1d5574072d884a3dd04ad92125bc4314288368050cb53202a5843d50e83e9a50b36b2102f8d46597ab402f5c16aea8012d5b5808742c60308440374668cc6904867a0bb2d40916a83628b008786010f340b1f7142e8900dde6058ff0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2484 : ℕ := Short.expand stream stride rawCell2788
def rawCell2789 : ℕ := by
  run_tac
    let w := short (thin 10 0x698a1b77a0e00bd72003acc52a0d10541a1ea82ae89069de600b9a401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2485 : ℕ := Short.expand stream stride rawCell2789
def rawCell2790 : ℕ := by
  run_tac
    let w := short (thin 10 0x16b0a1d43a0e2cbd72017acd9ca0d36dc1a20a82a3ee2e9d1200bbcc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2486 : ℕ := Short.expand stream stride rawCell2790
def rawCell2791 : ℕ := by
  run_tac
    let w := short (thin 28 0x7609501b85157b4ae2d61491a62a445fad66ed0554d20f004d7150e835bbd0d1806a72f8d4a075a88b2f5b005ead001d5a18d0619ca0b8a540f6db81241504c7aa098d90bb725826eab0507dc52ba2401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2487 : ℕ := Short.expand stream stride rawCell2791
def rawCell2792 : ℕ := by
  run_tac
    let w := short (thin 40 0xa289601b85297b4ac2d61571a629404481c8bf59265a1d5b340737684a5b104b4121264b43143e8368510cb58202a9a43c009abea1d0b377a10300d465f1ab40eb5c165ea800bd5a003af431a0306840373e68cce504852a0bb1a40919e83629700882a010f540b1b2142e4b00dd56058fb8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2488 : ℕ := Short.expand stream stride rawCell2792
def rawCell2793 : ℕ := by
  run_tac
    let w := short (thin 10 0x17b4a18026ae2f8d72075acda8a0d373c1a1c582a3642e9c9600baac01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2489 : ℕ := Short.expand stream stride rawCell2793
def rawCell2794 : ℕ := by
  run_tac
    let w := short (thin 28 0xae290ad65140690e2f69495ea2a4439ad489f5517b6af2fbd70009ab40c35d2836a7300d4a605a88be35b01d6ad2fad5abcb061a8a0bb46c0f6e781238b04dc72098f98bb73a8263b82d06c852b92c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2490 : ℕ := Short.expand stream stride rawCell2794
def rawCell2795 : ℕ := by
  run_tac
    let w := short (thin 40 0x3ee2a0ad65280690c2f69575ea29410281c87359437a1d96e40644faca6ed04ce1a12a3f430549ab687d0cd39a022f6d7c5f7abc0135b0186b0506d46601ab4c0b5c17c6a803ad5a5f5af5796030704030e880cd45049a360bb3940914a836d430087160138e40b1f3142e7500c770558d90a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2491 : ℕ := Short.expand stream stride rawCell2795
def rawCell2796 : ℕ := by
  run_tac
    let w := short (thin 10 0x690197deae300d72605acc32c5d36941a6f482a3e62e9cea008ee0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2492 : ℕ := Short.expand stream stride rawCell2796
def rawCell2797 : ℕ := by
  run_tac
    let w := short (thin 35 0x15c50948cae2b594401a436bda5597a8a6840a1521cd550de82889f5ad1fa18a1f40b4e6808bdb5997dea9004d70061ac541b5a1806a2302d585f1a980eb5597d6ab5e580e1962e19ca0d8a54136a1828da5061bd208b73c0e1c5816e3902c7cc5e39d401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2493 : ℕ := Short.expand stream stride rawCell2797
def rawCell2798 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 628)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2494 : ℕ := Short.expand stream stride rawCell2798
def rawCell2799 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 963)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2495 : ℕ := Short.expand stream stride rawCell2799
def rawCell2800 : ℕ := by
  run_tac
    let w := short (thin 10 0x810a1d5ea0eab943356e84dcf5ad391c1a75982af59069eee00b98401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2496 : ℕ := Short.expand stream stride rawCell2800
def rawCell2801 : ℕ := by
  run_tac
    let w := short (thin 10 0x534a1d2b20eaaa43357284dd19ad3a441a72382af2d069eb200bddc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2497 : ℕ := Short.expand stream stride rawCell2801
def rawCell2802 : ℕ := by
  run_tac
    let w := short (thin 10 0x14f8a194ceae2afd7355484c4220d0d88ba74882a3be2e9e5a00bd6401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2498 : ℕ := Short.expand stream stride rawCell2802
def rawCell2803 : ℕ := by
  run_tac
    let w := short (thin 28 0x76a950b0651438cae29f14914d2a4329ad555d051586afa58430533ab69590d543a07a6940adac808abf5b55520dab941ac8d0604220bba334f1b1152e9104dc8e09b7341b1e18263cd05077c52bcb401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2499 : ℕ := Short.expand stream stride rawCell2803
def rawCell2804 : ℕ := by
  run_tac
    let w := short (thin 40 0xa0b960b0652838cac29f15714d2954fc51c6535926821d8e2406aae84a51504ae2a129ea430b788369b50cb4f2022b0d7d4b083ca675b52b210a874074d2835b590c157ea8aaa41b57287591a0333140314380c211049d19abb2e4091738362fd009d2201391c0b6e68023c300c79a058ef8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2500 : ℕ := Short.expand stream stride rawCell2804
def rawCell2805 : ℕ := by
  run_tac
    let w := short (thin 10 0x3d4a1d4a20e6e543350284c4ce0d0cc41a70682a3cd06877a00b92401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2501 : ℕ := Short.expand stream stride rawCell2805
def rawCell2806 : ℕ := by
  run_tac
    let w := short (thin 10 0x1fe651b7320e6d6432dca84dcf9ad0f8c1a19882a3c306879a008ef401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2502 : ℕ := Short.expand stream stride rawCell2806
def rawCell2807 : ℕ := by
  run_tac
    let w := short (thin 28 0x3d195010e514370ae0719497f99653148556cd05557a0fa9a4314b0835b990d0026a7a8740adde80a9a50b36b20d6e541a1810603420bb9f34f6c08123e304c66209b6dc1b20a8263d5051b9a028f0c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2503 : ℕ := Short.expand stream stride rawCell2807
def rawCell2808 : ℕ := by
  run_tac
    let w := short (thin 40 0x64696010e528370ac0719577f9954b0a51e6290900721d5a0406b6684955d048a5212625430c968356f10c911a02aaf43d53483e9610b373210004d4750e835bbd0c534a086d641adca87430203062c0370f68c1a1049cf9ab8844097466b6e7ad087c6010cc40b6db80241500c7aa05b73401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2504 : ℕ := Short.expand stream stride rawCell2808
def rawCell2809 : ℕ := by
  run_tac
    let w := short (thin 10 0x42ca1802eae6ef43358a84c3a20d105c1a6e882a4150687aa00b79401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2505 : ℕ := Short.expand stream stride rawCell2809
def rawCell2810 : ℕ := by
  run_tac
    let w := short (thin 10 0x370a1d4d20ea87432dde84c3820d34a41a20b82adb706882a008f5401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2506 : ℕ := Short.expand stream stride rawCell2810
def rawCell2811 : ℕ := by
  run_tac
    let w := short (thin 28 0x6f9950acc5155acae06e14910b2a537c8565b90517aeaf2f6d715348340175d17dea7004d4a061a8aa1d0b377a0dac541abd10603820b87440f69481241704dba209b73c1b1c5826e39051b6e02905401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2507 : ℕ := Short.expand stream stride rawCell2811
def rawCell2812 : ℕ := by
  run_tac
    let w := short (thin 40 0xa13960acc5295acac06e15710b294bfa51e6f90926a21d95d4072dc8496cd04ae1212a4043147e83592d0cb4ea022f5d7c5edabea690b002eb02fbd46009ab40c35c543a086ef41b58a8757a20307240310980c1c10483a20b86840973e6b626700882e0137440b6e780238b00dc7205b6dc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2508 : ℕ := Short.expand stream stride rawCell2812
def rawCell2813 : ℕ := by
  run_tac
    let w := short (thin 10 0x15aca197b6ae004d72061acd7ea0d381c1a6dc82adcf06871600b8e401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2509 : ℕ := Short.expand stream stride rawCell2813
def rawCell2814 : ℕ := by
  run_tac
    let w := short (thin 35 0xdf32880c8ae2b314456b2b61b855842ca6afe9559be4149a882a5b90ad2021864b40ad3a808bd75997b6a9a9a43000bac4bef5a0026a2030d5950e819bbd05d62a0b5e880ebf50603420db9f353133828e07061b7208b4a40e20b816dd102db9e0e0e2c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2510 : ℕ := Short.expand stream stride rawCell2814
def rawCell2815 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 640)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2511 : ℕ := Short.expand stream stride rawCell2815
def rawCell2816 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 967)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2512 : ℕ := Short.expand stream stride rawCell2816
def rawCell2817 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 968)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2513 : ℕ := Short.expand stream stride rawCell2817
def rawCell2818 : ℕ := by
  run_tac
    let w := short (thin 10 0x4b8a1d4ca0ea5643357a84dc3dad38d41a73e82ae91069c8e00bacc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2514 : ℕ := Short.expand stream stride rawCell2818
def rawCell2819 : ℕ := by
  run_tac
    let w := short (thin 10 0x160ca19586ae299d734ac84c3160d0ed0ba71a82a3622e9d2200b91c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2515 : ℕ := Short.expand stream stride rawCell2819
def rawCell2820 : ℕ := by
  run_tac
    let w := short (thin 28 0x765950b7a51421cae2c194912e2a43b3ad5681051766afaaf430561ab6a650d54d207a5840adcc808a675b52b20dabd41ac330603160bb87b4f1da152e3504dcfa09b6041b1f18263310506c452ba4401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2516 : ℕ := Short.expand stream stride rawCell2820
def rawCell2821 : ℕ := by
  run_tac
    let w := short (thin 40 0xa14960b7a52821cac2c195712e2954aa51c7675926ba1d94c406b4084a38904ae2212a43430c4a8367a90cb3ca022ecd7d55e83cac35b54ca10a9a4074b0835b990c14cea8a5641b57a87586603335c0314080c18b049c3dabb3140914383627f009c6a0139f40b6c08023e300c662058d88a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2517 : ℕ := Short.expand stream stride rawCell2821
def rawCell2822 : ℕ := by
  run_tac
    let w := short (thin 10 0x498a1d5020e6e643352884c4260d0e941a6c982a3e306866200b83401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2518 : ℕ := Short.expand stream stride rawCell2822
def rawCell2823 : ℕ := by
  run_tac
    let w := short (thin 10 0x21ca1d57a0ea58432dcc84c3920d35441a1d282ad810687c6008cc401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2519 : ℕ := Short.expand stream stride rawCell2823
def rawCell2824 : ℕ := by
  run_tac
    let w := short (thin 28 0x721950c1c515598ae0439491262a532085657505174eaf2f5d7155e836a810d17b6a7a9a40a00ba8a9610b37320da9441aba70603920b884c0f6a88123a504db2609b4a41b20b826dd1051b02028f8c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2520 : ℕ := Short.expand stream stride rawCell2824
def rawCell2825 : ℕ := by
  run_tac
    let w := short (thin 40 0xa5d960c1c529598ac043957126294caa51e64109275a1d9884072ba84968104acb212aa64314808358950cb402022e9d7c5ebabeabd0b5502102f6d475348340175c52c2086e641b52887574e0305d4030fe80c1c90484260b862c0970f6b61c300874a01364c0b69480241700dba205b60401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2521 : ℕ := Short.expand stream stride rawCell2825
def rawCell2826 : ℕ := by
  run_tac
    let w := short (thin 10 0x1598a197aeaea9a43200bacd7d60d37541a6d382ad2906882e00b74401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2522 : ℕ := Short.expand stream stride rawCell2826
def rawCell2827 : ℕ := by
  run_tac
    let w := short (thin 35 0xe43288084ae3071445662b610e558498a6b2a9559904149d682a5750ad5321862540ad00808ba75997aea9aaf431540844bdb5a54d202005d594b0819b9905d4a20b5d380ebeb0603160db87b530e1828dd5061b4e08b5440e1d2816d9302da520e105c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2523 : ℕ := Short.expand stream stride rawCell2827
def rawCell2828 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 640)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2524 : ℕ := Short.expand stream stride rawCell2828
def rawCell2829 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 648)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2525 : ℕ := Short.expand stream stride rawCell2829
def rawCell2830 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 972)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2526 : ℕ := Short.expand stream stride rawCell2830
def rawCell2831 : ℕ := by
  run_tac
    let w := short (thin 10 0x15c8a1983eaea994325a5acc3fa0d39bc1a1c616ae35069cfa008e78a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2527 : ℕ := Short.expand stream stride rawCell2831
def rawCell2832 : ℕ := by
  run_tac
    let w := short (thin 10 0x16f4a19766ae2b0d7353284c2ea0d0e00ba73782a3b42e9c6a00b9f401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2528 : ℕ := Short.expand stream stride rawCell2832
def rawCell2833 : ℕ := by
  run_tac
    let w := short (thin 28 0x7f2914dc515838ae2de9495722a43fbad662105276eaf2e9d705d9ab4c1f5d17aea7aaf40b540808ac35b54ca0d2d2d5a1a62e02ea0b87f40f1c0152e6f04c71859b5441b1d2826d9305076852b8d401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2529 : ℕ := Short.expand stream stride rawCell2833
def rawCell2834 : ℕ := by
  run_tac
    let w := short (thin 40 0x4312a14dc529838ac2de95757229405681c7f75947821d1efd4731084a53104cb121229fd7154c83690d0cd2fa024edd7c5d3abcbb35b183eb02f5d4755e836a810c1586a8a9941a5a5af434c5331b4036c180c1750483fa0bb35c09140836c6b009cde010e30ab6a88023a500db26058ed0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2530 : ℕ := Short.expand stream stride rawCell2834
def wireM18R15S0 : ℕ × ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let collect : List ℕ → Lean.Elab.Tactic.TacticM ℕ := fun ns => do
      let mut z := 0
      for i in ns.reverse do
        let v ← fetch i
        z := Short.expand stream stride v + (z <<< 5)
      return z
    let x ← collect [972, 650, 651, 652, 977, 653, 1701, 666, 674]
    let y ← collect [2685, 2687, 2688, 2689, 2690, 2691, 2692, 2693, 2696]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM18R15S0 : Bundle.Follows s 33554432 wireM18R15S0.1 wireM18R15S0.2 :=
  Bundle.follow readyGate15 (by decide +kernel) (by decide +kernel)

def wireM18R21S0 : ℕ × ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let collect : List ℕ → Lean.Elab.Tactic.TacticM ℕ := fun ns => do
      let mut z := 0
      for i in ns.reverse do
        let v ← fetch i
        z := Short.expand stream stride v + (z <<< 5)
      return z
    let x ← collect [730, 731, 732, 733, 1215, 735, 1218, 1227, 736, 737, 1222, 1230]
    let y ← collect [2694, 2695, 2697, 2698, 2699, 2700, 2701, 2702, 2703, 2704, 2705, 2706]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM18R21S0 : Bundle.Follows s 34359738368 wireM18R21S0.1 wireM18R21S0.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

def wireM18R21S1 : ℕ × ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let collect : List ℕ → Lean.Elab.Tactic.TacticM ℕ := fun ns => do
      let mut z := 0
      for i in ns.reverse do
        let v ← fetch i
        z := Short.expand stream stride v + (z <<< 5)
      return z
    let x ← collect [1824, 1827, 1830, 1834, 1838, 1906, 2063, 2067, 2090, 2094, 1535, 1546]
    let y ← collect [2714, 2715, 2716, 2718, 2719, 2720, 2721, 2722, 2724, 2725, 2733, 2734]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM18R21S1 : Bundle.Follows s 34359738368 wireM18R21S1.1 wireM18R21S1.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

def wireM18R18S0 : ℕ × ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let collect : List ℕ → Lean.Elab.Tactic.TacticM ℕ := fun ns => do
      let mut z := 0
      for i in ns.reverse do
        let v ← fetch i
        z := Short.expand stream stride v + (z <<< 5)
      return z
    let x ← collect [962, 963, 964, 967, 968, 969, 972, 552, 1093, 1094, 1095, 1099]
    let y ← collect [2726, 2727, 2728, 2729, 2730, 2731, 2732, 2738, 2747, 2748, 2750, 2751]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM18R18S0 : Bundle.Follows s 1073741824 wireM18R18S0.1 wireM18R18S0.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

def wireM18R18S1 : ℕ × ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let collect : List ℕ → Lean.Elab.Tactic.TacticM ℕ := fun ns => do
      let mut z := 0
      for i in ns.reverse do
        let v ← fetch i
        z := Short.expand stream stride v + (z <<< 5)
      return z
    let x ← collect [1104, 1105, 1546, 1549, 544, 1091, 1092]
    let y ← collect [2752, 2753, 2754, 2755, 2762, 2773, 2774]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM18R18S1 : Bundle.Follows s 1073741824 wireM18R18S1.1 wireM18R18S1.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

def wireM18R12S0 : ℕ × ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let collect : List ℕ → Lean.Elab.Tactic.TacticM ℕ := fun ns => do
      let mut z := 0
      for i in ns.reverse do
        let v ← fetch i
        z := Short.expand stream stride v + (z <<< 5)
      return z
    let x ← collect [2367, 2381, 2385, 2383, 2366, 2358]
    let y ← collect [2737, 2740, 2741, 2749, 2759, 2772]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM18R12S0 : Bundle.Follows s 1048576 wireM18R12S0.1 wireM18R12S0.2 :=
  Bundle.follow readyGate12 (by decide +kernel) (by decide +kernel)

def wireM18R9S0 : ℕ × ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let collect : List ℕ → Lean.Elab.Tactic.TacticM ℕ := fun ns => do
      let mut z := 0
      for i in ns.reverse do
        let v ← fetch i
        z := Short.expand stream stride v + (z <<< 5)
      return z
    let x ← collect [2408, 2404, 640]
    let y ← collect [2746, 2758, 2828]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM18R9S0 : Bundle.Follows s 32768 wireM18R9S0.1 wireM18R9S0.2 :=
  Bundle.follow readyGate9 (by decide +kernel) (by decide +kernel)

def wireM18R6S0 : ℕ × ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let collect : List ℕ → Lean.Elab.Tactic.TacticM ℕ := fun ns => do
      let mut z := 0
      for i in ns.reverse do
        let v ← fetch i
        z := Short.expand stream stride v + (z <<< 5)
      return z
    let x ← collect [2408, 2404, 628, 963, 640, 967, 968, 648, 972]
    let y ← collect [2761, 2771, 2798, 2799, 2815, 2816, 2817, 2829, 2830]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM18R6S0 : Bundle.Follows s 1024 wireM18R6S0.1 wireM18R6S0.2 :=
  Bundle.follow readyGate6 (by decide +kernel) (by decide +kernel)

lemma q2387 : Good s t2387 := Bundle.recover ready fiveMask_ok wiredM18R15S0 0 (by decide) t2387 q848 (by decide +kernel) (by decide +kernel)
lemma q2388 : Good s t2388 := shift hs t2388 34393391104 0x19c80074e50003002d1d0057d7000e0029ae00583a00190029c400585e0013003fcc0031a5001a00461a003202001a0045c80032040015004579003333001a0040bf0032ea00010045a00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2389 : Good s t2389 := Bundle.recover ready fiveMask_ok wiredM18R15S0 5 (by decide) t2389 q551 (by decide +kernel) (by decide +kernel)
def cells41 : List ℕ := [rawCell2624, rawCell2625, rawCell2626, rawCell2627, rawCell2628, rawCell2629, rawCell2630, rawCell2631, rawCell2632, rawCell2633, rawCell2634, rawCell2635, rawCell2636, rawCell2637, rawCell2638, rawCell2639, rawCell2640, rawCell2641, rawCell2642, rawCell2643, rawCell2644, rawCell2645, rawCell2646, rawCell2647, rawCell2648, rawCell2649, rawCell2650, rawCell2651, rawCell2652, rawCell2653, rawCell2654, rawCell2655, rawCell2656, rawCell2657, rawCell2658, rawCell2659, rawCell2660, rawCell2661, rawCell2662, rawCell2663, rawCell2664, rawCell2665, rawCell2666, rawCell2667, rawCell2668, rawCell2669, rawCell2670, rawCell2671, rawCell2672, rawCell2673, rawCell2674, rawCell2675, rawCell2676, rawCell2677, rawCell2678, rawCell2679, rawCell2680, rawCell2681, rawCell2682, rawCell2683, rawCell2684, rawCell2685, rawCell2686, rawCell2687]
def group41 : Short.Bucket s stream stride := ⟨cells41,by decide +kernel,directPush (x:=rawCell2624) (by decide +kernel) q2326 (directPush (x:=rawCell2625) (by decide +kernel) q2327 (directPush (x:=rawCell2626) (by decide +kernel) q2328 (directPush (x:=rawCell2627) (by decide +kernel) q2329 (directPush (x:=rawCell2628) (by decide +kernel) q2330 (directPush (x:=rawCell2629) (by decide +kernel) q2331 (directPush (x:=rawCell2630) (by decide +kernel) q2332 (directPush (x:=rawCell2631) (by decide +kernel) q2333 (directPush (x:=rawCell2632) (by decide +kernel) q2334 (directPush (x:=rawCell2633) (by decide +kernel) q2335 (directPush (x:=rawCell2634) (by decide +kernel) q2336 (directPush (x:=rawCell2635) (by decide +kernel) q2337 (directPush (x:=rawCell2636) (by decide +kernel) q2338 (directPush (x:=rawCell2637) (by decide +kernel) q2339 (directPush (x:=rawCell2638) (by decide +kernel) q2340 (directPush (x:=rawCell2639) (by decide +kernel) q2341 (directPush (x:=rawCell2640) (by decide +kernel) q2342 (directPush (x:=rawCell2641) (by decide +kernel) q2343 (directPush (x:=rawCell2642) (by decide +kernel) q2344 (directPush (x:=rawCell2643) (by decide +kernel) q2345 (directPush (x:=rawCell2644) (by decide +kernel) q2346 (directPush (x:=rawCell2645) (by decide +kernel) q2347 (directPush (x:=rawCell2646) (by decide +kernel) q2348 (directPush (x:=rawCell2647) (by decide +kernel) q2349 (directPush (x:=rawCell2648) (by decide +kernel) q2350 (directPush (x:=rawCell2649) (by decide +kernel) q2351 (directPush (x:=rawCell2650) (by decide +kernel) q2352 (directPush (x:=rawCell2651) (by decide +kernel) q2353 (directPush (x:=rawCell2652) (by decide +kernel) q2354 (directPush (x:=rawCell2653) (by decide +kernel) q2355 (directPush (x:=rawCell2654) (by decide +kernel) q2356 (directPush (x:=rawCell2655) (by decide +kernel) q2357 (directPush (x:=rawCell2656) (by decide +kernel) q2358 (directPush (x:=rawCell2657) (by decide +kernel) q2359 (directPush (x:=rawCell2658) (by decide +kernel) q2360 (directPush (x:=rawCell2659) (by decide +kernel) q2361 (directPush (x:=rawCell2660) (by decide +kernel) q2362 (directPush (x:=rawCell2661) (by decide +kernel) q2363 (directPush (x:=rawCell2662) (by decide +kernel) q2364 (directPush (x:=rawCell2663) (by decide +kernel) q2365 (directPush (x:=rawCell2664) (by decide +kernel) q2366 (directPush (x:=rawCell2665) (by decide +kernel) q2367 (directPush (x:=rawCell2666) (by decide +kernel) q2368 (directPush (x:=rawCell2667) (by decide +kernel) q2369 (directPush (x:=rawCell2668) (by decide +kernel) q2370 (directPush (x:=rawCell2669) (by decide +kernel) q2371 (directPush (x:=rawCell2670) (by decide +kernel) q2372 (directPush (x:=rawCell2671) (by decide +kernel) q2373 (directPush (x:=rawCell2672) (by decide +kernel) q2374 (directPush (x:=rawCell2673) (by decide +kernel) q2375 (directPush (x:=rawCell2674) (by decide +kernel) q2376 (directPush (x:=rawCell2675) (by decide +kernel) q2377 (directPush (x:=rawCell2676) (by decide +kernel) q2378 (directPush (x:=rawCell2677) (by decide +kernel) q2379 (directPush (x:=rawCell2678) (by decide +kernel) q2380 (directPush (x:=rawCell2679) (by decide +kernel) q2381 (directPush (x:=rawCell2680) (by decide +kernel) q2382 (directPush (x:=rawCell2681) (by decide +kernel) q2383 (directPush (x:=rawCell2682) (by decide +kernel) q2384 (directPush (x:=rawCell2683) (by decide +kernel) q2385 (directPush (x:=rawCell2684) (by decide +kernel) q2386 (directPush (x:=rawCell2685) (by decide +kernel) q2387 (directPush (x:=rawCell2686) (by decide +kernel) q2388 (directPush (x:=rawCell2687) (by decide +kernel) q2389 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q2390 : Good s t2390 := Bundle.recover ready fiveMask_ok wiredM18R15S0 10 (by decide) t2390 q552 (by decide +kernel) (by decide +kernel)
lemma q2391 : Good s t2391 := Bundle.recover ready fiveMask_ok wiredM18R15S0 15 (by decide) t2391 q553 (by decide +kernel) (by decide +kernel)
lemma q2392 : Good s t2392 := Bundle.recover ready fiveMask_ok wiredM18R15S0 20 (by decide) t2392 q852 (by decide +kernel) (by decide +kernel)
lemma q2393 : Good s t2393 := Bundle.recover ready fiveMask_ok wiredM18R15S0 25 (by decide) t2393 q554 (by decide +kernel) (by decide +kernel)
lemma q2394 : Good s t2394 := Bundle.recover ready fiveMask_ok wiredM18R15S0 30 (by decide) t2394 q1499 (by decide +kernel) (by decide +kernel)
lemma q2395 : Good s t2395 := Bundle.recover ready fiveMask_ok wiredM18R15S0 35 (by decide) t2395 q567 (by decide +kernel) (by decide +kernel)
lemma q2396 : Good s t2396 := Bundle.recover ready fiveMask_ok wiredM18R21S0 0 (by decide) t2396 q622 (by decide +kernel) (by decide +kernel)
lemma q2397 : Good s t2397 := Bundle.recover ready fiveMask_ok wiredM18R21S0 5 (by decide) t2397 q623 (by decide +kernel) (by decide +kernel)
lemma q2398 : Good s t2398 := Bundle.recover ready fiveMask_ok wiredM18R15S0 40 (by decide) t2398 q575 (by decide +kernel) (by decide +kernel)
lemma q2399 : Good s t2399 := Bundle.recover ready fiveMask_ok wiredM18R21S0 10 (by decide) t2399 q624 (by decide +kernel) (by decide +kernel)
lemma q2400 : Good s t2400 := Bundle.recover ready fiveMask_ok wiredM18R21S0 15 (by decide) t2400 q625 (by decide +kernel) (by decide +kernel)
lemma q2401 : Good s t2401 := Bundle.recover ready fiveMask_ok wiredM18R21S0 20 (by decide) t2401 p141 (by decide +kernel) (by decide +kernel)
lemma q2402 : Good s t2402 := Bundle.recover ready fiveMask_ok wiredM18R21S0 25 (by decide) t2402 q627 (by decide +kernel) (by decide +kernel)
lemma q2403 : Good s t2403 := Bundle.recover ready fiveMask_ok wiredM18R21S0 30 (by decide) t2403 p142 (by decide +kernel) (by decide +kernel)
lemma q2404 : Good s t2404 := Bundle.recover ready fiveMask_ok wiredM18R21S0 35 (by decide) t2404 p144 (by decide +kernel) (by decide +kernel)
lemma q2405 : Good s t2405 := Bundle.recover ready fiveMask_ok wiredM18R21S0 40 (by decide) t2405 q628 (by decide +kernel) (by decide +kernel)
lemma q2406 : Good s t2406 := Bundle.recover ready fiveMask_ok wiredM18R21S0 45 (by decide) t2406 p108 (by decide +kernel) (by decide +kernel)
lemma q2407 : Good s t2407 := Bundle.recover ready fiveMask_ok wiredM18R21S0 50 (by decide) t2407 p143 (by decide +kernel) (by decide +kernel)
lemma q2408 : Good s t2408 := Bundle.recover ready fiveMask_ok wiredM18R21S0 55 (by decide) t2408 p145 (by decide +kernel) (by decide +kernel)
lemma q2409 : Good s t2409 := shift hs t2409 34426880000 0x12940074e50008001ad80057d7000500161b0057fa001c0015ff00583a000900164e00585e0012002c7c00323f0015002df5003192000a002e3f003290000f002b7f0031f400180029f7003202000d002a57003204001a002b440032a9000700265900321e000500269600324800020029c000333300160026b10032ea000d002a380033b6000d00450b0016ab0018003b760012d80017003b8500130d000f00457c0017b800090040c90013d100130045be0017f6001300405f0017f4001b003c2c0013bb0013004094001826001400455e00235e000500409e001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2410 : Good s t2410 := shift hs t2410 34460401665 0x1ec40074e50003002cf60057d7000e002c8a00583a0019002ee300585e00130043690031a5001a0043ac003202001a0047d20032040015004835003333001a0048320032ea0001004c650033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2411 : Good s t2411 := shift hs t2411 34460401696 0x1cbe0074e50003002c690057d7000e002e8500583a0019002c8a00585e00130043850031a5001a0047b0003202001a0043ac0032040015004c81003333001a0048350032ea00010048320033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2412 : Good s t2412 := shift hs t2412 34460401664 0x1c5b0074e500080020a00057d70005001dd60057fa001c001cbe00583a0009001ec400585e001200315500323f00150031e6003192000a003007003290000f002df50031f40018002c69003202000d002cf6003204001a002f840032a90007002c0f00321e0005002cb10032480002002e850033330016002c8a0032ea000d002ee30033b6000d0047520016ab00180043850012d8001700436900130d000f0047b00017b800090043ac0013d100130047d20017f6001300479b0017f4001b0043980013bb00130047c80018260014004c8100235e0005004835001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2413 : Good s t2413 := shift hs t2413 34460401664 0x352800587b00100020a00057d7000a001dd60057fa0018001cbe00583a0017001ec400585e000a00275800349f000700315500323f00120031c00031ac001d0033050031a800030031e600319200120031ec0031cd00090032d40031ba0012002c960031a60018002c360031a5000d002bc70031db0019002d270031f90002003007003290001e002df50031f4000f002c690032020016002cf60032040010002f840032a90003002c0f00321e000d002cb10032480018002e850033330008002c8a0032ea000d002ee30033b6001d0047520016ab000600437800127c000300436a0012fc00060043850012d8001200436900130d00170047c4001a5b00090043a00015e2001b0047e4001a8900020043ac0013d100020047d20017f6000b00479b0017f400010043980013bb00030047c8001826000b004c8100235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2414 : Good s t2414 := shift hs t2414 34460402688 0x1dd60074e50003002df50057d7000e002c0f00583a0019002cb100585e00130047590031a5001a00437e003202001a004375003204001500479b003333001a0043980032ea00010047c80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2415 : Good s t2415 := shift hs t2415 34460401664 0x1c5b0074e50002001e720057e4001c0020a00057d70004001dd60057fa001b001cbe00583a0016001ec400585e000d00275800349f001500315500323f000a0031c00031ac000a0031e60031920015002c960031a60018002bc70031db0005002d270031f900020030070032900013002df50031f40009002c690032020018002cf60032040011002f840032a90014002c0f00321e0002002cb1003248000c002e850033330006002c8a0032ea000b002ee30033b6000b0047520016ab00070047590016fc00180047c4001a5b001b0043a00015e200130047e4001a89001400437e00139a001800437500139700110047b00017b8000e0043ac0013d1000b0047d20017f6000b00479b0017f4001c0043980013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2416 : Good s t2416 := Bundle.recover ready fiveMask_ok wiredM18R21S1 0 (by decide) t2416 p208 (by decide +kernel) (by decide +kernel)
lemma q2417 : Good s t2417 := Bundle.recover ready fiveMask_ok wiredM18R21S1 5 (by decide) t2417 p209 (by decide +kernel) (by decide +kernel)
lemma q2418 : Good s t2418 := Bundle.recover ready fiveMask_ok wiredM18R21S1 10 (by decide) t2418 p210 (by decide +kernel) (by decide +kernel)
lemma q2419 : Good s t2419 := shift hs t2419 34460434432 0x20a00074e500030030070057d7000e002c6900583a0019002cf600585e00130043830031a5001a0047ea003202001a0047ba00320400150047b0003333001a0043ac0032ea00010047d20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2420 : Good s t2420 := Bundle.recover ready fiveMask_ok wiredM18R21S1 15 (by decide) t2420 p211 (by decide +kernel) (by decide +kernel)
lemma q2421 : Good s t2421 := Bundle.recover ready fiveMask_ok wiredM18R21S1 20 (by decide) t2421 p212 (by decide +kernel) (by decide +kernel)
lemma q2422 : Good s t2422 := Bundle.recover ready fiveMask_ok wiredM18R21S1 25 (by decide) t2422 p213 (by decide +kernel) (by decide +kernel)
lemma q2423 : Good s t2423 := Bundle.recover ready fiveMask_ok wiredM18R21S1 30 (by decide) t2423 p215 (by decide +kernel) (by decide +kernel)
lemma q2424 : Good s t2424 := Bundle.recover ready fiveMask_ok wiredM18R21S1 35 (by decide) t2424 p216 (by decide +kernel) (by decide +kernel)
lemma q2425 : Good s t2425 := shift hs t2425 34461450240 0x1e720074e50003002c960057d7000e002bc700583a0019002d2700585e00130047470031a5001a004378003202001a00436a00320400150047c4003333001a0043a00032ea00010047e40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2426 : Good s t2426 := Bundle.recover ready fiveMask_ok wiredM18R21S1 40 (by decide) t2426 p217 (by decide +kernel) (by decide +kernel)
lemma q2427 : Good s t2427 := Bundle.recover ready fiveMask_ok wiredM18R21S1 45 (by decide) t2427 p218 (by decide +kernel) (by decide +kernel)
lemma q2428 : Good s t2428 := Bundle.recover ready fiveMask_ok wiredM18R18S0 0 (by decide) t2428 q840 (by decide +kernel) (by decide +kernel)
lemma q2429 : Good s t2429 := Bundle.recover ready fiveMask_ok wiredM18R18S0 5 (by decide) t2429 q841 (by decide +kernel) (by decide +kernel)
lemma q2430 : Good s t2430 := Bundle.recover ready fiveMask_ok wiredM18R18S0 10 (by decide) t2430 p122 (by decide +kernel) (by decide +kernel)
lemma q2431 : Good s t2431 := Bundle.recover ready fiveMask_ok wiredM18R18S0 15 (by decide) t2431 q844 (by decide +kernel) (by decide +kernel)
lemma q2432 : Good s t2432 := Bundle.recover ready fiveMask_ok wiredM18R18S0 20 (by decide) t2432 q845 (by decide +kernel) (by decide +kernel)
lemma q2433 : Good s t2433 := Bundle.recover ready fiveMask_ok wiredM18R18S0 25 (by decide) t2433 p123 (by decide +kernel) (by decide +kernel)
lemma q2434 : Good s t2434 := Bundle.recover ready fiveMask_ok wiredM18R18S0 30 (by decide) t2434 q848 (by decide +kernel) (by decide +kernel)
lemma q2435 : Good s t2435 := Bundle.recover ready fiveMask_ok wiredM18R21S1 50 (by decide) t2435 p189 (by decide +kernel) (by decide +kernel)
lemma q2436 : Good s t2436 := Bundle.recover ready fiveMask_ok wiredM18R21S1 55 (by decide) t2436 p190 (by decide +kernel) (by decide +kernel)
lemma q2437 : Good s t2437 := Quick.move hs ready readyGate21 t2437 p191 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p298 : Good s v298 := Short.verify (d:=stride) hs stream_ok v298 [(0x5c000000000000000000000000000000000001106c00080000000008005,group24), (0x9662e89e220d820121d70751289c7220000000000000028000000000000000000b00000001d00000,group25), (0xf355dc98e7aae40001559d5d1f0bc00000000000000000629d5a648f7964d90e5b75d20168604b06,group26), (0x19ade9a747b610dad8958858a3c60d0c2bf71,group27), (0x80023900018000000600000000002ca00020048da00018300000000000000,group28), (0x8ef08e1e5eb2c4000000000000000000000000000000000000000000000000000000000000000000,group29), (0x3bfb2a726c714762cd1c8e9c2496ab9616c2f11a0c34c5b0a8db0e259364bb9d028f03474b75063c,group30), (0x202787e99ce264378598b660caca33,group31), (0x440000000000000000d000000000000000000000000000000003a000000000000000000000,group32), (0xb0000000000000d00000000000000000140000000000e000000800000000000000000000000,group33), (0x400001600000000000000000040000000001600000001c0000000003c000000a00000000000398,group34), (0xd8000000000000000000a80000280000006000000000050000000100000020000,group35), (0x2a1a162b9d000000000000000000000000000000,group36), (0x80edea754dc1cd5db48d525e0880003000000000002e900000000000000000000001600000000000,group37), (0x6e491f2d9906b1b00002b445e49fa2353075fa2611a753de9d24dece7069c8e327555765507c4e92,group38), (0x822e850a7ad042258a16719fac9a5b465739831c287544e6be64926c76662d815a031d019f490171,group39), (0x510a3cd5db62b981ad96e6ba8ae326d306c42c5e1db715bb636b11a12da989ef1943635336624bc2,group40), (0xc9223c8b27c1dbc656b56172d09f8b38aeb33c430b031345b875dfa5f244391c1f26dccf728b946a,group41)] (Packet.join (Packet.add 19 q2390 (Packet.add 18 q2391 (Packet.add 11 q2392 (Packet.add 1 q2393 (Packet.add 7 q2394 (Packet.add 8 q2395 (Packet.add 23 q2396 (Packet.add 24 q2397 (Packet.add 16 q2398 (Packet.add 2 q2399 (Packet.add 7 q2400 (Packet.add 3 q2401 (Packet.add 30 q2402 (Packet.add 2 q2403 (Packet.add 11 q2404 (Packet.add 17 q2405 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 20 q2406 (Packet.add 8 q2407 (Packet.add 26 q2408 (Packet.add 24 q2409 (Packet.add 30 q2410 (Packet.add 19 q2411 (Packet.add 7 q2412 (Packet.add 5 q2413 (Packet.add 18 q2414 (Packet.add 29 q2415 (Packet.add 12 q2416 (Packet.add 16 q2417 (Packet.add 10 q2418 (Packet.add 15 q2419 (Packet.add 28 q2420 (Packet.add 18 q2421 (partial_zero s))))))))))))))))) (Packet.add 22 q2422 (Packet.add 18 q2423 (Packet.add 21 q2424 (Packet.add 3 q2425 (Packet.add 27 q2426 (Packet.add 18 q2427 (Packet.add 12 q2428 (Packet.add 28 q2429 (Packet.add 21 q2430 (Packet.add 7 q2431 (Packet.add 27 q2432 (Packet.add 20 q2433 (Packet.add 3 q2434 (Packet.add 17 q2435 (Packet.add 15 q2436 (Packet.add 15 q2437 (partial_zero s))))))))))))))))))) (by decide +kernel)
lemma q2438 : Good s t2438 := Bundle.recover ready fiveMask_ok wiredM18R12S0 0 (by decide) t2438 p285 (by decide +kernel) (by decide +kernel)
lemma q2439 : Good s t2439 := Bundle.recover ready fiveMask_ok wiredM18R18S0 35 (by decide) t2439 q467 (by decide +kernel) (by decide +kernel)
lemma q2440 : Good s t2440 := shift hs t2440 2148597760 0x1bc80074e50003002e980057d7000e002bfb00583a0019002bce00585e0013004a050031a5001a004ac9003202001a004a7d0032040015004aa3003333001a00453b0032ea0001004a680033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2441 : Good s t2441 := Bundle.recover ready fiveMask_ok wiredM18R12S0 5 (by decide) t2441 q2094 (by decide +kernel) (by decide +kernel)
lemma q2442 : Good s t2442 := Bundle.recover ready fiveMask_ok wiredM18R12S0 10 (by decide) t2442 q2098 (by decide +kernel) (by decide +kernel)
lemma q2443 : Good s t2443 := shift hs t2443 2149580800 0x1b4b00587b0010001bbd0057d7000a001be10057fa0018001c7e00583a0017001c3000585e000a00221100349f000700283c00323f0012002e2f0031ac001d002afd0031a80003002ad90031920012002b600031cd0009002b760031ba0012002e5f0031a60018002e940031a5000d002ece0031db0019002ebb0031f90002002e55003290001e002b9b0031f4000f002bfd0032020016002bc50032040010002e6b0032a90003002c0000321e000d002c030032480018002ebd0033330008002c4b0032ea000d002e810033b6001d0050370016ab0006004a3300127c0003004a1c0012fc00060049e00012d800120049fe00130d0017004fd7001a5b0009004a8f0015e2001b004f86001a89000200452b0013d10002004a0d0017f6000b004a5b0017f400010044ed0013bb0003004a40001826000b0050be00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2444 : Good s t2444 := shift hs t2444 34360819776 0x15ab0074e50003002a4c0057d7000e002acf00583a001900270000585e00130041750031a5001a004726003202001a0042070032040015004720003333001a0042370032ea00010042420033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2445 : Good s t2445 := shift hs t2445 34360852480 0x116c0074e50008001a700057d700050015b80057fa001c00160c00583a000900164200585e00120029a000323f001500254d003192000a002dcd003290000f002b080031f40018002aa5003202000d002ac1003204001a002aa20032a9000700268700321e00050026e20032480002002a4c00333300160026db0032ea000d002a9d0033b6000d004c2e0016ab00180041840012d800170041bc00130d000f00472f0017b800090042040013d100130046f90017f600130041890017f4001b003d080013bb00130041a5001826001400472600235e0005004207001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p299 : Good s v299 := Short.verify (d:=stride) hs stream_ok v299 [(0x1203800300000000048810,group24), (0x5f0a36e5dd3496b1c3a563e0976397d8000000000000010000000000000000000b00000000000000,group25), (0xdf619e17742100002b55a94b7642000000000000000001c3cb6b37a4139e33d5209ad02cab0364d,group26), (0x9f1059f2f35dddfd56e0a43291ebf9b429c8,group27), (0x130006e00007000e001c00000000000c002c002a8400007000000000000000,group28), (0xe18e103de795b0900000000000000000000000000000000000000000000000000000000000000000,group29), (0xb207dda8c31d7716cf674d8a0d8fa408bcf5ab3a235fc3e50966e9be3b92450daa404b6d810f2864,group30), (0x3801bd0085493baf10fe50d874408f,group31), (0x100000000000000000c0000000000000000000000000000000038000000000000000000000,group32), (0xb00000000000005000000000000000000200000000004000005800000000000000000000000,group33), (0x6800002800000000000000000600000000003600000002400000000008000000000000000000236,group34), (0x28000000000000000000500000780000019000000000090000000110000058000,group35), (0xacc6ed3445000000000000000000000000000000,group36), (0x1335b95d351f3167d615497a03000058000000000028900000000000000000000002a00000000000,group37), (0xa9e06db62702c6f00008d191b2f2e8c487c6ecd8461d6e7a5783bb19cd853b0cacd93e8d83c1ba4a,group38), (0x2a6604a1cb590886a05ace3ab3e14f09f4e401b0a89b374304f138a7edad0e41690077063b2501a6,group39), (0xf74e1c1eebef49b006c315c0bdc868ba6f0ad50ee90a82a6bc6f3a7933619609e57462ce916bb058,group40), (0xe6ae32f9fc6ae50e917a6ace900ba0318517d2792b49c98000036a4adfa70177ae1076e5a6c85025,group41)] (Packet.join (Packet.join (Packet.add 13 q2438 (Packet.add 18 q2439 (Packet.add 17 q2440 (Packet.add 9 q2441 (Packet.add 1 q2442 (Packet.add 12 q2443 (Packet.add 7 q2444 (Packet.add 17 q2445 (Packet.add 1 q2390 (Packet.add 24 q2392 (Packet.add 4 q2393 (Packet.add 4 q2394 (Packet.add 9 q2395 (Packet.add 22 q2396 (Packet.add 27 q2397 (Packet.add 29 q2398 (partial_zero s))))))))))))))))) (Packet.add 10 q2399 (Packet.add 4 q2400 (Packet.add 15 q2401 (Packet.add 26 q2402 (Packet.add 10 q2403 (Packet.add 24 q2404 (Packet.add 23 q2405 (Packet.add 7 q2406 (Packet.add 9 q2407 (Packet.add 6 q2408 (Packet.add 1 q2409 (Packet.add 1 q2410 (Packet.add 12 q2411 (Packet.add 24 q2412 (Packet.add 26 q2413 (Packet.add 13 q2414 (partial_zero s)))))))))))))))))) (Packet.join (Packet.add 2 q2415 (Packet.add 19 q2416 (Packet.add 15 q2417 (Packet.add 21 q2418 (Packet.add 16 q2419 (Packet.add 3 q2420 (Packet.add 13 q2421 (Packet.add 9 q2422 (Packet.add 13 q2423 (Packet.add 10 q2424 (Packet.add 28 q2425 (Packet.add 4 q2426 (Packet.add 13 q2427 (Packet.add 19 q2428 (Packet.add 3 q2429 (Packet.add 10 q2430 (partial_zero s))))))))))))))))) (Packet.add 24 q2431 (Packet.add 4 q2432 (Packet.add 11 q2433 (Packet.add 28 q2434 (Packet.add 14 q2435 (Packet.add 16 q2436 (Packet.add 16 q2437 (Packet.add 29 p298 (partial_zero s))))))))))) (by decide +kernel)
lemma q2446 : Good s t2446 := Bundle.recover ready fiveMask_ok wiredM18R9S0 0 (by decide) t2446 p290 (by decide +kernel) (by decide +kernel)
lemma q2447 : Good s t2447 := Bundle.recover ready fiveMask_ok wiredM18R18S0 40 (by decide) t2447 q961 (by decide +kernel) (by decide +kernel)
lemma q2448 : Good s t2448 := Bundle.recover ready fiveMask_ok wiredM18R18S0 45 (by decide) t2448 q962 (by decide +kernel) (by decide +kernel)
lemma q2449 : Good s t2449 := Bundle.recover ready fiveMask_ok wiredM18R12S0 15 (by decide) t2449 q2096 (by decide +kernel) (by decide +kernel)
lemma q2450 : Good s t2450 := Bundle.recover ready fiveMask_ok wiredM18R18S0 50 (by decide) t2450 q963 (by decide +kernel) (by decide +kernel)
lemma q2451 : Good s t2451 := Bundle.recover ready fiveMask_ok wiredM18R18S0 55 (by decide) t2451 q966 (by decide +kernel) (by decide +kernel)
def cells42 : List ℕ := [rawCell2688, rawCell2689, rawCell2690, rawCell2691, rawCell2692, rawCell2693, rawCell2694, rawCell2695, rawCell2696, rawCell2697, rawCell2698, rawCell2699, rawCell2700, rawCell2701, rawCell2702, rawCell2703, rawCell2704, rawCell2705, rawCell2706, rawCell2707, rawCell2708, rawCell2709, rawCell2710, rawCell2711, rawCell2712, rawCell2713, rawCell2714, rawCell2715, rawCell2716, rawCell2717, rawCell2718, rawCell2719, rawCell2720, rawCell2721, rawCell2722, rawCell2723, rawCell2724, rawCell2725, rawCell2726, rawCell2727, rawCell2728, rawCell2729, rawCell2730, rawCell2731, rawCell2732, rawCell2733, rawCell2734, rawCell2735, rawCell2736, rawCell2737, rawCell2738, rawCell2739, rawCell2740, rawCell2741, rawCell2742, rawCell2743, rawCell2744, rawCell2745, rawCell2746, rawCell2747, rawCell2748, rawCell2749, rawCell2750, rawCell2751]
def group42 : Short.Bucket s stream stride := ⟨cells42,by decide +kernel,directPush (x:=rawCell2688) (by decide +kernel) q2390 (directPush (x:=rawCell2689) (by decide +kernel) q2391 (directPush (x:=rawCell2690) (by decide +kernel) q2392 (directPush (x:=rawCell2691) (by decide +kernel) q2393 (directPush (x:=rawCell2692) (by decide +kernel) q2394 (directPush (x:=rawCell2693) (by decide +kernel) q2395 (directPush (x:=rawCell2694) (by decide +kernel) q2396 (directPush (x:=rawCell2695) (by decide +kernel) q2397 (directPush (x:=rawCell2696) (by decide +kernel) q2398 (directPush (x:=rawCell2697) (by decide +kernel) q2399 (directPush (x:=rawCell2698) (by decide +kernel) q2400 (directPush (x:=rawCell2699) (by decide +kernel) q2401 (directPush (x:=rawCell2700) (by decide +kernel) q2402 (directPush (x:=rawCell2701) (by decide +kernel) q2403 (directPush (x:=rawCell2702) (by decide +kernel) q2404 (directPush (x:=rawCell2703) (by decide +kernel) q2405 (directPush (x:=rawCell2704) (by decide +kernel) q2406 (directPush (x:=rawCell2705) (by decide +kernel) q2407 (directPush (x:=rawCell2706) (by decide +kernel) q2408 (directPush (x:=rawCell2707) (by decide +kernel) q2409 (directPush (x:=rawCell2708) (by decide +kernel) q2410 (directPush (x:=rawCell2709) (by decide +kernel) q2411 (directPush (x:=rawCell2710) (by decide +kernel) q2412 (directPush (x:=rawCell2711) (by decide +kernel) q2413 (directPush (x:=rawCell2712) (by decide +kernel) q2414 (directPush (x:=rawCell2713) (by decide +kernel) q2415 (directPush (x:=rawCell2714) (by decide +kernel) q2416 (directPush (x:=rawCell2715) (by decide +kernel) q2417 (directPush (x:=rawCell2716) (by decide +kernel) q2418 (directPush (x:=rawCell2717) (by decide +kernel) q2419 (directPush (x:=rawCell2718) (by decide +kernel) q2420 (directPush (x:=rawCell2719) (by decide +kernel) q2421 (directPush (x:=rawCell2720) (by decide +kernel) q2422 (directPush (x:=rawCell2721) (by decide +kernel) q2423 (directPush (x:=rawCell2722) (by decide +kernel) q2424 (directPush (x:=rawCell2723) (by decide +kernel) q2425 (directPush (x:=rawCell2724) (by decide +kernel) q2426 (directPush (x:=rawCell2725) (by decide +kernel) q2427 (directPush (x:=rawCell2726) (by decide +kernel) q2428 (directPush (x:=rawCell2727) (by decide +kernel) q2429 (directPush (x:=rawCell2728) (by decide +kernel) q2430 (directPush (x:=rawCell2729) (by decide +kernel) q2431 (directPush (x:=rawCell2730) (by decide +kernel) q2432 (directPush (x:=rawCell2731) (by decide +kernel) q2433 (directPush (x:=rawCell2732) (by decide +kernel) q2434 (directPush (x:=rawCell2733) (by decide +kernel) q2435 (directPush (x:=rawCell2734) (by decide +kernel) q2436 (directPush (x:=rawCell2735) (by decide +kernel) q2437 (directPush (x:=rawCell2736) (by decide +kernel) p298 (directPush (x:=rawCell2737) (by decide +kernel) q2438 (directPush (x:=rawCell2738) (by decide +kernel) q2439 (directPush (x:=rawCell2739) (by decide +kernel) q2440 (directPush (x:=rawCell2740) (by decide +kernel) q2441 (directPush (x:=rawCell2741) (by decide +kernel) q2442 (directPush (x:=rawCell2742) (by decide +kernel) q2443 (directPush (x:=rawCell2743) (by decide +kernel) q2444 (directPush (x:=rawCell2744) (by decide +kernel) q2445 (directPush (x:=rawCell2745) (by decide +kernel) p299 (directPush (x:=rawCell2746) (by decide +kernel) q2446 (directPush (x:=rawCell2747) (by decide +kernel) q2447 (directPush (x:=rawCell2748) (by decide +kernel) q2448 (directPush (x:=rawCell2749) (by decide +kernel) q2449 (directPush (x:=rawCell2750) (by decide +kernel) q2450 (directPush (x:=rawCell2751) (by decide +kernel) q2451 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q2452 : Good s t2452 := Bundle.recover ready fiveMask_ok wiredM18R18S1 0 (by decide) t2452 q970 (by decide +kernel) (by decide +kernel)
lemma q2453 : Good s t2453 := Bundle.recover ready fiveMask_ok wiredM18R18S1 5 (by decide) t2453 p134 (by decide +kernel) (by decide +kernel)
lemma q2454 : Good s t2454 := Bundle.recover ready fiveMask_ok wiredM18R18S1 10 (by decide) t2454 p190 (by decide +kernel) (by decide +kernel)
lemma q2455 : Good s t2455 := Bundle.recover ready fiveMask_ok wiredM18R18S1 15 (by decide) t2455 p191 (by decide +kernel) (by decide +kernel)
lemma q2456 : Good s t2456 := shift hs t2456 2181038082 0x1c2c0074e50003002b720057d7000e002baf00583a0019002e5600585e00130043620031a5001a004436003202001a00492c00320400150049aa003333001a00499c0032ea0001004ef20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p300 : Good s v300 := Short.verify (d:=stride) hs stream_ok v300 [(0xf421d91b3c4aac91bc694e420b000000000000000000000000000000000000000000000000000000,group37), (0x63fd38d22b0010f0000749448c8dc9d7a04df5eb75afdc81ed0bd40c6253bd697587c72e672815ae,group38), (0xa18a01d86ef2851168fa6c0d85bf4f6bdad380d57d810dc2a23901bd02262880c97aea7cb26680f3,group39), (0x3372,group40), (0x6d5021e40000ee1200c0000000000000000000000000000000000000000000000000000000000000,group42)] (Packet.add 21 q2452 (Packet.add 11 q2453 (Packet.add 30 q2454 (Packet.add 30 q2455 (Packet.add 17 q2456 (partial_zero s)))))) (by decide +kernel)
lemma q2457 : Good s t2457 := Bundle.recover ready fiveMask_ok wiredM18R9S0 5 (by decide) t2457 p289 (by decide +kernel) (by decide +kernel)
lemma q2458 : Good s t2458 := Bundle.recover ready fiveMask_ok wiredM18R12S0 20 (by decide) t2458 q2081 (by decide +kernel) (by decide +kernel)
lemma p301 : Good s v301 := Short.verify (d:=stride) hs stream_ok v301 [(0xe2a23e803edd8aabd612956601800000000000000000000000000000000000000000000000000000,group37), (0x2f2f22b88806a1b0000f93abb171bd8782031fa943961ee399b7806202d78bcf6c1744c998ab4914,group38), (0x180ab028bd21c736ac41170a32239330b1000dadab36e94c6815b898f03641a0a126d91a8e81a3,group39), (0x2661,group40), (0x36e03a00000790a72c00000000000000000000000000000000000000000000000000000000000000,group42)] (Packet.add 27 q2457 (Packet.add 4 q2458 (Packet.add 14 q2452 (Packet.add 24 q2453 (Packet.add 16 q2454 (Packet.add 13 q2455 (Packet.add 29 q2456 (Packet.add 18 p300 (partial_zero s))))))))) (by decide +kernel)
lemma q2459 : Good s t2459 := Bundle.recover ready fiveMask_ok wiredM18R6S0 0 (by decide) t2459 p290 (by decide +kernel) (by decide +kernel)
lemma q2460 : Good s t2460 := Bundle.recover ready fiveMask_ok wiredM18R18S1 20 (by decide) t2460 q459 (by decide +kernel) (by decide +kernel)
lemma q2461 : Good s t2461 := shift hs t2461 2148564993 0x17b60074e50003002bce0057d7000e00287900583a0019002bec00585e00130044910031a5001a00453b003202001a004a6800320400150045a8003333001a00458b0032ea0001004aad0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2462 : Good s t2462 := shift hs t2462 2148565024 0x17ee0074e50003002bfb0057d7000e002bf100583a001900287900585e00130044760031a5001a004aa3003202001a00453b0032040015004ad5003333001a0045a80032ea000100458b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2463 : Good s t2463 := shift hs t2463 2148564992 0x128f0074e50008001bc80057d700050016de0057fa001c0017ee00583a00090017b600585e001200248800323f001500273f003192000a002e98003290000f002be10031f40018002bfb003202000d002bce003204001a002b850032a9000700285600321e00050028480032480002002bf100333300160028790032ea000d002bec0033b6000d004ef90016ab00180044760012d8001700449100130d000f004aa30017b8000900453b0013d10013004a680017f600130045330017f4001b0040810013bb001300452c0018260014004ad500235e00050045a8001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2464 : Good s t2464 := shift hs t2464 2148564992 0x16cf00587b0010001bc80057d7000a0016de0057fa00180017ee00583a00170017b600585e000a001d3e00349f000700248800323f0012002afd0031ac001d002b210031a8000300273f00319200120027b00031cd00090027a60031ba0012002e550031a60018002b9b0031a5000d002bfd0031db0019002bc50031f90002002e98003290001e002be10031f4000f002bfb0032020016002bce0032040010002b850032a9000300285600321e000d0028480032480018002bf100333300080028790032ea000d002bec0033b6001d004ef90016ab0006004a0b00127c0003004a3a0012fc00060044760012d8001200449100130d0017004a5e001a5b000900452b0015e2001b004a0d001a89000200453b0013d10002004a680017f6000b0045330017f400010040810013bb000300452c001826000b004ad500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2465 : Good s t2465 := shift hs t2465 2148566016 0x16de0074e50003002be10057d7000e00285600583a001900284800585e00130049a00031a5001a00453f003202001a0045040032040015004533003333001a0040810032ea000100452c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2466 : Good s t2466 := shift hs t2466 2148564992 0x128f0074e50002001bbd0057e4001c001bc80057d700040016de0057fa001b0017ee00583a00160017b600585e000d001d3e00349f001500248800323f000a002afd0031ac000a00273f0031920015002e550031a60018002bfd0031db0005002bc50031f90002002e980032900013002be10031f40009002bfb0032020018002bce0032040011002b850032a9001400285600321e0002002848003248000c002bf100333300060028790032ea000b002bec0033b6000b004ef90016ab00070049a00016fc0018004a5e001a5b001b00452b0015e20013004a0d001a89001400453f00139a00180045040013970011004aa30017b8000e00453b0013d1000b004a680017f6000b0045330017f4001c0040810013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2467 : Good s t2467 := shift hs t2467 3223322624 0x21100074e50003002e7c0057d7000e002ec900583a0019002eb200585e0013004cbc0031a5001a0047c0003202001a00480b0032040015004e3e003333001a0048b90032ea0001004d7e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p302 : Good s v302 := Short.verify (d:=stride) hs stream_ok v302 [(0xba36a851c601e6e6bf95d15207800000000000000000000000000000000000000000000000000000,group37), (0x1de94edd90261b0001140aeee486ea2df85ea1a4ad04671f071bc17ccf9d0afc43276e8771ec825,group38), (0x464a06df79c702a1473d6c9acb9eb7b34b4580061a95d076ade8d37b75323cc162a66c668dac026c,group39), (0x2187,group40), (0x48a5c580000268d52c00000000000000000000000000000000000000000000000000000000000000,group42)] (Packet.add 9 q2459 (Packet.add 22 q2460 (Packet.add 5 q2461 (Packet.add 12 q2462 (Packet.add 25 q2463 (Packet.add 21 q2464 (Packet.add 30 q2465 (Packet.add 19 q2466 (Packet.add 28 q2458 (Packet.add 25 q2452 (Packet.add 5 q2453 (Packet.add 8 q2454 (Packet.add 30 q2455 (Packet.add 2 p300 (Packet.add 2 p301 (Packet.add 22 q2467 (partial_zero s))))))))))))))))) (by decide +kernel)
lemma q2468 : Good s t2468 := Bundle.recover ready fiveMask_ok wiredM18R6S0 5 (by decide) t2468 p289 (by decide +kernel) (by decide +kernel)
lemma q2469 : Good s t2469 := Bundle.recover ready fiveMask_ok wiredM18R12S0 25 (by decide) t2469 q2073 (by decide +kernel) (by decide +kernel)
lemma q2470 : Good s t2470 := Bundle.recover ready fiveMask_ok wiredM18R18S1 25 (by decide) t2470 q959 (by decide +kernel) (by decide +kernel)
lemma q2471 : Good s t2471 := Bundle.recover ready fiveMask_ok wiredM18R18S1 30 (by decide) t2471 q960 (by decide +kernel) (by decide +kernel)
lemma p303 : Good s v303 := Short.verify (d:=stride) hs stream_ok v303 [(0x35f59a353b10088e434e912c00000000000000000000000000000000000000000000000000000000,group37), (0x861455851a053a2000166d0538ee370a76e9d421495690737cf3947e73876525e6937ca17032779c,group38), (0xb2000f04d12da85cac37d4ee1c4daeb226e0019073286403e929e1947800cc08e26af1f59c08020,group39), (0x1730,group40), (0x8bb76a0000028d32c000000000000000000000000000000000000000000000000000000000000000,group42)] (Packet.join (Packet.add 6 q2468 (Packet.add 25 q2469 (Packet.add 30 q2460 (Packet.add 17 q2470 (Packet.add 16 q2471 (Packet.add 16 q2461 (Packet.add 3 q2462 (Packet.add 2 q2463 (Packet.add 29 q2464 (Packet.add 2 q2465 (Packet.add 7 q2466 (Packet.add 27 q2458 (Packet.add 22 q2452 (Packet.add 24 q2453 (Packet.add 21 q2454 (Packet.add 14 q2455 (partial_zero s))))))))))))))))) (Packet.add 2 p300 (Packet.add 28 p301 (Packet.add 10 q2467 (Packet.add 24 p302 (partial_zero s)))))) (by decide +kernel)
lemma q2472 : Good s t2472 := Quick.move hs ready readyGate3 t2472 p290 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2473 : Good s t2473 := shift hs t2473 2148533248 0x12270074e50002001be10057e4001c0016de0057d70004001ba20057fa001b0017c300583a001600178600585e000d001cb300349f001500245d00323f000a002ad90031ac000a002ae80031920015002b9b0031a60018002c000031db0005002c030031f90002002be10032900013002b850031f4000900285600320200180028480032040011002e900032a90014002be600321e0002002bdc003248000c002beb003333000600287e0032ea000b002bb40033b6000b0048d30016ab0007004f740016fc0018004a5b001a5b001b0044ed0015e20013004a40001a89001400454600139a001800455b00139700110045330017b8000e0040810013d1000b00452c0017f6000b004a840017f4001c00458d0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2474 : Good s t2474 := shift hs t2474 34359738403 0x1cdb0074e50003002b190057d7000e002eeb00583a0019002e8400585e00130042710031a5001a00487f003202001a0047f40032040015004f6d003333001a004f4e0032ea0001004f4f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2475 : Good s t2475 := shift hs t2475 34359738434 0x1cbc0074e50003002b1b0057d7000e002e8700583a0019002eeb00585e00130042090031a5001a004870003202001a00487f0032040015004f90003333001a004f6d0032ea0001004f4e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2476 : Good s t2476 := shift hs t2476 34359738465 0x1cd90074e50003002b0c0057d7000e002e9600583a0019002e8700585e001300422e0031a5001a00485a003202001a0048700032040015004f53003333001a004f900032ea0001004f6d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2477 : Good s t2477 := shift hs t2477 34359738496 0x21320074e50003002ddd0057d7000e00307300583a0019002e9600585e001300471e0031a5001a004d6e003202001a00485a00320400150054d4003333001a004f530032ea0001004f900033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2478 : Good s t2478 := shift hs t2478 34359738464 0x17870074e50008001ad50057d70005001b300057fa001c00213200583a0009001cd900585e0012002fac00323f0015002959003192000a002dc7003290000f002acb0031f40018002ddd003202000d002b0c003204001a002df90032a90007002e0300321e0005002b4000324800020030730033330016002e960032ea000d002e870033b6000d0047210016ab001800471e0012d8001700422e00130d000f004d6e0017b8000900485a0013d100130048700017f60013004d8d0017f4001b0047fa0013bb001300487300182600140054d400235e0005004f53001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2479 : Good s t2479 := shift hs t2479 34359738464 0x195900587b0010001ad50057d7000a001b300057fa001800213200583a0017001cd900585e000a00260c00349f0007002fac00323f00120028de0031ac001d0029a70031a800030029590031920012002d230031cd00090029fb0031ba0012002acf0031a60018002a630031a5000d002db70031db0019002ac40031f90002002dc7003290001e002acb0031f4000f002ddd0032020016002b0c0032040010002df90032a90003002e0300321e000d002b4000324800180030730033330008002e960032ea000d002e870033b6001d0047210016ab000600472000127c00030042370012fc000600471e0012d8001200422e00130d0017004d50001a5b00090047f50015e2001b004821001a89000200485a0013d100020048700017f6000b004d8d0017f400010047fa0013bb0003004873001826000b0054d400235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2480 : Good s t2480 := shift hs t2480 34359739426 0x172c0074e500030027470057d7000e002b2200583a0019002b6a00585e001300420f0031a5001a0042aa003202001a0042a20032040015004873003333001a0048200032ea00010048540033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2481 : Good s t2481 := shift hs t2481 34359739457 0x16d00074e500030027380057d7000e002b4000583a0019002b2200585e00130042620031a5001a0042a5003202001a0042aa00320400150047fa003333001a0048730032ea00010048200033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2482 : Good s t2482 := shift hs t2482 34359739488 0x1b300074e50003002acb0057d7000e002e0300583a0019002b4000585e00130046f80031a5001a0047aa003202001a0042a50032040015004d8d003333001a0047fa0032ea00010048730033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2483 : Good s t2483 := shift hs t2483 34359739456 0x12680074e5000800167a0057d70005001b430057fa001c001b3000583a00090016d000585e0012002d0600323f00150029ce003192000a002aba003290000f002ae90031f40018002acb003202000d002738003204001a002e260032a90007002df900321e0005002b390032480002002e030033330016002b400032ea000d002b220033b6000d0041750016ab00180046f80012d8001700426200130d000f0047aa0017b800090042a50013d100130042aa0017f60013004d860017f4001b0048080013bb001300483d0018260014004d8d00235e00050047fa001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2484 : Good s t2484 := shift hs t2484 34359739456 0x153e00587b001000167a0057d7000a001b430057fa0018001b3000583a00170016d000585e000a00204e00349f0007002d0600323f001200250f0031ac001d0025b90031a800030029ce00319200120029590031cd00090026140031ba001200261e0031a60018002a760031a5000d002a630031db00190027080031f90002002aba003290001e002ae90031f4000f002acb00320200160027380032040010002e260032a90003002df900321e000d002b390032480018002e030033330008002b400032ea000d002b220033b6001d0041750016ab00060041cc00127c0003003d3f0012fc00060046f80012d8001200426200130d001700471e001a5b000900422e0015e2001b004209001a8900020042a50013d100020042aa0017f6000b004d860017f400010048080013bb000300483d001826000b004d8d00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2485 : Good s t2485 := shift hs t2485 34359740449 0x173d0074e500030027510057d7000e002b3900583a0019002b2f00585e001300420e0031a5001a0042ce003202001a0042ae0032040015004808003333001a00483d0032ea00010047f80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2486 : Good s t2486 := shift hs t2486 34359740480 0x1b430074e50003002ae90057d7000e002df900583a0019002b3900585e00130047360031a5001a00479f003202001a0042ce0032040015004d86003333001a0048080032ea000100483d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2487 : Good s t2487 := shift hs t2487 34359740448 0x122c0074e500080016730057d70005001b840057fa001c001b4300583a000900173d00585e0012002d5d00323f0015002a1d003192000a002afc003290000f002b320031f40018002ae9003202000d002751003204001a002e2e0032a90007002e2600321e0005002b680032480002002df90033330016002b390032ea000d002b2f0033b6000d00418a0016ab00180047360012d8001700420e00130d000f00479f0017b800090042ce0013d100130042ae0017f60013004d410017f4001b0047e90013bb00130048190018260014004d8600235e0005004808001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2488 : Good s t2488 := shift hs t2488 34359740448 0x14f400587b00100016730057d7000a001b840057fa0018001b4300583a001700173d00585e000a00208400349f0007002d5d00323f001200252d0031ac001d0026150031a80003002a1d00319200120029ce0031cd00090026e40031ba00120026ad0031a60018002a810031a5000d002a760031db00190027120031f90002002afc003290001e002b320031f4000f002ae900320200160027510032040010002e2e0032a90003002e2600321e000d002b680032480018002df90033330008002b390032ea000d002b2f0033b6001d00418a0016ab000600419400127c0003003d370012fc00060047360012d8001200420e00130d00170046f8001a5b00090042620015e2001b00420f001a8900020042ce0013d100020042ae0017f6000b004d410017f400010047e90013bb0003004819001826000b004d8600235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2489 : Good s t2489 := shift hs t2489 34359741472 0x1b840074e50003002b320057d7000e002e2600583a0019002b6800585e00130047660031a5001a0047ab003202001a0042890032040015004d41003333001a0047e90032ea00010048190033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2490 : Good s t2490 := shift hs t2490 34359741440 0x16450074e50008001b020057d7000500207c0057fa001c001b8400583a0009001b8100585e0012002d4a00323f0015002d55003192000a002e24003290000f002e290031f40018002b32003202000d002b5e003204001a0030340032a90007002e2e00321e0005002e300032480002002e260033330016002b680032ea000d002e280033b6000d0046a90016ab00180047660012d8001700475100130d000f0047ab0017b800090042890013d100130047e00017f60013004d820017f4001b0047fe0013bb0013004d6b0018260014004d4100235e00050047e9001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2491 : Good s t2491 := shift hs t2491 34359741440 0x198500587b0010001b020057d7000a00207c0057fa0018001b8400583a0017001b8100585e000a0020e300349f0007002d4a00323f00120028d10031ac001d0029d00031a80003002d550031920012002a1d0031cd0009002a250031ba0012002aa10031a60018002dd20031a5000d002a810031db0019002ad50031f90002002e24003290001e002e290031f4000f002b320032020016002b5e00320400100030340032a90003002e2e00321e000d002e300032480018002e260033330008002b680032ea000d002e280033b6001d0046a90016ab00060041a400127c00030041ac0012fc00060047660012d8001200475100130d0017004736001a5b000900420e0015e2001b004765001a8900020042890013d100020047e00017f6000b004d820017f400010047fe0013bb0003004d6b001826000b004d4100235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2492 : Good s t2492 := shift hs t2492 34359742464 0x207c0074e50003002e290057d7000e002e2e00583a0019002e3000585e0013004c5a0031a5001a004796003202001a0047b80032040015004d82003333001a0047fe0032ea0001004d6b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2493 : Good s t2493 := shift hs t2493 34359741440 0x16450074e50002001aba0057e4001c001b020057d7000400207c0057fa001b001b8400583a0016001b8100585e000d0020e300349f0015002d4a00323f000a0028d10031ac000a002d550031920015002aa10031a60018002a810031db0005002ad50031f90002002e240032900013002e290031f40009002b320032020018002b5e00320400110030340032a90014002e2e00321e0002002e30003248000c002e260033330006002b680032ea000b002e280033b6000b0046a90016ab0007004c5a0016fc0018004736001a5b001b00420e0015e20013004765001a89001400479600139a00180047b800139700110047ab0017b8000e0042890013d1000b0047e00017f6000b004d820017f4001c0047fe0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2494 : Good s t2494 := Bundle.recover ready fiveMask_ok wiredM18R6S0 10 (by decide) t2494 q529 (by decide +kernel) (by decide +kernel)
lemma q2495 : Good s t2495 := Bundle.recover ready fiveMask_ok wiredM18R6S0 15 (by decide) t2495 q841 (by decide +kernel) (by decide +kernel)
lemma q2496 : Good s t2496 := shift hs t2496 34359771170 0x179b0074e50003002b1f0057d7000e002b1b00583a0019002b1900585e0013003d360031a5001a0047e7003202001a00481d0032040015004870003333001a00487f0032ea00010047f40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2497 : Good s t2497 := shift hs t2497 34359771201 0x16e40074e50003002ab80057d7000e002b0c00583a0019002b1b00585e0013003d3f0031a5001a00480c003202001a0047e7003204001500485a003333001a0048700032ea000100487f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2498 : Good s t2498 := shift hs t2498 34359771232 0x1ad50074e50003002dc70057d7000e002ddd00583a0019002b0c00585e00130041cc0031a5001a004d40003202001a00480c0032040015004d6e003333001a00485a0032ea00010048700033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2499 : Good s t2499 := shift hs t2499 34359771200 0x12360074e50008001b1a0057d7000500167a0057fa001c001ad500583a00090016e400585e0012002cc200323f00150025b9003192000a002dde003290000f002aba0031f40018002dc7003202000d002ab8003204001a002ae90032a90007002acb00321e00050027380032480002002ddd0033330016002b0c0032ea000d002b1b0033b6000d00470a0016ab00180041cc0012d80017003d3f00130d000f004d400017b8000900480c0013d100130047e70017f600130047aa0017f4001b0042a50013bb00130042aa0018260014004d6e00235e000500485a001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2500 : Good s t2500 := shift hs t2500 34359771200 0x14d700587b0010001b1a0057d7000a00167a0057fa0018001ad500583a00170016e400585e000a00201500349f0007002cc200323f00120025320031ac001d0029440031a800030025b900319200120029a70031cd00090026270031ba0012002a4c0031a6001800261e0031a5000d002acf0031db00190027000031f90002002dde003290001e002aba0031f4000f002dc70032020016002ab80032040010002ae90032a90003002acb00321e000d0027380032480018002ddd0033330008002b0c0032ea000d002b1b0033b6001d00470a0016ab000600472600127c00030042070012fc00060041cc0012d80012003d3f00130d0017004720001a5b00090042370015e2001b004242001a89000200480c0013d100020047e70017f6000b0047aa0017f400010042a50013bb00030042aa001826000b004d6e00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2501 : Good s t2501 := shift hs t2501 34359772162 0x168c0074e50003002af60057d7000e00274700583a0019002ae300585e00130041f70031a5001a00425c003202001a0047ca00320400150042aa003333001a0042a20032ea00010047e80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2502 : Good s t2502 := shift hs t2502 34359772193 0x12c50074e500030027480057d7000e00273800583a001900274700585e0013003d370031a5001a0042b5003202001a00425c00320400150042a5003333001a0042aa0032ea00010042a20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2503 : Good s t2503 := shift hs t2503 34359772192 0xe9d0074e5000800161e0057d700050016730057fa001c00167a00583a00090012c500585e00120029ec00323f0015002615003192000a002b11003290000f002afc0031f40018002aba003202000d002748003204001a002b320032a90007002ae900321e00050027510032480002002acb00333300160027380032ea000d0027470033b6000d0041840016ab00180041940012d80017003d3700130d000f0047840017b800090042b50013d1001300425c0017f6001300479f0017f4001b0042ce0013bb00130042ae00182600140047aa00235e00050042a5001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2504 : Good s t2504 := shift hs t2504 34359772192 0x111200587b001000161e0057d7000a0016730057fa001800167a00583a00170012c500585e000a001b1c00349f00070029ec00323f00120020700031ac001d0026020031a8000300261500319200120025b90031cd00090021ac0031ba00120026870031a600180026ad0031a5000d00261e0031db00190022850031f90002002b11003290001e002afc0031f4000f002aba00320200160027480032040010002b320032a90003002ae900321e000d0027510032480018002acb00333300080027380032ea000d0027470033b6001d0041840016ab000600418900127c0003003d080012fc00060041940012d80012003d3700130d00170041cc001a5b0009003d3f0015e2001b003d36001a8900020042b50013d1000200425c0017f6000b00479f0017f400010042ce0013bb00030042ae001826000b0047aa00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2505 : Good s t2505 := shift hs t2505 34359773185 0x16a20074e50003002b330057d7000e00275100583a0019002b2700585e00130041ac0031a5001a0042cf003202001a0047ac00320400150042ce003333001a0042ae0032ea00010047b60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2506 : Good s t2506 := shift hs t2506 34359773216 0x16730074e50003002afc0057d7000e002ae900583a001900275100585e00130041a40031a5001a004758003202001a0042cf003204001500479f003333001a0042ce0032ea00010042ae0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2507 : Good s t2507 := shift hs t2507 34359773184 0x11c50074e50008001afd0057d70005001b020057fa001c00167300583a00090016a200585e0012002a2000323f00150029d0003192000a002e23003290000f002e240031f40018002afc003202000d002b33003204001a002e290032a90007002b3200321e0005002b5e0032480002002ae900333300160027510032ea000d002b270033b6000d0046ac0016ab00180041a40012d800170041ac00130d000f0047580017b800090042cf0013d100130047ac0017f600130047ab0017f4001b0042890013bb00130047e0001826001400479f00235e00050042ce001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2508 : Good s t2508 := shift hs t2508 34359773184 0x14df00587b0010001afd0057d7000a001b020057fa001800167300583a00170016a200585e000a001b9400349f0007002a2000323f00120025360031ac001d0029bf0031a800030029d000319200120026150031cd00090026240031ba0012002aa20031a60018002aa10031a5000d0026ad0031db00190026ff0031f90002002e23003290001e002e240031f4000f002afc0032020016002b330032040010002e290032a90003002b3200321e000d002b5e0032480018002ae900333300080027510032ea000d002b270033b6001d0046ac0016ab00060041a800127c00030041cd0012fc00060041a40012d800120041ac00130d0017004194001a5b0009003d370015e2001b0041f7001a8900020042cf0013d100020047ac0017f6000b0047ab0017f400010042890013bb00030047e0001826000b00479f00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2509 : Good s t2509 := shift hs t2509 34359774208 0x1b020074e50003002e240057d7000e002b3200583a0019002b5e00585e00130046be0031a5001a0047c7003202001a0047a000320400150047ab003333001a0042890032ea00010047e00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2510 : Good s t2510 := shift hs t2510 34359773184 0x11c50074e500020015c90057e4001c001afd0057d70004001b020057fa001b00167300583a00160016a200585e000d001b9400349f0015002a2000323f000a0025360031ac000a0029d00031920015002aa20031a600180026ad0031db00050026ff0031f90002002e230032900013002e240031f40009002afc0032020018002b330032040011002e290032a90014002b3200321e0002002b5e003248000c002ae900333300060027510032ea000b002b270033b6000b0046ac0016ab00070046be0016fc0018004194001a5b001b003d370015e200130041f7001a8900140047c700139a00180047a000139700110047580017b8000e0042cf0013d1000b0047ac0017f6000b0047ab0017f4001c0042890013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2511 : Good s t2511 := Bundle.recover ready fiveMask_ok wiredM18R6S0 20 (by decide) t2511 q541 (by decide +kernel) (by decide +kernel)
def cells43 : List ℕ := [rawCell2752, rawCell2753, rawCell2754, rawCell2755, rawCell2756, rawCell2757, rawCell2758, rawCell2759, rawCell2760, rawCell2761, rawCell2762, rawCell2763, rawCell2764, rawCell2765, rawCell2766, rawCell2767, rawCell2768, rawCell2769, rawCell2770, rawCell2771, rawCell2772, rawCell2773, rawCell2774, rawCell2775, rawCell2776, rawCell2777, rawCell2778, rawCell2779, rawCell2780, rawCell2781, rawCell2782, rawCell2783, rawCell2784, rawCell2785, rawCell2786, rawCell2787, rawCell2788, rawCell2789, rawCell2790, rawCell2791, rawCell2792, rawCell2793, rawCell2794, rawCell2795, rawCell2796, rawCell2797, rawCell2798, rawCell2799, rawCell2800, rawCell2801, rawCell2802, rawCell2803, rawCell2804, rawCell2805, rawCell2806, rawCell2807, rawCell2808, rawCell2809, rawCell2810, rawCell2811, rawCell2812, rawCell2813, rawCell2814, rawCell2815]
def group43 : Short.Bucket s stream stride := ⟨cells43,by decide +kernel,directPush (x:=rawCell2752) (by decide +kernel) q2452 (directPush (x:=rawCell2753) (by decide +kernel) q2453 (directPush (x:=rawCell2754) (by decide +kernel) q2454 (directPush (x:=rawCell2755) (by decide +kernel) q2455 (directPush (x:=rawCell2756) (by decide +kernel) q2456 (directPush (x:=rawCell2757) (by decide +kernel) p300 (directPush (x:=rawCell2758) (by decide +kernel) q2457 (directPush (x:=rawCell2759) (by decide +kernel) q2458 (directPush (x:=rawCell2760) (by decide +kernel) p301 (directPush (x:=rawCell2761) (by decide +kernel) q2459 (directPush (x:=rawCell2762) (by decide +kernel) q2460 (directPush (x:=rawCell2763) (by decide +kernel) q2461 (directPush (x:=rawCell2764) (by decide +kernel) q2462 (directPush (x:=rawCell2765) (by decide +kernel) q2463 (directPush (x:=rawCell2766) (by decide +kernel) q2464 (directPush (x:=rawCell2767) (by decide +kernel) q2465 (directPush (x:=rawCell2768) (by decide +kernel) q2466 (directPush (x:=rawCell2769) (by decide +kernel) q2467 (directPush (x:=rawCell2770) (by decide +kernel) p302 (directPush (x:=rawCell2771) (by decide +kernel) q2468 (directPush (x:=rawCell2772) (by decide +kernel) q2469 (directPush (x:=rawCell2773) (by decide +kernel) q2470 (directPush (x:=rawCell2774) (by decide +kernel) q2471 (directPush (x:=rawCell2775) (by decide +kernel) p303 (directPush (x:=rawCell2776) (by decide +kernel) q2472 (directPush (x:=rawCell2777) (by decide +kernel) q2473 (directPush (x:=rawCell2778) (by decide +kernel) q2474 (directPush (x:=rawCell2779) (by decide +kernel) q2475 (directPush (x:=rawCell2780) (by decide +kernel) q2476 (directPush (x:=rawCell2781) (by decide +kernel) q2477 (directPush (x:=rawCell2782) (by decide +kernel) q2478 (directPush (x:=rawCell2783) (by decide +kernel) q2479 (directPush (x:=rawCell2784) (by decide +kernel) q2480 (directPush (x:=rawCell2785) (by decide +kernel) q2481 (directPush (x:=rawCell2786) (by decide +kernel) q2482 (directPush (x:=rawCell2787) (by decide +kernel) q2483 (directPush (x:=rawCell2788) (by decide +kernel) q2484 (directPush (x:=rawCell2789) (by decide +kernel) q2485 (directPush (x:=rawCell2790) (by decide +kernel) q2486 (directPush (x:=rawCell2791) (by decide +kernel) q2487 (directPush (x:=rawCell2792) (by decide +kernel) q2488 (directPush (x:=rawCell2793) (by decide +kernel) q2489 (directPush (x:=rawCell2794) (by decide +kernel) q2490 (directPush (x:=rawCell2795) (by decide +kernel) q2491 (directPush (x:=rawCell2796) (by decide +kernel) q2492 (directPush (x:=rawCell2797) (by decide +kernel) q2493 (directPush (x:=rawCell2798) (by decide +kernel) q2494 (directPush (x:=rawCell2799) (by decide +kernel) q2495 (directPush (x:=rawCell2800) (by decide +kernel) q2496 (directPush (x:=rawCell2801) (by decide +kernel) q2497 (directPush (x:=rawCell2802) (by decide +kernel) q2498 (directPush (x:=rawCell2803) (by decide +kernel) q2499 (directPush (x:=rawCell2804) (by decide +kernel) q2500 (directPush (x:=rawCell2805) (by decide +kernel) q2501 (directPush (x:=rawCell2806) (by decide +kernel) q2502 (directPush (x:=rawCell2807) (by decide +kernel) q2503 (directPush (x:=rawCell2808) (by decide +kernel) q2504 (directPush (x:=rawCell2809) (by decide +kernel) q2505 (directPush (x:=rawCell2810) (by decide +kernel) q2506 (directPush (x:=rawCell2811) (by decide +kernel) q2507 (directPush (x:=rawCell2812) (by decide +kernel) q2508 (directPush (x:=rawCell2813) (by decide +kernel) q2509 (directPush (x:=rawCell2814) (by decide +kernel) q2510 (directPush (x:=rawCell2815) (by decide +kernel) q2511 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q2512 : Good s t2512 := Bundle.recover ready fiveMask_ok wiredM18R6S0 25 (by decide) t2512 q844 (by decide +kernel) (by decide +kernel)
lemma q2513 : Good s t2513 := Bundle.recover ready fiveMask_ok wiredM18R6S0 30 (by decide) t2513 q845 (by decide +kernel) (by decide +kernel)
lemma q2514 : Good s t2514 := shift hs t2514 34359803937 0x16c50074e50003002afb0057d7000e002ab800583a0019002b1f00585e0013003d080031a5001a0047de003202001a004802003204001500480c003333001a0047e70032ea000100481d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2515 : Good s t2515 := shift hs t2515 34359803968 0x1b1a0074e50003002dde0057d7000e002dc700583a0019002ab800585e00130041890031a5001a004d69003202001a0047de0032040015004d40003333001a00480c0032ea00010047e70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2516 : Good s t2516 := shift hs t2516 34359803936 0x12310074e50008001b540057d7000500161e0057fa001c001b1a00583a00090016c500585e0012002d0700323f0015002602003192000a002e1a003290000f002b110031f40018002dde003202000d002afb003204001a002afc0032a90007002aba00321e00050027480032480002002dc70033330016002ab80032ea000d002b1f0033b6000d0046dd0016ab00180041890012d80017003d0800130d000f004d690017b800090047de0013d100130048020017f600130047840017f4001b0042b50013bb001300425c0018260014004d4000235e000500480c001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2517 : Good s t2517 := shift hs t2517 34359803936 0x14e000587b0010001b540057d7000a00161e0057fa0018001b1a00583a00170016c500585e000a001fec00349f0007002d0700323f00120025390031ac001d0029ae0031a8000300260200319200120029440031cd00090026260031ba0012002aa50031a600180026870031a5000d002a4c0031db00190026db0031f90002002e1a003290001e002b110031f4000f002dde0032020016002afb0032040010002afc0032a90003002aba00321e000d0027480032480018002dc70033330008002ab80032ea000d002b1f0033b6001d0046dd0016ab000600472f00127c00030042040012fc00060041890012d80012003d0800130d0017004726001a5b00090042070015e2001b004203001a8900020047de0013d100020048020017f6000b0047840017f400010042b50013bb000300425c001826000b004d4000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2518 : Good s t2518 := shift hs t2518 34359804929 0x16bd0074e50003002b020057d7000e00274800583a0019002af600585e00130041cd0031a5001a004296003202001a00478d00320400150042b5003333001a00425c0032ea00010047ca0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2519 : Good s t2519 := shift hs t2519 34359804960 0x161e0074e50003002b110057d7000e002aba00583a001900274800585e00130041a80031a5001a00476c003202001a0042960032040015004784003333001a0042b50032ea000100425c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2520 : Good s t2520 := shift hs t2520 34359804928 0x11ed0074e50008001ba50057d70005001afd0057fa001c00161e00583a00090016bd00585e00120029f200323f00150029bf003192000a002e17003290000f002e230031f40018002b11003202000d002b02003204001a002e240032a90007002afc00321e0005002b330032480002002aba00333300160027480032ea000d002af60033b6000d0046970016ab00180041a80012d800170041cd00130d000f00476c0017b800090042960013d1001300478d0017f600130047580017f4001b0042cf0013bb00130047ac001826001400478400235e00050042b5001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2521 : Good s t2521 := shift hs t2521 34359804928 0x152900587b0010001ba50057d7000a001afd0057fa001800161e00583a00170016bd00585e000a001bec00349f00070029f200323f001200254d0031ac001d0029ea0031a800030029bf00319200120026020031cd00090025f80031ba0012002b080031a60018002aa20031a5000d0026870031db00190026e20031f90002002e17003290001e002e230031f4000f002b110032020016002b020032040010002e240032a90003002afc00321e000d002b330032480018002aba00333300080027480032ea000d002af60033b6001d0046970016ab000600417e00127c00030041c20012fc00060041a80012d800120041cd00130d0017004189001a5b0009003d080015e2001b0041a5001a8900020042960013d1000200478d0017f6000b0047580017f400010042cf0013bb00030047ac001826000b00478400235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2522 : Good s t2522 := shift hs t2522 34359805952 0x1afd0074e50003002e230057d7000e002afc00583a0019002b3300585e00130046b90031a5001a0047ae003202001a0047970032040015004758003333001a0042cf0032ea00010047ac0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2523 : Good s t2523 := shift hs t2523 34359804928 0x11ed0074e500020015b80057e4001c001ba50057d70004001afd0057fa001b00161e00583a00160016bd00585e000d001bec00349f00150029f200323f000a00254d0031ac000a0029bf0031920015002b080031a600180026870031db00050026e20031f90002002e170032900013002e230031f40009002b110032020018002b020032040011002e240032a90014002afc00321e0002002b33003248000c002aba00333300060027480032ea000b002af60033b6000b0046970016ab00070046b90016fc0018004189001a5b001b003d080015e200130041a5001a8900140047ae00139a0018004797001397001100476c0017b8000e0042960013d1000b00478d0017f6000b0047580017f4001c0042cf0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2524 : Good s t2524 := Bundle.recover ready fiveMask_ok wiredM18R9S0 10 (by decide) t2524 q541 (by decide +kernel) (by decide +kernel)
lemma q2525 : Good s t2525 := Bundle.recover ready fiveMask_ok wiredM18R6S0 35 (by decide) t2525 q549 (by decide +kernel) (by decide +kernel)
lemma q2526 : Good s t2526 := Bundle.recover ready fiveMask_ok wiredM18R6S0 40 (by decide) t2526 q848 (by decide +kernel) (by decide +kernel)
lemma q2527 : Good s t2527 := shift hs t2527 34359836673 0x1b090074e50003002e350057d7000e002afb00583a0019002e0000585e00130041c20031a5001a0047fb003202001a004d5500320400150047de003333001a0048020032ea0001004d5e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2528 : Good s t2528 := shift hs t2528 34359836704 0x1b540074e50003002e1a0057d7000e002dde00583a0019002afb00585e001300417e0031a5001a004d4f003202001a0047fb0032040015004d69003333001a0047de0032ea00010048020033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2529 : Good s t2529 := shift hs t2529 34359836672 0x16160074e500080020050057d70005001ba50057fa001c001b5400583a0009001b0900585e0012002d2b00323f00150029ea003192000a00301b003290000f002e170031f40018002e1a003202000d002e35003204001a002e230032a90007002b1100321e0005002b020032480002002dde0033330016002afb0032ea000d002e000033b6000d004c620016ab001800417e0012d800170041c200130d000f004d4f0017b800090047fb0013d10013004d550017f6001300476c0017f4001b0042960013bb001300478d0018260014004d6900235e00050047de001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2530 : Good s t2530 := shift hs t2530 34359836672 0x19c800587b00100020050057d7000a001ba50057fa0018001b5400583a0017001b0900585e000a00208d00349f0007002d2b00323f00120029520031ac001d002d1d0031a800030029ea00319200120029ae0031cd00090029c40031ba0012002dcd0031a60018002b080031a5000d002aa50031db0019002ac10031f9000200301b003290001e002e170031f4000f002e1a0032020016002e350032040010002e230032a90003002b1100321e000d002b020032480018002dde0033330008002afb0032ea000d002e000033b6001d004c620016ab00060046fa00127c00030047850012fc000600417e0012d800120041c200130d001700472f001a5b00090042040015e2001b0046f9001a8900020047fb0013d10002004d550017f6000b00476c0017f400010042960013bb000300478d001826000b004d6900235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
