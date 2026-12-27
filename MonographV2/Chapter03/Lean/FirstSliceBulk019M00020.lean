module
public import FirstSliceBulk019M00019
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
def rawCell2980 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1066)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2675 : ℕ := Short.expand stream stride rawCell2980
def rawCell2981 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1072)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2676 : ℕ := Short.expand stream stride rawCell2981
def rawCell2982 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1075)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2677 : ℕ := Short.expand stream stride rawCell2982
def rawCell2983 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1067)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2678 : ℕ := Short.expand stream stride rawCell2983
def rawCell2984 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1068)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2679 : ℕ := Short.expand stream stride rawCell2984
def rawCell2985 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1076)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2680 : ℕ := Short.expand stream stride rawCell2985
def rawCell2986 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1077)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2681 : ℕ := Short.expand stream stride rawCell2986
def rawCell2987 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1080)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2682 : ℕ := Short.expand stream stride rawCell2987
def rawCell2988 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1081)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2683 : ℕ := Short.expand stream stride rawCell2988
def rawCell2989 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1084)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2684 : ℕ := Short.expand stream stride rawCell2989
def rawCell2990 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1085)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2685 : ℕ := Short.expand stream stride rawCell2990
def rawCell2991 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1088)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2686 : ℕ := Short.expand stream stride rawCell2991
def rawCell2992 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1091)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2687 : ℕ := Short.expand stream stride rawCell2992
def rawCell2993 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1092)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2688 : ℕ := Short.expand stream stride rawCell2993
def rawCell2994 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1093)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2689 : ℕ := Short.expand stream stride rawCell2994
def rawCell2995 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1094)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2690 : ℕ := Short.expand stream stride rawCell2995
def rawCell2996 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1095)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2691 : ℕ := Short.expand stream stride rawCell2996
def rawCell2997 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1099)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2692 : ℕ := Short.expand stream stride rawCell2997
def rawCell2998 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1100)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2693 : ℕ := Short.expand stream stride rawCell2998
def rawCell2999 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1535)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2694 : ℕ := Short.expand stream stride rawCell2999
def rawCell3000 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1104)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2695 : ℕ := Short.expand stream stride rawCell3000
def rawCell3001 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1105)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2696 : ℕ := Short.expand stream stride rawCell3001
def rawCell3002 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1546)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2697 : ℕ := Short.expand stream stride rawCell3002
def rawCell3003 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1549)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2698 : ℕ := Short.expand stream stride rawCell3003
def rawCell3004 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1553)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2699 : ℕ := Short.expand stream stride rawCell3004
def rawCell3005 : ℕ := by
  run_tac
    let w := short (thin 10 0x118a51b3e14e71d2b212884e1af5d45f6ba0646aa13ed68295a09f0341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2700 : ℕ := Short.expand stream stride rawCell3005
def rawCell3006 : ℕ := by
  run_tac
    let w := short (thin 10 0x9825194594e7922b2e3a54da235d4636ba8bed6a1ced6827da0852b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2701 : ℕ := Short.expand stream stride rawCell3006
def rawCell3007 : ℕ := by
  run_tac
    let w := short (thin 10 0x144a51b6294e0ce432f2454e1835d03335a8c6d6a7cad6839da084fb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2702 : ℕ := Short.expand stream stride rawCell3007
def rawCell3008 : ℕ := by
  run_tac
    let w := short (thin 28 0x1299503ff29492e5e2894a92609649ba55667ca535514f20c2b0d8a534a2cad3699476b828a56a5083390b3c914d71d29b09fae21835bb446af06669318dace2fb5982b35b92dd67185ad0f95a2873b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2703 : ℕ := Short.expand stream stride rawCell3008
def rawCell3009 : ℕ := by
  run_tac
    let w := short (thin 40 0x7539603ff2a892e5c2894b726095409081d374a94de95da1c28733e548c7504d139521d92b0352535a2cac9461426aa2bc41853db14ab1459506d3286d70534ad4ac06720879229ae3a57613f53434ea36a1d4d0c1ac9a235b827b498aed77141a8a31b5145f6ab05668325ba8e30b559f2b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2704 : ℕ := Short.expand stream stride rawCell3009
def rawCell3010 : ℕ := by
  run_tac
    let w := short (thin 10 0x7a65195914e2b52b2d8c54e1d75d368eba8a6d6b25baea30b5082f341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2705 : ℕ := Short.expand stream stride rawCell3010
def rawCell3011 : ℕ := by
  run_tac
    let w := short (thin 10 0x92e5190614e6b82b256a54e1735d44deba6d1d6a0acd6a4b750c616a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2706 : ℕ := Short.expand stream stride rawCell3011
def rawCell3012 : ℕ := by
  run_tac
    let w := short (thin 28 0xe095037f294f9e5e125ca91e99641de554bb50546194f8c02b0418534ac8ad14aa076d328ae8e509ae0ab15a94d6c629b08dae21735bc3aeaf89bd52da3ace29b59830b5b8f6d6614cd50159a2c96ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2707 : ℕ := Short.expand stream stride rawCell3012
def rawCell3013 : ℕ := by
  run_tac
    let w := short (thin 40 0x65996037f2a8f9e5c125cb71e9954c3251c3bca94e095da282865da84a67ca4d559521942b0c425346a4ac9329428c32bd18053c830ab159150295406da6535d1cac35c1482b529ad8c57611b533366a3673d4d0b9aca1d75bc306a9688d770d7a89b47514536ab0616831eda8c299a582b341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2708 : ℕ := Short.expand stream stride rawCell3013
def rawCell3014 : ℕ := by
  run_tac
    let w := short (thin 10 0xf9e51c6014e6d32b2e8e54c375ad4a6eba906d6a0c2d6a3db50853341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2709 : ℕ := Short.expand stream stride rawCell3014
def rawCell3015 : ℕ := by
  run_tac
    let w := short (thin 35 0x1c12886ce5e0dfca43e79764972d87a656b0c9550ef295382528bb50a8ca1581a928a4ca50a30ca9c6014920c2b0564544a550a369942747298d70518ad4a5b6314b846d4e1bad621835db446b386bd6929bae241b58c4deae6d1d5714daac185ae47b6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2710 : ℕ := Short.expand stream stride rawCell3015
def rawCell3016 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1600)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2711 : ℕ := Short.expand stream stride rawCell3016
def rawCell3017 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2712 : ℕ := Short.expand stream stride rawCell3017
def rawCell3018 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1608)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2713 : ℕ := Short.expand stream stride rawCell3018
def rawCell3019 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1613)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2714 : ℕ := Short.expand stream stride rawCell3019
def rawCell3020 : ℕ := by
  run_tac
    let w := short (thin 10 0x7ca51b9b14e28b2b2cf854d9cf5d461eba06a6ab18daea2fb50832341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2715 : ℕ := Short.expand stream stride rawCell3020
def rawCell3021 : ℕ := by
  run_tac
    let w := short (thin 10 0x7fe51b5514e6c52b251654d9b35d02bb5a8c3d6a0ccd6a31b50c5f6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2716 : ℕ := Short.expand stream stride rawCell3021
def rawCell3022 : ℕ := by
  run_tac
    let w := short (thin 28 0xed95085b2946fe5e0ffca91f296421c5568a0a514020f8c32b0d54535cd8ad46014720c28a564509b14ab14594d67c29a02cd619b35bb39eaf057693187acc1a9a9c4debb6d1d6714dad0199a2c636a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2717 : ℕ := Short.expand stream stride rawCell3022
def rawCell3023 : ℕ := by
  run_tac
    let w := short (thin 40 0x73196085b2a86fe5c0ffcb71f2954b4651c438a952a15d3db40745054a870a4d111526782b0328534764ac93014228043d18653daa8ab39b1508c0286418534ac8ac36294828b29acf8574059a34476a3867d4ccd9ac99cf5bc34ea96a1d770fba8a30f5103534b89bd42da3a8e29b55833341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2718 : ℕ := Short.expand stream stride rawCell3023
def rawCell3024 : ℕ := by
  run_tac
    let w := short (thin 10 0x6fe51c6194e20c2b256454e3e75d49b6ba90ad6b137ae9b4750c536a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2719 : ℕ := Short.expand stream stride rawCell3024
def rawCell3025 : ℕ := by
  run_tac
    let w := short (thin 35 0x1db2887c25e216ca41bf9763ff2d87ca56ad195510e2954a852a8a0aab3c1581d928a4c0508a0109c619496aa2b0e6c546300aa1061422b2298d8a518a2ca5b3e14b01668f1f3ae21a75db50eb387dd6926dae242b5882bb4e8c3d560d4d2e26f5e368ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2720 : ℕ := Short.expand stream stride rawCell3025
def rawCell3026 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1634)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2721 : ℕ := Short.expand stream stride rawCell3026
def rawCell3027 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1635)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2722 : ℕ := Short.expand stream stride rawCell3027
def rawCell3028 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2102)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2723 : ℕ := Short.expand stream stride rawCell3028
def rawCell3029 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2107)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2724 : ℕ := Short.expand stream stride rawCell3029
def rawCell3030 : ℕ := by
  run_tac
    let w := short (thin 10 0x10b65194020e6aa2b2e6c54e36f5d06fb5a0e86aa0aed6a30f50835341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2725 : ℕ := Short.expand stream stride rawCell3030
def rawCell3031 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2124)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2726 : ℕ := Short.expand stream stride rawCell3031
def rawCell3032 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2125)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2727 : ℕ := Short.expand stream stride rawCell3032
def rawCell3033 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2126)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2728 : ℕ := Short.expand stream stride rawCell3033
def rawCell3034 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2127)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2729 : ℕ := Short.expand stream stride rawCell3034
def rawCell3035 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2132)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2730 : ℕ := Short.expand stream stride rawCell3035
def rawCell3036 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2731 : ℕ := Short.expand stream stride rawCell3036
def rawCell3037 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2146)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2732 : ℕ := Short.expand stream stride rawCell3037
def rawCell3038 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2150)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2733 : ℕ := Short.expand stream stride rawCell3038
def rawCell3039 : ℕ := by
  run_tac
    let w := short (thin 10 0x8925193014e28c2b2e3454e2075d350eba87dd6b15daea28350816b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2734 : ℕ := Short.expand stream stride rawCell3039
def rawCell3040 : ℕ := by
  run_tac
    let w := short (thin 10 0x8fe518ec94e68b2b251854e14b5d434eba6a1d6a09ed6a2bb50c506a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2735 : ℕ := Short.expand stream stride rawCell3040
def rawCell3041 : ℕ := by
  run_tac
    let w := short (thin 28 0x1069503e12946ce5e11fca922496411e556704a533c14f1942b03b2534980ad3109471a928a4ca509a2cab14614d71a29b58fae214b5bc40eaf869d52d43ace1f759c306bb688d670d7ad013da2c576a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2736 : ℕ := Short.expand stream stride rawCell3041
def rawCell3042 : ℕ := by
  run_tac
    let w := short (thin 40 0x7449603e12a86ce5c11fcb7224954ece51c23ca91aba1da5428738254a6f4a4d581525f52b0cee535b68acb9c9426782bc32853c764ab130150621286352534994ac34594828c29ae34576b1f53427ea3855d4d0a5aca2075b815b4989ed7609ad09a875143eeab860d42d11a8e1af55827b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2737 : ℕ := Short.expand stream stride rawCell3042
def rawCell3043 : ℕ := by
  run_tac
    let w := short (thin 10 0x6ce518ca14e1a92b24ca54eb135d3366ba673d6b0c1ae9a2350c35ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2738 : ℕ := Short.expand stream stride rawCell3043
def rawCell3044 : ℕ := by
  run_tac
    let w := short (thin 35 0x20d2893165e0f84a41b397647f2d889256bb395508f2946ae82a704aaafa9586da28ae725099e0a98ca1491d92b04c0545884aa0d4942265298d16518a30a5b8d14bac7d4f589ae00adadc4f6b304d6a8cd9ae19cf58c34eae6a1d570fbaae1835e3446a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2739 : ℕ := Short.expand stream stride rawCell3044
def rawCell3045 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2167)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2740 : ℕ := Short.expand stream stride rawCell3045
def rawCell3046 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2172)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2741 : ℕ := Short.expand stream stride rawCell3046
def rawCell3047 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2178)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2742 : ℕ := Short.expand stream stride rawCell3047
def rawCell3048 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2182)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2743 : ℕ := Short.expand stream stride rawCell3048
def rawCell3049 : ℕ := by
  run_tac
    let w := short (thin 10 0x7c251b3c14e1d92b24c054e11b5d4476ba867d6b0d3ae9a8750c3eea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2744 : ℕ := Short.expand stream stride rawCell3049
def rawCell3050 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2189)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2745 : ℕ := Short.expand stream stride rawCell3050
def rawCell3051 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2194)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2746 : ℕ := Short.expand stream stride rawCell3051
def rawCell3052 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2198)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2747 : ℕ := Short.expand stream stride rawCell3052
def rawCell3053 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2203)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2748 : ℕ := Short.expand stream stride rawCell3053
def rawCell3054 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2207)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2749 : ℕ := Short.expand stream stride rawCell3054
def rawCell3055 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2210)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2750 : ℕ := Short.expand stream stride rawCell3055
def rawCell3056 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2214)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2751 : ℕ := Short.expand stream stride rawCell3056
def rawCell3057 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2219)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2752 : ℕ := Short.expand stream stride rawCell3057
def rawCell3058 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2223)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2753 : ℕ := Short.expand stream stride rawCell3058
def rawCell3059 : ℕ := by
  run_tac
    let w := short (thin 10 0x131651afa94e6da2b2e7254c045ad427eba855d6a056d6a27b50826b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2754 : ℕ := Short.expand stream stride rawCell3059
def rawCell3060 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2229)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2755 : ℕ := Short.expand stream stride rawCell3060
def rawCell3061 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2234)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2756 : ℕ := Short.expand stream stride rawCell3061
def rawCell3062 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2239)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2757 : ℕ := Short.expand stream stride rawCell3062
def rawCell3063 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2244)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2758 : ℕ := Short.expand stream stride rawCell3063
def rawCell3064 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2249)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2759 : ℕ := Short.expand stream stride rawCell3064
def rawCell3065 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2253)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2760 : ℕ := Short.expand stream stride rawCell3065
def rawCell3066 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2256)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2761 : ℕ := Short.expand stream stride rawCell3066
def rawCell3067 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2258)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2762 : ℕ := Short.expand stream stride rawCell3067
def rawCell3068 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2265)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2763 : ℕ := Short.expand stream stride rawCell3068
def rawCell3069 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2262)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2764 : ℕ := Short.expand stream stride rawCell3069
def rawCell3070 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2271)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2765 : ℕ := Short.expand stream stride rawCell3070
def rawCell3071 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2276)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2766 : ℕ := Short.expand stream stride rawCell3071
def rawCell3072 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2280)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2767 : ℕ := Short.expand stream stride rawCell3072
def rawCell3073 : ℕ := by
  run_tac
    let w := short (thin 10 0x1c7651d1114ea272b272684e7735d5176ba1956aa38ad68725a0a35341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2768 : ℕ := Short.expand stream stride rawCell3073
def rawCell3074 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d4e51d0e14e31d43344e54e70f5d0d1b5aa2ed6a8d2d68715a08e4b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2769 : ℕ := Short.expand stream stride rawCell3074
def rawCell3075 : ℕ := by
  run_tac
    let w := short (thin 28 0x3fd950e632959665e3a9ca971d96408e856065051eda0fa282b1438536888ad176a0799f28b556508c750b51394d39341a270d6270f5bcee6af1a369345dacc655a98c035b9fbd6635cd511a5a28e2b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2770 : ℕ := Short.expand stream stride rawCell3075
def rawCell3076 : ℕ := by
  run_tac
    let w := short (thin 40 0x7d02a0e632a99665c3a9cb771d954dc881c11d09517a1da7040703284a02504d31a12a542b13825366f4acd581423db43d45053e870ab5111502ed40733e536aacac18ea08a2729a7268744e1a34ec6a39cbd4d387aca7735b8bc3499fed76302d0a8bb510cab4b1806833f7a8c6b9a5a34b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2771 : ℕ := Short.expand stream stride rawCell3076
def rawCell3077 : ℕ := by
  run_tac
    let w := short (thin 10 0x196651d1414e99f2b355654c3e5ad4f86baa03d6a300d6a7ef508d7341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2772 : ℕ := Short.expand stream stride rawCell3077
def rawCell3078 : ℕ := by
  run_tac
    let w := short (thin 35 0x7fb289d125e398ca4659976ea72d9c7656b7221504741545e82a0650ad2a1589bd28b560508f6d09d14149a1c2b1444544bb50a4cf942aab29863a81a89ca59c9a0b13868e1f2d605e1adcff6b31816a93e1ae280f588d1b4ea2ed5632ad2c601ae4fdea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2773 : ℕ := Short.expand stream stride rawCell3078
def rawCell3079 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2298)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2774 : ℕ := Short.expand stream stride rawCell3079
def rawCell3080 : ℕ := by
  run_tac
    let w := short (thin 10 0x21da518cf20e1e8432b3e84c29dad09bb5a4676aa966d691c1a0c50341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2775 : ℕ := Short.expand stream stride rawCell3080
def rawCell3081 : ℕ := by
  run_tac
    let w := short (thin 10 0x151651c1a14e2114323d084e3a35d08eb5a1376aa9fed692cda0a38341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2776 : ℕ := Short.expand stream stride rawCell3081
def rawCell3082 : ℕ := by
  run_tac
    let w := short (thin 10 0x245e518e020e61a43242284c1e5ad22cb5a11d6ab172d693fda0a59b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2777 : ℕ := Short.expand stream stride rawCell3082
def rawCell3083 : ℕ := by
  run_tac
    let w := short (thin 28 0x2c49509f729532e5e48bca95459654ca5563a8a50c820f7ab2b03808360d0ad0b1a0718840b0445098690b108a0d1e841a092d601e5abc746af45969223ad4c4dda9a2e35b1876a62d0d522e5a2a7fb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2778 : ℕ := Short.expand stream stride rawCell3083
def rawCell3084 : ℕ := by
  run_tac
    let w := short (thin 40 0x4fc9609f72a932e5c48bcb75459549a281e994a947315d9252871d45489a904cb01527a72b0e385346890cbfd94219043cf5653c7010b41a150163406310836088ac30d20821141a3d0874125a30463438ecd4c0f2d4a3a35ba143490c76b619cd08475a109bb4b45c68230ed0c5a1a5c5cb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2779 : ℕ := Short.expand stream stride rawCell3084
def rawCell3085 : ℕ := by
  run_tac
    let w := short (thin 10 0x141251bcd94e8222b22ba84c2edad4a0eba0f46aa30ed685a1a0a1ab41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2780 : ℕ := Short.expand stream stride rawCell3085
def rawCell3086 : ℕ := by
  run_tac
    let w := short (thin 10 0x132e51bd594e18843304454c169ad074b5a941d6a8b8d6861da08b4341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2781 : ℕ := Short.expand stream stride rawCell3086
def rawCell3087 : ℕ := by
  run_tac
    let w := short (thin 28 0x276950965295eba5e265ca9504964c6655491d051afa0f34c430f56535e6cad39120716340a2908086210b41114d15d41a07ed60169ab85db4f0e9693283acc3d1a9a2f35b1696a68aad51171a28c3b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2782 : ℕ := Short.expand stream stride rawCell3087
def rawCell3088 : ℕ := by
  run_tac
    let w := short (thin 40 0x4a19609652a9eba5c265cb750495405481d8cca93d415d89c28648e84a3a8a4ca19526fa2b018e835c70acb9814235f43c69883deacab3cd9507224062c68345210c0c420882229a2ba8740fda344e6a38dfd4c0b4d482edab83cb498e8d7614ed0a5075107a34b45e6822d2d0d155a5a2e341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2783 : ℕ := Short.expand stream stride rawCell3088
def rawCell3089 : ℕ := by
  run_tac
    let w := short (thin 10 0x1eba519a620e16343229084d339ad0c535a1d86aa8bcd685a5a0a2ab41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2784 : ℕ := Short.expand stream stride rawCell3089
def rawCell3090 : ℕ := by
  run_tac
    let w := short (thin 35 0x4ed28908a5e2594a47ae9769972d941256815215633294f5052891d0ab7d15871c28ae60508d7d099a62097ab2b0f36545c890a0b1a0214841831081a088a58aea0b03f68e99cd601e5adc746b30a76a8314d60761a8874b4e941d561e8d2d179ae0b4b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2785 : ℕ := Short.expand stream stride rawCell3090
def rawCell3091 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2358)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2786 : ℕ := Short.expand stream stride rawCell3091
def rawCell3092 : ℕ := by
  run_tac
    let w := short (thin 10 0x13625191ca0e8342b233c84e37f5d0aeb5a46e6aa23ad684dda0a33b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2787 : ℕ := Short.expand stream stride rawCell3092
def rawCell3093 : ℕ := by
  run_tac
    let w := short (thin 10 0x13ee518c820e1c043306854e2735d21b35a15d6aa8b2d68475a089bb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2788 : ℕ := Short.expand stream stride rawCell3093
def rawCell3094 : ℕ := by
  run_tac
    let w := short (thin 28 0x28c9510fd2952ca5e27dca94d8964c3c556270a538220f35f4303208348e50d1a62077ab28af365087010b41a14d19e41a6fed622735bc6feaf4366922bad4d1b9a9874b5b941d661e8d51165a288eb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2789 : ℕ := Short.expand stream stride rawCell3094
def rawCell3095 : ℕ := by
  run_tac
    let w := short (thin 40 0x4d09610fd2a92ca5c27dcb74d895544c51d878a945595d30e40713854a494a4c6b952164430df4535e9cacbd694270443c6be83c6410b11ca1034c406f56535e6cac0e020883429a33c874dfda304534308e68d139aca37f5b8463498ecd76110d08575a123734b0e9683283a8c3d1a5a2cb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2790 : ℕ := Short.expand stream stride rawCell3095
def rawCell3096 : ℕ := by
  run_tac
    let w := short (thin 10 0x12ca519afa0e7ab2b2f3654c465ad0d5b5a1d16aa1d2d6a5075087a341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2791 : ℕ := Short.expand stream stride rawCell3096
def rawCell3097 : ℕ := by
  run_tac
    let w := short (thin 35 0x5192891f65e43f4a44b29769f72d936256d1315561e29515652a270aa8b22187a728af5a509c11099afa09190430472844d310a3d594279b29838081a0d0a58cf20b37f68e232d60231adc766b30886a8356d60745a8a1b34e15d6968dcd2c3a5ae4a0ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2792 : ℕ := Short.expand stream stride rawCell3097
def rawCell3098 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2366)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2793 : ℕ := Short.expand stream stride rawCell3098
def rawCell3099 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2367)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2794 : ℕ := Short.expand stream stride rawCell3099
def rawCell3100 : ℕ := by
  run_tac
    let w := short (thin 10 0x21fa51b8220e19043247284c435ad285b5a5196aa86cd68575a0a37341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2795 : ℕ := Short.expand stream stride rawCell3100
def rawCell3101 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2381)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2796 : ℕ := Short.expand stream stride rawCell3101
def rawCell3102 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2383)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2797 : ℕ := Short.expand stream stride rawCell3102
def rawCell3103 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2385)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2798 : ℕ := Short.expand stream stride rawCell3103
def rawCell3104 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2386)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2799 : ℕ := Short.expand stream stride rawCell3104
def rawCell3105 : ℕ := by
  run_tac
    let w := short (thin 10 0x134651bd694e7fb2b23a284c25dad4766ba0886aa18ed68339a09e7b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2800 : ℕ := Short.expand stream stride rawCell3105
def rawCell3106 : ℕ := by
  run_tac
    let w := short (thin 10 0x150a51bd394e1a2432ff654c181ad04635a8ecd6a850d6831da0867341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2801 : ℕ := Short.expand stream stride rawCell3106
def rawCell3107 : ℕ := by
  run_tac
    let w := short (thin 28 0x2629508fb29508a5e2a14a94d1964b22555ea0a50b220f6fa2b0f4e535eb4ad063a0771c28ae605086890b3fd94d1d141a6d8d60181ab84bb4f08c6931d9acc221a983cb5b8e8d6614ed510a1a2863b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2802 : ℕ := Short.expand stream stride rawCell3107
def rawCell3108 : ℕ := by
  run_tac
    let w := short (thin 40 0x4889608fb2a908a5c2a14b74d195423e81d644a911a21d8ab286f5054a398a4c5b1521034301f88346bd0c902a0216443cdf453de9cab3d69500c7406e38535cc0ac0d12087fb29a3a2874db1a3024b4305868c0c0d4825dab9ea3490a86b67f2d0a3b35104434b0796831d1a8c29da5a14341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2803 : ℕ := Short.expand stream stride rawCell3108
def rawCell3109 : ℕ := by
  run_tac
    let w := short (thin 10 0x108a51b7d14e71c2b2e6054ce9dad44e6ba8dfd6a0f2d6a3a350853b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2804 : ℕ := Short.expand stream stride rawCell3109
def rawCell3110 : ℕ := by
  run_tac
    let w := short (thin 35 0x4c528a2525e23eca4422976a852d93465688fa15591294468829ea0aa881a181af40a40a80859109b7d1497a72b0f5a54431d0a38e142730298344819feca58e8a0b36c68e74ed60f51ad8543533f96a9139ae237f5884634e8ecd56110d2c1e5ae4746a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2805 : ℕ := Short.expand stream stride rawCell3110
def rawCell3111 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2404)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2806 : ℕ := Short.expand stream stride rawCell3111
def rawCell3112 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2408)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2807 : ℕ := Short.expand stream stride rawCell3112
def rawCell3113 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 962)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2808 : ℕ := Short.expand stream stride rawCell3113
def rawCell3114 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 963)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2809 : ℕ := Short.expand stream stride rawCell3114
def rawCell3115 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 964)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2810 : ℕ := Short.expand stream stride rawCell3115
def rawCell3116 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 967)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2811 : ℕ := Short.expand stream stride rawCell3116
def rawCell3117 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 968)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2812 : ℕ := Short.expand stream stride rawCell3117
def rawCell3118 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 969)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2813 : ℕ := Short.expand stream stride rawCell3118
def rawCell3119 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 972)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2814 : ℕ := Short.expand stream stride rawCell3119
def rawCell3120 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 973)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2815 : ℕ := Short.expand stream stride rawCell3120
def rawCell3121 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 977)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2816 : ℕ := Short.expand stream stride rawCell3121
def rawCell3122 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 978)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2817 : ℕ := Short.expand stream stride rawCell3122
def rawCell3123 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 264)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2818 : ℕ := Short.expand stream stride rawCell3123
def wireM20R24S0 : ℕ × ℕ := by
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
    let x ← collect [1066, 1072, 1075, 1067, 1068, 1076, 1077, 1080, 1081, 1084, 1085, 1088]
    let y ← collect [2980, 2981, 2982, 2983, 2984, 2985, 2986, 2987, 2988, 2989, 2990, 2991]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM20R24S0 : Bundle.Follows s 1099511627776 wireM20R24S0.1 wireM20R24S0.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

def wireM20R24S1 : ℕ × ℕ := by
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
    let x ← collect [1091, 1092, 1093, 1094, 1095, 1099, 1100, 1535, 1104, 1105, 1546, 1549]
    let y ← collect [2992, 2993, 2994, 2995, 2996, 2997, 2998, 2999, 3000, 3001, 3002, 3003]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM20R24S1 : Bundle.Follows s 1099511627776 wireM20R24S1.1 wireM20R24S1.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

def wireM20R24S2 : ℕ × ℕ := by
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
    let x ← collect [1553, 1600, 1601, 1608, 1613, 1634, 1635, 2102, 2107, 2124, 2125, 2126]
    let y ← collect [3004, 3016, 3017, 3018, 3019, 3026, 3027, 3028, 3029, 3031, 3032, 3033]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM20R24S2 : Bundle.Follows s 1099511627776 wireM20R24S2.1 wireM20R24S2.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

def wireM20R24S3 : ℕ × ℕ := by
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
    let x ← collect [2127, 2132, 2141, 2146, 2150, 2167, 2172, 2178, 2182, 2189, 2194, 2198]
    let y ← collect [3034, 3035, 3036, 3037, 3038, 3045, 3046, 3047, 3048, 3050, 3051, 3052]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM20R24S3 : Bundle.Follows s 1099511627776 wireM20R24S3.1 wireM20R24S3.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

def wireM20R24S4 : ℕ × ℕ := by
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
    let x ← collect [2203, 2207, 2210, 2214, 2219, 2223, 2229, 2234, 2239, 2244, 2249, 2253]
    let y ← collect [3053, 3054, 3055, 3056, 3057, 3058, 3060, 3061, 3062, 3063, 3064, 3065]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM20R24S4 : Bundle.Follows s 1099511627776 wireM20R24S4.1 wireM20R24S4.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

def wireM20R24S5 : ℕ × ℕ := by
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
    let x ← collect [2256, 2258, 2265, 2262, 2271, 2276, 2280, 2298, 2358, 2366, 2367, 2381]
    let y ← collect [3066, 3067, 3068, 3069, 3070, 3071, 3072, 3079, 3091, 3098, 3099, 3101]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM20R24S5 : Bundle.Follows s 1099511627776 wireM20R24S5.1 wireM20R24S5.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

def wireM20R24S6 : ℕ × ℕ := by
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
    let x ← collect [2383, 2385, 2386, 2404, 2408, 962, 963, 964, 967, 968, 969, 972]
    let y ← collect [3102, 3103, 3104, 3111, 3112, 3113, 3114, 3115, 3116, 3117, 3118, 3119]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM20R24S6 : Bundle.Follows s 1099511627776 wireM20R24S6.1 wireM20R24S6.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

def wireM20R24S7 : ℕ × ℕ := by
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
    let x ← collect [973, 977, 978, 264]
    let y ← collect [3120, 3121, 3122, 3123]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM20R24S7 : Bundle.Follows s 1099511627776 wireM20R24S7.1 wireM20R24S7.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

lemma q2675 : Good s t2675 := Bundle.recover ready fiveMask_ok wiredM20R24S0 0 (by decide) t2675 q940 (by decide +kernel) (by decide +kernel)
lemma q2676 : Good s t2676 := Bundle.recover ready fiveMask_ok wiredM20R24S0 5 (by decide) t2676 p127 (by decide +kernel) (by decide +kernel)
lemma q2677 : Good s t2677 := Bundle.recover ready fiveMask_ok wiredM20R24S0 10 (by decide) t2677 q947 (by decide +kernel) (by decide +kernel)
lemma q2678 : Good s t2678 := Bundle.recover ready fiveMask_ok wiredM20R24S0 15 (by decide) t2678 q941 (by decide +kernel) (by decide +kernel)
lemma q2679 : Good s t2679 := Bundle.recover ready fiveMask_ok wiredM20R24S0 20 (by decide) t2679 p126 (by decide +kernel) (by decide +kernel)
lemma q2680 : Good s t2680 := Bundle.recover ready fiveMask_ok wiredM20R24S0 25 (by decide) t2680 q948 (by decide +kernel) (by decide +kernel)
lemma q2681 : Good s t2681 := Bundle.recover ready fiveMask_ok wiredM20R24S0 30 (by decide) t2681 p128 (by decide +kernel) (by decide +kernel)
lemma q2682 : Good s t2682 := Bundle.recover ready fiveMask_ok wiredM20R24S0 35 (by decide) t2682 q951 (by decide +kernel) (by decide +kernel)
lemma q2683 : Good s t2683 := Bundle.recover ready fiveMask_ok wiredM20R24S0 40 (by decide) t2683 p129 (by decide +kernel) (by decide +kernel)
lemma q2684 : Good s t2684 := Bundle.recover ready fiveMask_ok wiredM20R24S0 45 (by decide) t2684 q954 (by decide +kernel) (by decide +kernel)
lemma q2685 : Good s t2685 := Bundle.recover ready fiveMask_ok wiredM20R24S0 50 (by decide) t2685 p130 (by decide +kernel) (by decide +kernel)
lemma q2686 : Good s t2686 := Bundle.recover ready fiveMask_ok wiredM20R24S0 55 (by decide) t2686 p131 (by decide +kernel) (by decide +kernel)
lemma q2687 : Good s t2687 := Bundle.recover ready fiveMask_ok wiredM20R24S1 0 (by decide) t2687 q959 (by decide +kernel) (by decide +kernel)
lemma q2688 : Good s t2688 := Bundle.recover ready fiveMask_ok wiredM20R24S1 5 (by decide) t2688 q960 (by decide +kernel) (by decide +kernel)
lemma q2689 : Good s t2689 := Bundle.recover ready fiveMask_ok wiredM20R24S1 10 (by decide) t2689 q961 (by decide +kernel) (by decide +kernel)
lemma q2690 : Good s t2690 := Bundle.recover ready fiveMask_ok wiredM20R24S1 15 (by decide) t2690 q962 (by decide +kernel) (by decide +kernel)
lemma q2691 : Good s t2691 := Bundle.recover ready fiveMask_ok wiredM20R24S1 20 (by decide) t2691 q963 (by decide +kernel) (by decide +kernel)
lemma q2692 : Good s t2692 := Bundle.recover ready fiveMask_ok wiredM20R24S1 25 (by decide) t2692 q966 (by decide +kernel) (by decide +kernel)
lemma q2693 : Good s t2693 := Bundle.recover ready fiveMask_ok wiredM20R24S1 30 (by decide) t2693 p133 (by decide +kernel) (by decide +kernel)
lemma q2694 : Good s t2694 := Bundle.recover ready fiveMask_ok wiredM20R24S1 35 (by decide) t2694 p189 (by decide +kernel) (by decide +kernel)
lemma q2695 : Good s t2695 := Bundle.recover ready fiveMask_ok wiredM20R24S1 40 (by decide) t2695 q970 (by decide +kernel) (by decide +kernel)
lemma q2696 : Good s t2696 := Bundle.recover ready fiveMask_ok wiredM20R24S1 45 (by decide) t2696 p134 (by decide +kernel) (by decide +kernel)
lemma q2697 : Good s t2697 := Bundle.recover ready fiveMask_ok wiredM20R24S1 50 (by decide) t2697 p190 (by decide +kernel) (by decide +kernel)
lemma q2698 : Good s t2698 := Bundle.recover ready fiveMask_ok wiredM20R24S1 55 (by decide) t2698 p191 (by decide +kernel) (by decide +kernel)
lemma q2699 : Good s t2699 := Bundle.recover ready fiveMask_ok wiredM20R24S2 0 (by decide) t2699 p192 (by decide +kernel) (by decide +kernel)
lemma q2700 : Good s t2700 := shift hs t2700 1100618924034 0xf2e0074e50003001c130057d7000e001cb400583a00190020f600585e00130033990031a5001a0033ec003202001a00365d0032040015003698003333001a00369e0032ea00010039d90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2701 : Good s t2701 := shift hs t2701 1100618924065 0xd2c0074e500030018220057d7000e001d2900583a0019001cb400585e00130031b60031a5001a0033f4003202001a0033ec00320400150036e0003333001a0036980032ea000100369e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2702 : Good s t2702 := shift hs t2702 1100618924096 0xfde0074e50003001c5c0057d7000e00213000583a0019001d2900585e001300338e0031a5001a00365f003202001a0033f400320400150039de003333001a0036e00032ea00010036980033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cells46 : List ℕ := [rawCell2944, rawCell2945, rawCell2946, rawCell2947, rawCell2948, rawCell2949, rawCell2950, rawCell2951, rawCell2952, rawCell2953, rawCell2954, rawCell2955, rawCell2956, rawCell2957, rawCell2958, rawCell2959, rawCell2960, rawCell2961, rawCell2962, rawCell2963, rawCell2964, rawCell2965, rawCell2966, rawCell2967, rawCell2968, rawCell2969, rawCell2970, rawCell2971, rawCell2972, rawCell2973, rawCell2974, rawCell2975, rawCell2976, rawCell2977, rawCell2978, rawCell2979, rawCell2980, rawCell2981, rawCell2982, rawCell2983, rawCell2984, rawCell2985, rawCell2986, rawCell2987, rawCell2988, rawCell2989, rawCell2990, rawCell2991, rawCell2992, rawCell2993, rawCell2994, rawCell2995, rawCell2996, rawCell2997, rawCell2998, rawCell2999, rawCell3000, rawCell3001, rawCell3002, rawCell3003, rawCell3004, rawCell3005, rawCell3006, rawCell3007]
def group46 : Short.Bucket s stream stride := ⟨cells46,by decide +kernel,directPush (x:=rawCell2944) (by decide +kernel) q2639 (directPush (x:=rawCell2945) (by decide +kernel) q2640 (directPush (x:=rawCell2946) (by decide +kernel) q2641 (directPush (x:=rawCell2947) (by decide +kernel) q2642 (directPush (x:=rawCell2948) (by decide +kernel) q2643 (directPush (x:=rawCell2949) (by decide +kernel) q2644 (directPush (x:=rawCell2950) (by decide +kernel) q2645 (directPush (x:=rawCell2951) (by decide +kernel) q2646 (directPush (x:=rawCell2952) (by decide +kernel) q2647 (directPush (x:=rawCell2953) (by decide +kernel) q2648 (directPush (x:=rawCell2954) (by decide +kernel) q2649 (directPush (x:=rawCell2955) (by decide +kernel) q2650 (directPush (x:=rawCell2956) (by decide +kernel) q2651 (directPush (x:=rawCell2957) (by decide +kernel) q2652 (directPush (x:=rawCell2958) (by decide +kernel) q2653 (directPush (x:=rawCell2959) (by decide +kernel) q2654 (directPush (x:=rawCell2960) (by decide +kernel) q2655 (directPush (x:=rawCell2961) (by decide +kernel) q2656 (directPush (x:=rawCell2962) (by decide +kernel) q2657 (directPush (x:=rawCell2963) (by decide +kernel) q2658 (directPush (x:=rawCell2964) (by decide +kernel) q2659 (directPush (x:=rawCell2965) (by decide +kernel) q2660 (directPush (x:=rawCell2966) (by decide +kernel) q2661 (directPush (x:=rawCell2967) (by decide +kernel) q2662 (directPush (x:=rawCell2968) (by decide +kernel) q2663 (directPush (x:=rawCell2969) (by decide +kernel) q2664 (directPush (x:=rawCell2970) (by decide +kernel) q2665 (directPush (x:=rawCell2971) (by decide +kernel) q2666 (directPush (x:=rawCell2972) (by decide +kernel) q2667 (directPush (x:=rawCell2973) (by decide +kernel) q2668 (directPush (x:=rawCell2974) (by decide +kernel) q2669 (directPush (x:=rawCell2975) (by decide +kernel) q2670 (directPush (x:=rawCell2976) (by decide +kernel) q2671 (directPush (x:=rawCell2977) (by decide +kernel) q2672 (directPush (x:=rawCell2978) (by decide +kernel) q2673 (directPush (x:=rawCell2979) (by decide +kernel) q2674 (directPush (x:=rawCell2980) (by decide +kernel) q2675 (directPush (x:=rawCell2981) (by decide +kernel) q2676 (directPush (x:=rawCell2982) (by decide +kernel) q2677 (directPush (x:=rawCell2983) (by decide +kernel) q2678 (directPush (x:=rawCell2984) (by decide +kernel) q2679 (directPush (x:=rawCell2985) (by decide +kernel) q2680 (directPush (x:=rawCell2986) (by decide +kernel) q2681 (directPush (x:=rawCell2987) (by decide +kernel) q2682 (directPush (x:=rawCell2988) (by decide +kernel) q2683 (directPush (x:=rawCell2989) (by decide +kernel) q2684 (directPush (x:=rawCell2990) (by decide +kernel) q2685 (directPush (x:=rawCell2991) (by decide +kernel) q2686 (directPush (x:=rawCell2992) (by decide +kernel) q2687 (directPush (x:=rawCell2993) (by decide +kernel) q2688 (directPush (x:=rawCell2994) (by decide +kernel) q2689 (directPush (x:=rawCell2995) (by decide +kernel) q2690 (directPush (x:=rawCell2996) (by decide +kernel) q2691 (directPush (x:=rawCell2997) (by decide +kernel) q2692 (directPush (x:=rawCell2998) (by decide +kernel) q2693 (directPush (x:=rawCell2999) (by decide +kernel) q2694 (directPush (x:=rawCell3000) (by decide +kernel) q2695 (directPush (x:=rawCell3001) (by decide +kernel) q2696 (directPush (x:=rawCell3002) (by decide +kernel) q2697 (directPush (x:=rawCell3003) (by decide +kernel) q2698 (directPush (x:=rawCell3004) (by decide +kernel) q2699 (directPush (x:=rawCell3005) (by decide +kernel) q2700 (directPush (x:=rawCell3006) (by decide +kernel) q2701 (directPush (x:=rawCell3007) (by decide +kernel) q2702 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q2703 : Good s t2703 := shift hs t2703 1100618924064 0xbf50074e50008000ccb0057d70005000d170057fa001c000fde00583a0009000d2c00585e0012001a7400323f0015001f36003192000a001c41003290000f0017a30031f40018001c5c003202000d001822003204001a001c6a0032a90007001c4f00321e000500184c00324800020021300033330016001d290032ea000d001cb40033b6000d00337d0016ab001800338e0012d800170031b600130d000f00365f0017b800090033f40013d100130033ec0017f6001300364f0017f4001b00345b0013bb00130033f000182600140039de00235e00050036e0001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2704 : Good s t2704 := shift hs t2704 1100618924064 0x121f00587b0010000ccb0057d7000a000d170057fa0018000fde00583a0017000d2c00585e000a0020aa00349f0007001a7400323f0012001f540031ac001d001fb30031a80003001f36003192001200237f0031cd0009001fbe0031ba00120017700031a600180017400031a5000d001c220031db00190018230031f90002001c41003290001e0017a30031f4000f001c5c00320200160018220032040010001c6a0032a90003001c4f00321e000d00184c00324800180021300033330008001d290032ea000d001cb40033b6001d00337d0016ab000600339700127c00030031cf0012fc000600338e0012d800120031b600130d0017003648001a5b00090033dc0015e2001b0033ce001a8900020033f40013d100020033ec0017f6000b00364f0017f4000100345b0013bb00030033f0001826000b0039de00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2705 : Good s t2705 := shift hs t2705 1100618925057 0xcb50074e500030018490057d7000e00184c00583a0019001c5d00585e00130033a30031a5001a0031ff003202001a0033d4003204001500345b003333001a0033f00032ea00010036570033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2706 : Good s t2706 := shift hs t2706 1100618925088 0xd170074e500030017a30057d7000e001c4f00583a001900184c00585e001300338a0031a5001a0033c9003202001a0031ff003204001500364f003333001a00345b0032ea00010033f00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2707 : Good s t2707 := shift hs t2707 1100618925056 0xbac0074e50008000c8b0057d70005000eb30057fa001c000d1700583a0009000cb500585e001200168600323f001500234f003192000a001e5a003290000f001e570031f400180017a3003202000d001849003204001a0022f70032a90007001c6a00321e0005001cde0032480002001c4f003333001600184c0032ea000d001c5d0033b6000d0033740016ab001800338a0012d800170033a300130d000f0033c90017b800090031ff0013d100130033d40017f6001300365a0017f4001b0034240013bb001300369f001826001400364f00235e000500345b001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2708 : Good s t2708 := shift hs t2708 1100618925056 0x112500587b0010000c8b0057d7000a000eb30057fa0018000d1700583a0017000cb500585e000a001bb000349f000700168600323f0012001f580031ac001d001fbf0031a8000300234f0031920012001f360031cd00090020420031ba001200172b0031a60018001bb80031a5000d0017400031db00190017fc0031f90002001e5a003290001e001e570031f4000f0017a3003202001600184900320400100022f70032a90003001c6a00321e000d001cde0032480018001c4f003333000800184c0032ea000d001c5d0033b6001d0033740016ab000600319a00127c00030031a10012fc000600338a0012d800120033a300130d001700338e001a5b00090031b60015e2001b003399001a8900020031ff0013d100020033d40017f6000b00365a0017f400010034240013bb000300369f001826000b00364f00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2709 : Good s t2709 := shift hs t2709 1100618926080 0xeb30074e50003001e570057d7000e001c6a00583a0019001cde00585e00130036d60031a5001a00347b003202001a003434003204001500365a003333001a0034240032ea000100369f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2710 : Good s t2710 := shift hs t2710 1100618925056 0xbac0074e50002000c7f0057e4001c000c8b0057d70004000eb30057fa001b000d1700583a0016000cb500585e000d001bb000349f001500168600323f000a001f580031ac000a00234f003192001500172b0031a600180017400031db00050017fc0031f90002001e5a0032900013001e570031f400090017a3003202001800184900320400110022f70032a90014001c6a00321e0002001cde003248000c001c4f003333000600184c0032ea000b001c5d0033b6000b0033740016ab00070036d60016fc001800338e001a5b001b0031b60015e20013003399001a89001400347b00139a001800343400139700110033c90017b8000e0031ff0013d1000b0033d40017f6000b00365a0017f4001c0034240013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2711 : Good s t2711 := Bundle.recover ready fiveMask_ok wiredM20R24S2 5 (by decide) t2711 q1406 (by decide +kernel) (by decide +kernel)
lemma q2712 : Good s t2712 := Bundle.recover ready fiveMask_ok wiredM20R24S2 10 (by decide) t2712 p194 (by decide +kernel) (by decide +kernel)
lemma q2713 : Good s t2713 := Bundle.recover ready fiveMask_ok wiredM20R24S2 15 (by decide) t2713 p196 (by decide +kernel) (by decide +kernel)
lemma q2714 : Good s t2714 := Bundle.recover ready fiveMask_ok wiredM20R24S2 20 (by decide) t2714 p198 (by decide +kernel) (by decide +kernel)
lemma q2715 : Good s t2715 := shift hs t2715 1100618956801 0xcbe0074e50003001ccd0057d7000e00182200583a0019001c1300585e00130031a10031a5001a0033f1003202001a00366300320400150033f4003333001a0033ec0032ea000100365d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2716 : Good s t2716 := shift hs t2716 1100618956832 0xccb0074e50003001c410057d7000e001c5c00583a001900182200585e001300319a0031a5001a003650003202001a0033f1003204001500365f003333001a0033f40032ea00010033ec0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2717 : Good s t2717 := shift hs t2717 1100618956800 0xbb90074e50008000ef90057d70005000c8b0057fa001c000ccb00583a0009000cbe00585e00120016a500323f0015001fbf003192000a0022e2003290000f001e5a0031f40018001c41003202000d001ccd003204001a001e570032a900070017a300321e00050018490032480002001c5c00333300160018220032ea000d001c130033b6000d00360f0016ab001800319a0012d800170031a100130d000f0036500017b800090033f10013d100130036630017f600130033c90017f4001b0031ff0013bb00130033d4001826001400365f00235e00050033f4001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2718 : Good s t2718 := shift hs t2718 1100618956800 0x11fd00587b0010000ef90057d7000a000c8b0057fa0018000ccb00583a0017000cbe00585e000a001b3a00349f00070016a500323f0012001feb0031ac001d00243d0031a80003001fbf0031920012001fb30031cd0009001fb90031ba0012001c0f0031a6001800172b0031a5000d0017700031db00190017f70031f900020022e2003290001e001e5a0031f4000f001c410032020016001ccd0032040010001e570032a900030017a300321e000d0018490032480018001c5c00333300080018220032ea000d001c130033b6001d00360f0016ab00060033bc00127c00030033950012fc000600319a0012d800120031a100130d0017003397001a5b00090031cf0015e2001b0033ab001a8900020033f10013d100020036630017f6000b0033c90017f400010031ff0013bb00030033d4001826000b00365f00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2719 : Good s t2719 := shift hs t2719 1100618957824 0xc8b0074e50003001e5a0057d7000e0017a300583a001900184900585e00130034270031a5001a003464003202001a00343800320400150033c9003333001a0031ff0032ea00010033d40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2720 : Good s t2720 := shift hs t2720 1100618956800 0xbb90074e50002000cbc0057e4001c000ef90057d70004000c8b0057fa001b000ccb00583a0016000cbe00585e000d001b3a00349f00150016a500323f000a001feb0031ac000a001fbf0031920015001c0f0031a600180017700031db00050017f70031f900020022e20032900013001e5a0031f40009001c410032020018001ccd0032040011001e570032a900140017a300321e0002001849003248000c001c5c00333300060018220032ea000b001c130033b6000b00360f0016ab00070034270016fc0018003397001a5b001b0031cf0015e200130033ab001a89001400346400139a001800343800139700110036500017b8000e0033f10013d1000b0036630017f6000b0033c90017f4001c0031ff0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2721 : Good s t2721 := Bundle.recover ready fiveMask_ok wiredM20R24S2 25 (by decide) t2721 q1434 (by decide +kernel) (by decide +kernel)
lemma q2722 : Good s t2722 := Bundle.recover ready fiveMask_ok wiredM20R24S2 30 (by decide) t2722 p200 (by decide +kernel) (by decide +kernel)
lemma q2723 : Good s t2723 := Bundle.recover ready fiveMask_ok wiredM20R24S2 35 (by decide) t2723 p219 (by decide +kernel) (by decide +kernel)
lemma q2724 : Good s t2724 := Bundle.recover ready fiveMask_ok wiredM20R24S2 40 (by decide) t2724 p221 (by decide +kernel) (by decide +kernel)
lemma q2725 : Good s t2725 := shift hs t2725 1100618989568 0xef90074e500030022e20057d7000e001c4100583a0019001ccd00585e00130034090031a5001a0036d8003202001a0036e10032040015003650003333001a0033f10032ea00010036630033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2726 : Good s t2726 := Bundle.recover ready fiveMask_ok wiredM20R24S2 45 (by decide) t2726 q1901 (by decide +kernel) (by decide +kernel)
lemma q2727 : Good s t2727 := Bundle.recover ready fiveMask_ok wiredM20R24S2 50 (by decide) t2727 q1902 (by decide +kernel) (by decide +kernel)
lemma q2728 : Good s t2728 := Bundle.recover ready fiveMask_ok wiredM20R24S2 55 (by decide) t2728 q1903 (by decide +kernel) (by decide +kernel)
lemma q2729 : Good s t2729 := Bundle.recover ready fiveMask_ok wiredM20R24S3 0 (by decide) t2729 p223 (by decide +kernel) (by decide +kernel)
lemma q2730 : Good s t2730 := Bundle.recover ready fiveMask_ok wiredM20R24S3 5 (by decide) t2730 p225 (by decide +kernel) (by decide +kernel)
lemma q2731 : Good s t2731 := Bundle.recover ready fiveMask_ok wiredM20R24S3 10 (by decide) t2731 p229 (by decide +kernel) (by decide +kernel)
lemma q2732 : Good s t2732 := Bundle.recover ready fiveMask_ok wiredM20R24S3 15 (by decide) t2732 p231 (by decide +kernel) (by decide +kernel)
lemma q2733 : Good s t2733 := Bundle.recover ready fiveMask_ok wiredM20R24S3 20 (by decide) t2733 p233 (by decide +kernel) (by decide +kernel)
lemma q2734 : Good s t2734 := shift hs t2734 1100619972609 0xcf00074e500030017f70057d7000e00182300583a0019001cb100585e00130033af0031a5001a0031cf003202001a0033ab00320400150033dc003333001a0033ce0032ea00010036260033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2735 : Good s t2735 := shift hs t2735 1100619972640 0xd0b0074e500030017700057d7000e001c2200583a001900182300585e00130033800031a5001a003397003202001a0031cf0032040015003648003333001a0033dc0032ea00010033ce0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2736 : Good s t2736 := shift hs t2736 1100619972608 0xbd20074e50008000cbc0057d70005000c7f0057fa001c000d0b00583a0009000cf000585e001200162600323f0015001f58003192000a001c0f003290000f00172b0031f40018001770003202000d0017f7003204001a001bb80032a9000700174000321e00050017fc0032480002001c2200333300160018230032ea000d001cb10033b6000d0035f50016ab00180033800012d800170033af00130d000f0033970017b800090031cf0013d100130033ab0017f6001300338e0017f4001b0031b60013bb0013003399001826001400364800235e00050033dc001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2737 : Good s t2737 := shift hs t2737 1100619972608 0x121000587b0010000cbc0057d7000a000c7f0057fa0018000d0b00583a0017000cf000585e000a001cfe00349f000700162600323f00120023b90031ac001d001feb0031a80003001f580031920012001f540031cd00090020470031ba0012001b8c0031a60018001c0e0031a5000d001c710031db0019001cd00031f90002001c0f003290001e00172b0031f4000f00177000320200160017f70032040010001bb80032a9000300174000321e000d0017fc0032480018001c2200333300080018230032ea000d001cb10033b6001d0035f50016ab000600337d00127c00030033830012fc00060033800012d800120033af00130d0017003624001a5b00090033cc0015e2001b003646001a8900020031cf0013d100020033ab0017f6000b00338e0017f400010031b60013bb0003003399001826000b00364800235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2738 : Good s t2738 := shift hs t2738 1100619973632 0xc7f0074e5000300172b0057d7000e00174000583a00190017fc00585e00130035f20031a5001a00319a003202001a0031a1003204001500338e003333001a0031b60032ea00010033990033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2739 : Good s t2739 := shift hs t2739 1100619972608 0xbd20074e50002000f910057e4001c000cbc0057d70004000c7f0057fa001b000d0b00583a0016000cf000585e000d001cfe00349f001500162600323f000a0023b90031ac000a001f580031920015001b8c0031a60018001c710031db0005001cd00031f90002001c0f003290001300172b0031f4000900177000320200180017f70032040011001bb80032a9001400174000321e00020017fc003248000c001c2200333300060018230032ea000b001cb10033b6000b0035f50016ab00070035f20016fc0018003624001a5b001b0033cc0015e20013003646001a89001400319a00139a00180031a100139700110033970017b8000e0031cf0013d1000b0033ab0017f6000b00338e0017f4001c0031b60013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2740 : Good s t2740 := Bundle.recover ready fiveMask_ok wiredM20R24S3 25 (by decide) t2740 p235 (by decide +kernel) (by decide +kernel)
lemma q2741 : Good s t2741 := Bundle.recover ready fiveMask_ok wiredM20R24S3 30 (by decide) t2741 p237 (by decide +kernel) (by decide +kernel)
lemma q2742 : Good s t2742 := Bundle.recover ready fiveMask_ok wiredM20R24S3 35 (by decide) t2742 p239 (by decide +kernel) (by decide +kernel)
lemma q2743 : Good s t2743 := Bundle.recover ready fiveMask_ok wiredM20R24S3 40 (by decide) t2743 p241 (by decide +kernel) (by decide +kernel)
lemma q2744 : Good s t2744 := shift hs t2744 1100620005376 0xcbc0074e50003001c0f0057d7000e00177000583a00190017f700585e00130033740031a5001a0033bc003202001a0033950032040015003397003333001a0031cf0032ea00010033ab0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2745 : Good s t2745 := Bundle.recover ready fiveMask_ok wiredM20R24S3 45 (by decide) t2745 p243 (by decide +kernel) (by decide +kernel)
lemma q2746 : Good s t2746 := Bundle.recover ready fiveMask_ok wiredM20R24S3 50 (by decide) t2746 p245 (by decide +kernel) (by decide +kernel)
lemma q2747 : Good s t2747 := Bundle.recover ready fiveMask_ok wiredM20R24S3 55 (by decide) t2747 p247 (by decide +kernel) (by decide +kernel)
lemma q2748 : Good s t2748 := Bundle.recover ready fiveMask_ok wiredM20R24S4 0 (by decide) t2748 p249 (by decide +kernel) (by decide +kernel)
lemma q2749 : Good s t2749 := Bundle.recover ready fiveMask_ok wiredM20R24S4 5 (by decide) t2749 p251 (by decide +kernel) (by decide +kernel)
lemma q2750 : Good s t2750 := Bundle.recover ready fiveMask_ok wiredM20R24S4 10 (by decide) t2750 p252 (by decide +kernel) (by decide +kernel)
lemma q2751 : Good s t2751 := Bundle.recover ready fiveMask_ok wiredM20R24S4 15 (by decide) t2751 p254 (by decide +kernel) (by decide +kernel)
lemma q2752 : Good s t2752 := Bundle.recover ready fiveMask_ok wiredM20R24S4 20 (by decide) t2752 p256 (by decide +kernel) (by decide +kernel)
lemma q2753 : Good s t2753 := Bundle.recover ready fiveMask_ok wiredM20R24S4 25 (by decide) t2753 p258 (by decide +kernel) (by decide +kernel)
lemma q2754 : Good s t2754 := shift hs t2754 1100621021184 0xf910074e50003001b8c0057d7000e001c7100583a0019001cd000585e001300360a0031a5001a00337d003202001a0033830032040015003624003333001a0033cc0032ea00010036460033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2755 : Good s t2755 := Bundle.recover ready fiveMask_ok wiredM20R24S4 30 (by decide) t2755 p260 (by decide +kernel) (by decide +kernel)
lemma q2756 : Good s t2756 := Bundle.recover ready fiveMask_ok wiredM20R24S4 35 (by decide) t2756 p262 (by decide +kernel) (by decide +kernel)
lemma q2757 : Good s t2757 := Bundle.recover ready fiveMask_ok wiredM20R24S4 40 (by decide) t2757 p264 (by decide +kernel) (by decide +kernel)
lemma q2758 : Good s t2758 := Bundle.recover ready fiveMask_ok wiredM20R24S4 45 (by decide) t2758 p266 (by decide +kernel) (by decide +kernel)
lemma q2759 : Good s t2759 := Bundle.recover ready fiveMask_ok wiredM20R24S4 50 (by decide) t2759 p268 (by decide +kernel) (by decide +kernel)
lemma q2760 : Good s t2760 := Bundle.recover ready fiveMask_ok wiredM20R24S4 55 (by decide) t2760 p270 (by decide +kernel) (by decide +kernel)
lemma q2761 : Good s t2761 := Bundle.recover ready fiveMask_ok wiredM20R24S5 0 (by decide) t2761 p271 (by decide +kernel) (by decide +kernel)
lemma q2762 : Good s t2762 := Bundle.recover ready fiveMask_ok wiredM20R24S5 5 (by decide) t2762 p272 (by decide +kernel) (by decide +kernel)
lemma q2763 : Good s t2763 := Bundle.recover ready fiveMask_ok wiredM20R24S5 10 (by decide) t2763 p275 (by decide +kernel) (by decide +kernel)
lemma q2764 : Good s t2764 := Bundle.recover ready fiveMask_ok wiredM20R24S5 15 (by decide) t2764 p274 (by decide +kernel) (by decide +kernel)
lemma q2765 : Good s t2765 := Bundle.recover ready fiveMask_ok wiredM20R24S5 20 (by decide) t2765 p277 (by decide +kernel) (by decide +kernel)
lemma q2766 : Good s t2766 := Bundle.recover ready fiveMask_ok wiredM20R24S5 25 (by decide) t2766 p279 (by decide +kernel) (by decide +kernel)
def cells47 : List ℕ := [rawCell3008, rawCell3009, rawCell3010, rawCell3011, rawCell3012, rawCell3013, rawCell3014, rawCell3015, rawCell3016, rawCell3017, rawCell3018, rawCell3019, rawCell3020, rawCell3021, rawCell3022, rawCell3023, rawCell3024, rawCell3025, rawCell3026, rawCell3027, rawCell3028, rawCell3029, rawCell3030, rawCell3031, rawCell3032, rawCell3033, rawCell3034, rawCell3035, rawCell3036, rawCell3037, rawCell3038, rawCell3039, rawCell3040, rawCell3041, rawCell3042, rawCell3043, rawCell3044, rawCell3045, rawCell3046, rawCell3047, rawCell3048, rawCell3049, rawCell3050, rawCell3051, rawCell3052, rawCell3053, rawCell3054, rawCell3055, rawCell3056, rawCell3057, rawCell3058, rawCell3059, rawCell3060, rawCell3061, rawCell3062, rawCell3063, rawCell3064, rawCell3065, rawCell3066, rawCell3067, rawCell3068, rawCell3069, rawCell3070, rawCell3071]
def group47 : Short.Bucket s stream stride := ⟨cells47,by decide +kernel,directPush (x:=rawCell3008) (by decide +kernel) q2703 (directPush (x:=rawCell3009) (by decide +kernel) q2704 (directPush (x:=rawCell3010) (by decide +kernel) q2705 (directPush (x:=rawCell3011) (by decide +kernel) q2706 (directPush (x:=rawCell3012) (by decide +kernel) q2707 (directPush (x:=rawCell3013) (by decide +kernel) q2708 (directPush (x:=rawCell3014) (by decide +kernel) q2709 (directPush (x:=rawCell3015) (by decide +kernel) q2710 (directPush (x:=rawCell3016) (by decide +kernel) q2711 (directPush (x:=rawCell3017) (by decide +kernel) q2712 (directPush (x:=rawCell3018) (by decide +kernel) q2713 (directPush (x:=rawCell3019) (by decide +kernel) q2714 (directPush (x:=rawCell3020) (by decide +kernel) q2715 (directPush (x:=rawCell3021) (by decide +kernel) q2716 (directPush (x:=rawCell3022) (by decide +kernel) q2717 (directPush (x:=rawCell3023) (by decide +kernel) q2718 (directPush (x:=rawCell3024) (by decide +kernel) q2719 (directPush (x:=rawCell3025) (by decide +kernel) q2720 (directPush (x:=rawCell3026) (by decide +kernel) q2721 (directPush (x:=rawCell3027) (by decide +kernel) q2722 (directPush (x:=rawCell3028) (by decide +kernel) q2723 (directPush (x:=rawCell3029) (by decide +kernel) q2724 (directPush (x:=rawCell3030) (by decide +kernel) q2725 (directPush (x:=rawCell3031) (by decide +kernel) q2726 (directPush (x:=rawCell3032) (by decide +kernel) q2727 (directPush (x:=rawCell3033) (by decide +kernel) q2728 (directPush (x:=rawCell3034) (by decide +kernel) q2729 (directPush (x:=rawCell3035) (by decide +kernel) q2730 (directPush (x:=rawCell3036) (by decide +kernel) q2731 (directPush (x:=rawCell3037) (by decide +kernel) q2732 (directPush (x:=rawCell3038) (by decide +kernel) q2733 (directPush (x:=rawCell3039) (by decide +kernel) q2734 (directPush (x:=rawCell3040) (by decide +kernel) q2735 (directPush (x:=rawCell3041) (by decide +kernel) q2736 (directPush (x:=rawCell3042) (by decide +kernel) q2737 (directPush (x:=rawCell3043) (by decide +kernel) q2738 (directPush (x:=rawCell3044) (by decide +kernel) q2739 (directPush (x:=rawCell3045) (by decide +kernel) q2740 (directPush (x:=rawCell3046) (by decide +kernel) q2741 (directPush (x:=rawCell3047) (by decide +kernel) q2742 (directPush (x:=rawCell3048) (by decide +kernel) q2743 (directPush (x:=rawCell3049) (by decide +kernel) q2744 (directPush (x:=rawCell3050) (by decide +kernel) q2745 (directPush (x:=rawCell3051) (by decide +kernel) q2746 (directPush (x:=rawCell3052) (by decide +kernel) q2747 (directPush (x:=rawCell3053) (by decide +kernel) q2748 (directPush (x:=rawCell3054) (by decide +kernel) q2749 (directPush (x:=rawCell3055) (by decide +kernel) q2750 (directPush (x:=rawCell3056) (by decide +kernel) q2751 (directPush (x:=rawCell3057) (by decide +kernel) q2752 (directPush (x:=rawCell3058) (by decide +kernel) q2753 (directPush (x:=rawCell3059) (by decide +kernel) q2754 (directPush (x:=rawCell3060) (by decide +kernel) q2755 (directPush (x:=rawCell3061) (by decide +kernel) q2756 (directPush (x:=rawCell3062) (by decide +kernel) q2757 (directPush (x:=rawCell3063) (by decide +kernel) q2758 (directPush (x:=rawCell3064) (by decide +kernel) q2759 (directPush (x:=rawCell3065) (by decide +kernel) q2760 (directPush (x:=rawCell3066) (by decide +kernel) q2761 (directPush (x:=rawCell3067) (by decide +kernel) q2762 (directPush (x:=rawCell3068) (by decide +kernel) q2763 (directPush (x:=rawCell3069) (by decide +kernel) q2764 (directPush (x:=rawCell3070) (by decide +kernel) q2765 (directPush (x:=rawCell3071) (by decide +kernel) q2766 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q2767 : Good s t2767 := Bundle.recover ready fiveMask_ok wiredM20R24S5 30 (by decide) t2767 p281 (by decide +kernel) (by decide +kernel)
lemma q2768 : Good s t2768 := shift hs t2768 1100652478465 0x11e90074e50003001fb90057d7000e001fbe00583a00190023f500585e001300350a0031a5001a00355c003202001a00378e00320400150037be003333001a0037c20032ea0001003a630033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2769 : Good s t2769 := shift hs t2769 1100652478496 0x121f0074e50003001fb30057d7000e00237f00583a0019001fbe00585e00130034f10031a5001a00379c003202001a00355c0032040015003a62003333001a0037be0032ea00010037c20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2770 : Good s t2770 := shift hs t2770 1100652478464 0xec90074e500080011fd0057d700050011250057fa001c00121f00583a00090011e900585e00120020a900323f001500287b003192000a00243d003290000f001fbf0031f40018001fb3003202000d001fb9003204001a00234f0032a90007001f3600321e0005002042003248000200237f0033330016001fbe0032ea000d0023f50033b6000d0037310016ab00180034f10012d8001700350a00130d000f00379c0017b8000900355c0013d1001300378e0017f600130037790017f4001b0035290013bb00130037a70018260014003a6200235e00050037be001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2771 : Good s t2771 := shift hs t2771 1100652478464 0x1d6700587b00100011fd0057d7000a0011250057fa001800121f00583a00170011e900585e000a00274600349f00070020a900323f0012002a910031ac001d002ad20031a8000300287b003192001200286b0031cd0009002ac50031ba0012001feb0031a60018001f580031a5000d001f540031db00190020470031f9000200243d003290001e001fbf0031f4000f001fb30032020016001fb9003204001000234f0032a90003001f3600321e000d002042003248001800237f0033330008001fbe0032ea000d0023f50033b6001d0037310016ab000600350600127c00030034f90012fc00060034f10012d8001200350a00130d0017003771001a5b000900352c0015e2001b00377a001a89000200355c0013d1000200378e0017f6000b0037790017f400010035290013bb00030037a7001826000b003a6200235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2772 : Good s t2772 := shift hs t2772 1100652479488 0x11250074e50003001fbf0057d7000e001f3600583a001900204200585e00130036f20031a5001a00351e003202001a0035310032040015003779003333001a0035290032ea00010037a70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2773 : Good s t2773 := shift hs t2773 1100652478464 0xec90074e500020012100057e4001c0011fd0057d700040011250057fa001b00121f00583a00160011e900585e000d00274600349f00150020a900323f000a002a910031ac000a00287b0031920015001feb0031a60018001f540031db00050020470031f9000200243d0032900013001fbf0031f40009001fb30032020018001fb9003204001100234f0032a90014001f3600321e0002002042003248000c00237f0033330006001fbe0032ea000b0023f50033b6000b0037310016ab00070036f20016fc0018003771001a5b001b00352c0015e2001300377a001a89001400351e00139a0018003531001397001100379c0017b8000e00355c0013d1000b00378e0017f6000b0037790017f4001c0035290013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2774 : Good s t2774 := Bundle.recover ready fiveMask_ok wiredM20R24S5 35 (by decide) t2774 p283 (by decide +kernel) (by decide +kernel)
lemma q2775 : Good s t2775 := shift hs t2775 1101659111426 0x13420074e500030022000057d7000e00224a00583a001900260100585e00130036a00031a5001a003730003202001a003a600032040015003aac003333001a003a690032ea0001003e990033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2776 : Good s t2776 := shift hs t2776 1101659111457 0x10110074e50003001dcb0057d7000e00227300583a001900224a00585e00130034160031a5001a003716003202001a0037300032040015003af8003333001a003aac0032ea0001003a690033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2777 : Good s t2777 := shift hs t2777 1101659111488 0x13e30074e500030022220057d7000e00267c00583a001900227300585e00130036720031a5001a003a52003202001a0037160032040015003eb2003333001a003af80032ea0001003aac0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2778 : Good s t2778 := shift hs t2778 1101659111456 0xd900074e50008000fc70057d70005000f970057fa001c0013e300583a000900101100585e0012001ffc00323f0015001e81003192000a0021f2003290000f001d420031f40018002222003202000d001dcb003204001a0021c50032a900070021ea00321e0005001db9003248000200267c00333300160022730032ea000d00224a0033b6000d0036420016ab00180036720012d8001700341600130d000f003a520017b800090037160013d100130037300017f60013003a550017f4001b0037800013bb00130037610018260014003eb200235e0005003af8001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2779 : Good s t2779 := shift hs t2779 1101659111456 0xfc800587b0010000fc70057d7000a000f970057fa00180013e300583a001700101100585e000a00253300349f0007001ffc00323f0012001e7d0031ac001d001ebc0031a80003001e8100319200120022cc0031cd0009001ef70031ba0012001d3e0031a60018001cb30031a5000d0022040031db0019001d920031f900020021f2003290001e001d420031f4000f0022220032020016001dcb00320400100021c50032a900030021ea00321e000d001db9003248001800267c00333300080022730032ea000d00224a0033b6001d0036420016ab000600368500127c000300341a0012fc00060036720012d8001200341600130d0017003a21001a5b00090036c00015e2001b0036c7001a8900020037160013d100020037300017f6000b003a550017f400010037800013bb0003003761001826000b003eb200235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2780 : Good s t2780 := shift hs t2780 1101659112449 0xfd00074e50003001d320057d7000e001db900583a00190021bf00585e00130036b40031a5001a00346f003202001a0036ed0032040015003780003333001a0037610032ea0001003a2e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2781 : Good s t2781 := shift hs t2781 1101659112480 0xf970074e50003001d420057d7000e0021ea00583a0019001db900585e00130036530031a5001a0036e2003202001a00346f0032040015003a55003333001a0037800032ea00010037610033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2782 : Good s t2782 := shift hs t2782 1101659112448 0xd420074e50008000f7e0057d7000500127a0057fa001c000f9700583a0009000fd000585e0012001bca00323f00150022a9003192000a0023c1003290000f0023ae0031f40018001d42003202000d001d32003204001a0027840032a900070021c500321e00050021aa00324800020021ea0033330016001db90032ea000d0021bf0033b6000d0036380016ab00180036530012d800170036b400130d000f0036e20017b8000900346f0013d100130036ed0017f60013003a570017f4001b0037620013bb0013003a4e0018260014003a5500235e0005003780001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2783 : Good s t2783 := shift hs t2783 1101659112448 0xf6d00587b0010000f7e0057d7000a00127a0057fa0018000f9700583a0017000fd000585e000a00208c00349f0007001bca00323f0012001d3f0031ac001d001e330031a800030022a90031920012001e810031cd0009001eda0031ba0012001c910031a600180021290031a5000d001cb30031db0019001cc70031f900020023c1003290001e0023ae0031f4000f001d420032020016001d3200320400100027840032a900030021c500321e000d0021aa00324800180021ea0033330008001db90032ea000d0021bf0033b6001d0036380016ab00060033ca00127c000300340d0012fc00060036530012d800120036b400130d0017003672001a5b00090034160015e2001b0036a0001a89000200346f0013d100020036ed0017f6000b003a570017f400010037620013bb0003003a4e001826000b003a5500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2784 : Good s t2784 := shift hs t2784 1101659113472 0x127a0074e500030023ae0057d7000e0021c500583a00190021aa00585e0013003ac70031a5001a003783003202001a0037d10032040015003a57003333001a0037620032ea0001003a4e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2785 : Good s t2785 := shift hs t2785 1101659112448 0xd420074e50002000eee0057e4001c000f7e0057d7000400127a0057fa001b000f9700583a0016000fd000585e000d00208c00349f0015001bca00323f000a001d3f0031ac000a0022a90031920015001c910031a60018001cb30031db0005001cc70031f900020023c100329000130023ae0031f40009001d420032020018001d3200320400110027840032a900140021c500321e00020021aa003248000c0021ea0033330006001db90032ea000b0021bf0033b6000b0036380016ab0007003ac70016fc0018003672001a5b001b0034160015e200130036a0001a89001400378300139a00180037d100139700110036e20017b8000e00346f0013d1000b0036ed0017f6000b003a570017f4001c0037620013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2786 : Good s t2786 := Bundle.recover ready fiveMask_ok wiredM20R24S5 40 (by decide) t2786 q2073 (by decide +kernel) (by decide +kernel)
lemma q2787 : Good s t2787 := shift hs t2787 1101659144193 0xfa40074e5000300229b0057d7000e001dcb00583a001900220000585e001300340d0031a5001a003756003202001a003a670032040015003716003333001a0037300032ea0001003a600033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2788 : Good s t2788 := shift hs t2788 1101659144224 0xfc70074e500030021f20057d7000e00222200583a0019001dcb00585e00130033ca0031a5001a003a2f003202001a0037560032040015003a52003333001a0037160032ea00010037300033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2789 : Good s t2789 := shift hs t2789 1101659144192 0xd580074e5000800134a0057d70005000f7e0057fa001c000fc700583a0009000fa400585e0012001bb500323f0015001e33003192000a002766003290000f0023c10031f400180021f2003202000d00229b003204001a0023ae0032a90007001d4200321e0005001d3200324800020022220033330016001dcb0032ea000d0022000033b6000d0039780016ab00180033ca0012d8001700340d00130d000f003a2f0017b800090037560013d10013003a670017f600130036e20017f4001b00346f0013bb00130036ed0018260014003a5200235e0005003716001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2790 : Good s t2790 := shift hs t2790 1101659144192 0xf9c00587b001000134a0057d7000a000f7e0057fa0018000fc700583a0017000fa400585e000a001fbd00349f0007001bb500323f0012001e420031ac001d0023700031a80003001e330031920012001ebc0031cd0009001e6e0031ba00120021c60031a60018001c910031a5000d001d3e0031db0019001d440031f90002002766003290001e0023c10031f4000f0021f2003202001600229b00320400100023ae0032a90003001d4200321e000d001d3200324800180022220033330008001dcb0032ea000d0022000033b6001d0039780016ab000600368300127c00030036870012fc00060033ca0012d8001200340d00130d0017003685001a5b000900341a0015e2001b003681001a8900020037560013d10002003a670017f6000b0036e20017f4000100346f0013bb00030036ed001826000b003a5200235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2791 : Good s t2791 := shift hs t2791 1101659145216 0xf7e0074e500030023c10057d7000e001d4200583a0019001d3200585e00130037120031a5001a0037a4003202001a0037ca00320400150036e2003333001a00346f0032ea00010036ed0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2792 : Good s t2792 := shift hs t2792 1101659144192 0xd580074e50002000f490057e4001c00134a0057d70004000f7e0057fa001b000fc700583a0016000fa400585e000d001fbd00349f0015001bb500323f000a001e420031ac000a001e3300319200150021c60031a60018001d3e0031db0005001d440031f9000200276600329000130023c10031f400090021f2003202001800229b00320400110023ae0032a90014001d4200321e0002001d32003248000c0022220033330006001dcb0032ea000b0022000033b6000b0039780016ab00070037120016fc0018003685001a5b001b00341a0015e20013003681001a8900140037a400139a00180037ca0013970011003a2f0017b8000e0037560013d1000b003a670017f6000b0036e20017f4001c00346f0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2793 : Good s t2793 := Bundle.recover ready fiveMask_ok wiredM20R24S5 45 (by decide) t2793 q2081 (by decide +kernel) (by decide +kernel)
lemma q2794 : Good s t2794 := Bundle.recover ready fiveMask_ok wiredM20R24S5 50 (by decide) t2794 p285 (by decide +kernel) (by decide +kernel)
lemma q2795 : Good s t2795 := shift hs t2795 1101659176960 0x134a0074e500030027660057d7000e0021f200583a001900229b00585e00130037060031a5001a003b04003202001a003b120032040015003a2f003333001a0037560032ea0001003a670033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2796 : Good s t2796 := Bundle.recover ready fiveMask_ok wiredM20R24S5 55 (by decide) t2796 q2094 (by decide +kernel) (by decide +kernel)
lemma q2797 : Good s t2797 := Bundle.recover ready fiveMask_ok wiredM20R24S6 0 (by decide) t2797 q2096 (by decide +kernel) (by decide +kernel)
lemma q2798 : Good s t2798 := Bundle.recover ready fiveMask_ok wiredM20R24S6 5 (by decide) t2798 q2098 (by decide +kernel) (by decide +kernel)
lemma q2799 : Good s t2799 := Bundle.recover ready fiveMask_ok wiredM20R24S6 10 (by decide) t2799 p287 (by decide +kernel) (by decide +kernel)
lemma q2800 : Good s t2800 := shift hs t2800 1101660160001 0xf9d0074e50003001d440057d7000e001d9200583a001900223300585e00130036900031a5001a00341a003202001a00368100320400150036c0003333001a0036c70032ea00010039c80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2801 : Good s t2801 := shift hs t2801 1101660160032 0x100e0074e50003001d3e0057d7000e00220400583a0019001d9200585e00130036590031a5001a003685003202001a00341a0032040015003a21003333001a0036c00032ea00010036c70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2802 : Good s t2802 := shift hs t2802 1101660160000 0xd2e0074e50008000f490057d70005000eee0057fa001c00100e00583a0009000f9d00585e0012001b2800323f0015001d3f003192000a0021c6003290000f001c910031f40018001d3e003202000d001d44003204001a0021290032a90007001cb300321e0005001cc700324800020022040033330016001d920032ea000d0022330033b6000d0039650016ab00180036590012d8001700369000130d000f0036850017b8000900341a0013d100130036810017f600130036720017f4001b0034160013bb00130036a00018260014003a2100235e00050036c0001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2803 : Good s t2803 := shift hs t2803 1101660160000 0xf5400587b0010000f490057d7000a000eee0057fa001800100e00583a0017000f9d00585e000a00218100349f0007001b2800323f00120022960031ac001d001e420031a80003001d3f0031920012001e7d0031cd0009001e4d0031ba00120021650031a6001800215e0031a5000d0022110031db00190022670031f900020021c6003290001e001c910031f4000f001d3e0032020016001d4400320400100021290032a90003001cb300321e000d001cc700324800180022040033330008001d920032ea000d0022330033b6001d0039650016ab000600364200127c00030036510012fc00060036590012d8001200369000130d00170039cd001a5b00090036a10015e2001b0039f2001a89000200341a0013d100020036810017f6000b0036720017f400010034160013bb00030036a0001826000b003a2100235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2804 : Good s t2804 := shift hs t2804 1101660161024 0xeee0074e50003001c910057d7000e001cb300583a0019001cc700585e00130039a00031a5001a0033ca003202001a00340d0032040015003672003333001a0034160032ea00010036a00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2805 : Good s t2805 := shift hs t2805 1101660160000 0xd2e0074e500020013600057e4001c000f490057d70004000eee0057fa001b00100e00583a0016000f9d00585e000d00218100349f0015001b2800323f000a0022960031ac000a001d3f00319200150021650031a600180022110031db00050022670031f900020021c60032900013001c910031f40009001d3e0032020018001d4400320400110021290032a90014001cb300321e0002001cc7003248000c0022040033330006001d920032ea000b0022330033b6000b0039650016ab00070039a00016fc00180039cd001a5b001b0036a10015e200130039f2001a8900140033ca00139a001800340d00139700110036850017b8000e00341a0013d1000b0036810017f6000b0036720017f4001c0034160013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2806 : Good s t2806 := Bundle.recover ready fiveMask_ok wiredM20R24S6 15 (by decide) t2806 p289 (by decide +kernel) (by decide +kernel)
lemma q2807 : Good s t2807 := Bundle.recover ready fiveMask_ok wiredM20R24S6 20 (by decide) t2807 p290 (by decide +kernel) (by decide +kernel)
lemma q2808 : Good s t2808 := Bundle.recover ready fiveMask_ok wiredM20R24S6 25 (by decide) t2808 q840 (by decide +kernel) (by decide +kernel)
lemma q2809 : Good s t2809 := Bundle.recover ready fiveMask_ok wiredM20R24S6 30 (by decide) t2809 q841 (by decide +kernel) (by decide +kernel)
lemma q2810 : Good s t2810 := Bundle.recover ready fiveMask_ok wiredM20R24S6 35 (by decide) t2810 p122 (by decide +kernel) (by decide +kernel)
lemma q2811 : Good s t2811 := Bundle.recover ready fiveMask_ok wiredM20R24S6 40 (by decide) t2811 q844 (by decide +kernel) (by decide +kernel)
lemma q2812 : Good s t2812 := Bundle.recover ready fiveMask_ok wiredM20R24S6 45 (by decide) t2812 q845 (by decide +kernel) (by decide +kernel)
lemma q2813 : Good s t2813 := Bundle.recover ready fiveMask_ok wiredM20R24S6 50 (by decide) t2813 p123 (by decide +kernel) (by decide +kernel)
lemma q2814 : Good s t2814 := Bundle.recover ready fiveMask_ok wiredM20R24S6 55 (by decide) t2814 q848 (by decide +kernel) (by decide +kernel)
lemma q2815 : Good s t2815 := Bundle.recover ready fiveMask_ok wiredM20R24S7 0 (by decide) t2815 p124 (by decide +kernel) (by decide +kernel)
lemma q2816 : Good s t2816 := Bundle.recover ready fiveMask_ok wiredM20R24S7 5 (by decide) t2816 q852 (by decide +kernel) (by decide +kernel)
lemma q2817 : Good s t2817 := Bundle.recover ready fiveMask_ok wiredM20R24S7 10 (by decide) t2817 p125 (by decide +kernel) (by decide +kernel)
lemma q2818 : Good s t2818 := Bundle.recover ready fiveMask_ok wiredM20R24S7 15 (by decide) t2818 p53 (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
