module
public import FirstSliceBulk019M00018
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
def rawCell2835 : ℕ := by
  run_tac
    let w := short (thin 10 0x1838a1974eaeaaf43354084d89a0d35ac1a6ff82ad5106874a00b64c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2531 : ℕ := Short.expand stream stride rawCell2835
def rawCell2836 : ℕ := by
  run_tac
    let w := short (thin 35 0xfe509364ae53714460e2b6b7a5595c8a6815a151fdd551e082a6210a94feb8a4340b4be8093b759974ea92ecd7060fac4bd75a557a02aa0418561a9aa65059696ab0d314ec4d0619ae0d8a0413635828d6b061bfe088e00ae73781638c2adaa20e0e9401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2532 : ℕ := Short.expand stream stride rawCell2836
def rawCell2837 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 647)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2533 : ℕ := Short.expand stream stride rawCell2837
def rawCell2838 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 652)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2534 : ℕ := Short.expand stream stride rawCell2838
def rawCell2839 : ℕ := by
  run_tac
    let w := short (thin 10 0x29b8a1a76eae2ecd7260facd88a0d0db8ba1f116a3802e9cde008e30a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2535 : ℕ := Short.expand stream stride rawCell2839
def rawCell2840 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 650)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2536 : ℕ := Short.expand stream stride rawCell2840
def rawCell2841 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 651)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2537 : ℕ := Short.expand stream stride rawCell2841
def rawCell2842 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 652)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2538 : ℕ := Short.expand stream stride rawCell2842
def rawCell2843 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 977)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2539 : ℕ := Short.expand stream stride rawCell2843
def rawCell2844 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 653)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2540 : ℕ := Short.expand stream stride rawCell2844
def rawCell2845 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 1701)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2541 : ℕ := Short.expand stream stride rawCell2845
def rawCell2846 : ℕ := by
  run_tac
    let w := short (thin 10 0xf08a1ca2a0e1f5d7333284e6c1ad274c1a00282b54106957600a9cc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2542 : ℕ := Short.expand stream stride rawCell2846
def rawCell2847 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 963)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2543 : ℕ := Short.expand stream stride rawCell2847
def rawCell2848 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 734)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2544 : ℕ := Short.expand stream stride rawCell2848
def rawCell2849 : ℕ := by
  run_tac
    let w := short (thin 10 0x246a519fa20e3fa432efc84cd65ad21135a8126ab07ed6a1b5a08e6c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2545 : ℕ := Short.expand stream stride rawCell2849
def rawCell2850 : ℕ := by
  run_tac
    let w := short (thin 10 0x22d251c92a0e3e04327ce84d0c5ad48335a8e16ab018d690b5a0c1c341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2546 : ℕ := Short.expand stream stride rawCell2850
def rawCell2851 : ℕ := by
  run_tac
    let w := short (thin 40 0x6a2a098f2a939a5c270cb752195411e51d2990948921d62d406c6084974504b3e2122d1430592834c7d0c9bc20238543d46453e5b0ab4e41503244072de536710ac19da08a0b29a5f0875bd9a31a034337d68c6d4d48d85abbb33493c76b6ee0d08119a11b8b4b370682080d0cd65a5bb7b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2547 : ℕ := Short.expand stream stride rawCell2851
def rawCell2852 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2207)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2548 : ℕ := Short.expand stream stride rawCell2852
def rawCell2853 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2253)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2549 : ℕ := Short.expand stream stride rawCell2853
def rawCell2854 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2256)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2550 : ℕ := Short.expand stream stride rawCell2854
def rawCell2855 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xf000000000000000000000000000000000000000000000,22), (0x4417003000019299d60a800038000da4000001d01c00900000001de2c0d,24), (0x3e289f3e590fb72f001b76c3918daff000a0000000000b80040002315ca706c00a80a00001006000,25), (0x5b800e15e0f3520000e3f07a91bca000000000000000007accc888858fa2d7941294106ef411a334,26), (0x5ad24c6059d8e0b370a89702d8b52da59df0,27), (0x10001780001b0024006c000000000098001c004ccd00018300000000000000,28), (0x78299acf63e701900000000000000000000000000000000000000000000000000000000000000000,29), (0xaeb4bf6a0801a6100e292bd4ad67af622231208dee04dbc59102d290ce9de0010628fc0b15853b8,30), (0x814ef7a5637998159d6a7066c10c5,31), (0x8801607000c8000000000000a0000000000000000000000000000000006000000000000000000000,32), (0x360800060000000019002aaa1b00e000020140060000480a00120e001200000000000010002c00,33), (0x2400c826005c000035c0000202c0040000483600000c02800180006020006800d800bf0000e00b0,34), (0xd800000000003c0000605800d058009a8190000080000600000201e001607800a,35), (0x779a18bce5000000000000000000000000000000,36), (0x262b72be4b3662df2c2b92b606000028000000000035600000000000000000000003c00000000000,37), (0x5b82cbe86e058de00010ab217565f0894d9d5d918478dcf4af0f36339f0a761949b65d1b459370b4,38), (0x90d4094396b2110d40959c7767469e1399c100194985099d5180ed51b13b1bc0d280cf04765a034c,39), (0x8bee2131319780614cf87eabeefa726d151c0a6748419627271733d6e7694aba634d618fb96392dd,40), (0x589c18d61b5ced5f720fe8304e68801e33e56797f413a3a33aaa22bd6c5e2c07dcf561e76a9d3836,41), (0x380002af6b2a6bcc16b5b6207503cb5d5b99d8722d94fb4ee082ddce343b61e900ae36839dca53,42), (0x94907d40b2cbf1b63f0b8246f33497e2b48e4ed03457b09ac90001a0001e69ef5400002000000000,43), (0x49ab275d778b50f324c6aaad4a1d57f58a8198c0a61be5c3b,44)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v304 : ℕ := Short.expand stream stride rawCell2855
def rawCell2856 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 2408)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2551 : ℕ := Short.expand stream stride rawCell2856
def rawCell2857 : ℕ := by
  run_tac
    let w := short (thin 10 0x182ca182beae0b8d7215daccf945d24141a49782b38106932600cfb401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2552 : ℕ := Short.expand stream stride rawCell2857
def rawCell2858 : ℕ := by
  run_tac
    let w := short (thin 10 0x37501964eae356d72a87acd9fa0d39841a1db16a77e2e8f0050c898a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2553 : ℕ := Short.expand stream stride rawCell2858
def rawCell2859 : ℕ := by
  run_tac
    let w := short (thin 10 0x17aca1d40a0e03cd725bdacd9a20d0ef41a72482aeb9069e42009310a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2554 : ℕ := Short.expand stream stride rawCell2859
def rawCell2860 : ℕ := by
  run_tac
    let w := short (thin 10 0x17b0a1d62a0e001d72611acda860d0f541a6f282aef3069cd20090d0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2555 : ℕ := Short.expand stream stride rawCell2860
def rawCell2861 : ℕ := by
  run_tac
    let w := short (thin 10 0x17a8a18186ae03ad725f5acda360d0e2c1a71c82ae4b069d56008f80a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2556 : ℕ := Short.expand stream stride rawCell2861
def rawCell2862 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 962)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2557 : ℕ := Short.expand stream stride rawCell2862
def rawCell2863 : ℕ := by
  run_tac
    let w := short (thin 10 0x1a0ca19726aeab7432593acc47a0d3acc1a1d616af77069cc2008ed8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2558 : ℕ := Short.expand stream stride rawCell2863
def rawCell2864 : ℕ := by
  run_tac
    let w := short (thin 10 0x38ca1d2c20ea69432dac84c3420d36041a1f182adcd068786008f3401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2559 : ℕ := Short.expand stream stride rawCell2864
def rawCell2865 : ℕ := by
  run_tac
    let w := short (thin 10 0x17a4a19696aeabd4325c9acc3860d39f41a1cf16ae47069d66008eb0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2560 : ℕ := Short.expand stream stride rawCell2865
def rawCell2866 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 972)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2561 : ℕ := Short.expand stream stride rawCell2866
def rawCell2867 : ℕ := by
  run_tac
    let w := short (thin 10 0x1074a1c8a20e99e4323d5ace75dad00bc1a4ca82aab906958e008150a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2562 : ℕ := Short.expand stream stride rawCell2867
def rawCell2868 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 962)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2563 : ℕ := Short.expand stream stride rawCell2868
def rawCell2869 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1343)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2564 : ℕ := Short.expand stream stride rawCell2869
def rawCell2870 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1344)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2565 : ℕ := Short.expand stream stride rawCell2870
def rawCell2871 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 838)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2566 : ℕ := Short.expand stream stride rawCell2871
def rawCell2872 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 835)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2567 : ℕ := Short.expand stream stride rawCell2872
def rawCell2873 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 723)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2568 : ℕ := Short.expand stream stride rawCell2873
def rawCell2874 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 712)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2569 : ℕ := Short.expand stream stride rawCell2874
def rawCell2875 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 590)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2570 : ℕ := Short.expand stream stride rawCell2875
def rawCell2876 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 591)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2571 : ℕ := Short.expand stream stride rawCell2876
def rawCell2877 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 443)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2572 : ℕ := Short.expand stream stride rawCell2877
def rawCell2878 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 445)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2573 : ℕ := Short.expand stream stride rawCell2878
def rawCell2879 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 322)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2574 : ℕ := Short.expand stream stride rawCell2879
def rawCell2880 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 332)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2575 : ℕ := Short.expand stream stride rawCell2880
def rawCell2881 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 593)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2576 : ℕ := Short.expand stream stride rawCell2881
def rawCell2882 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 714)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2577 : ℕ := Short.expand stream stride rawCell2882
def rawCell2883 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1190)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2578 : ℕ := Short.expand stream stride rawCell2883
def rawCell2884 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1191)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2579 : ℕ := Short.expand stream stride rawCell2884
def rawCell2885 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 725)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2580 : ℕ := Short.expand stream stride rawCell2885
def rawCell2886 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 726)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2581 : ℕ := Short.expand stream stride rawCell2886
def rawCell2887 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 727)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2582 : ℕ := Short.expand stream stride rawCell2887
def rawCell2888 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 728)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2583 : ℕ := Short.expand stream stride rawCell2888
def rawCell2889 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 729)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2584 : ℕ := Short.expand stream stride rawCell2889
def rawCell2890 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 730)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2585 : ℕ := Short.expand stream stride rawCell2890
def rawCell2891 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 731)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2586 : ℕ := Short.expand stream stride rawCell2891
def rawCell2892 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 732)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2587 : ℕ := Short.expand stream stride rawCell2892
def rawCell2893 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 733)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2588 : ℕ := Short.expand stream stride rawCell2893
def rawCell2894 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 734)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2589 : ℕ := Short.expand stream stride rawCell2894
def rawCell2895 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1215)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2590 : ℕ := Short.expand stream stride rawCell2895
def rawCell2896 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 735)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2591 : ℕ := Short.expand stream stride rawCell2896
def rawCell2897 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1218)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2592 : ℕ := Short.expand stream stride rawCell2897
def rawCell2898 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1227)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2593 : ℕ := Short.expand stream stride rawCell2898
def rawCell2899 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 736)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2594 : ℕ := Short.expand stream stride rawCell2899
def rawCell2900 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 737)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2595 : ℕ := Short.expand stream stride rawCell2900
def rawCell2901 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1222)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2596 : ℕ := Short.expand stream stride rawCell2901
def rawCell2902 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1230)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2597 : ℕ := Short.expand stream stride rawCell2902
def rawCell2903 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1233)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2598 : ℕ := Short.expand stream stride rawCell2903
def rawCell2904 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1236)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2599 : ℕ := Short.expand stream stride rawCell2904
def rawCell2905 : ℕ := by
  run_tac
    let w := short (thin 10 0x28ae5199520e3bd432e4084c889ad16335a6266aac2ad698f5a0d59341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2600 : ℕ := Short.expand stream stride rawCell2905
def rawCell2906 : ℕ := by
  run_tac
    let w := short (thin 10 0x1cd251d1f14e3a643277a84e8ab5d14235a2c66aac6cd69855a0b1eb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2601 : ℕ := Short.expand stream stride rawCell2906
def rawCell2907 : ℕ := by
  run_tac
    let w := short (thin 10 0xd8a198d20e76543274c84c859ad2dab5a2846ab538d698d9a0b0ab41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2602 : ℕ := Short.expand stream stride rawCell2907
def rawCell2908 : ℕ := by
  run_tac
    let w := short (thin 28 0x51d950d55295ca25e01b1497349640be855901051a720f9812b06348368f8ad17da0735a40b3c0509d950b1d320d3bd41a3f2d60859abd156af5b5692508d4cb19a9af135b2b36a6540d52a71a2b1b341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2603 : ℕ := Short.expand stream stride rawCell2908
def rawCell2909 : ℕ := by
  run_tac
    let w := short (thin 40 0x4c12a0d552a9ca25c01b157734954b0e81c17d092caa1d5bd406c8084a23504afb2129202b122c534a890ccd094234e43d30253cc690b51f1502fb4066b4836780ac3b2a083a641a77a8747e5a3104b43a67d4c42cd4a8ab5babdb492446b649cd08a11a116334b5e2682566d0ca81a5d4e341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2604 : ℕ := Short.expand stream stride rawCell2909
def rawCell2910 : ℕ := by
  run_tac
    let w := short (thin 10 0x1a8e51d0794e9e02b27da84c8fdad549eba2936aa566d68a81a0afe341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2605 : ℕ := Short.expand stream stride rawCell2910
def rawCell2911 : ℕ := by
  run_tac
    let w := short (thin 10 0x1ca251cc094e35a4333c054c8c1ad130b5aa93d6abc4d68acda0950341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2606 : ℕ := Short.expand stream stride rawCell2911
def rawCell2912 : ℕ := by
  run_tac
    let w := short (thin 28 0x46a950cdb29678e5e3944a96a3964e985564790529220f55843130253683cad435a072fb40a712808d690b4f014d3ed41a3b2d608c1ab91fb4f261693527acca4da9ae8b5b2b16a6c0ad51789a2959b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2607 : ℕ := Short.expand stream stride rawCell2912
def rawCell2913 : ℕ := by
  run_tac
    let w := short (thin 40 0x33f2a0cdb2aa78e5c3944b76a395436681dd30a92f221d62640723c84990104b392129642b0578836458accc294252443cab083e604ab50795086b4065f6834e250c1ad2089e029a7da874765a34fb6a3a05d4c460d488fdab90b349a2ad76444d0aa4f51149b4b5d1682562d0d815a5af1341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2608 : ℕ := Short.expand stream stride rawCell2913
def rawCell2914 : ℕ := by
  run_tac
    let w := short (thin 10 0x278e51aac20e2fb43271284d841ad15eb5a2c36aaba2d68ac5a0b02b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2609 : ℕ := Short.expand stream stride rawCell2914
def rawCell2915 : ℕ := by
  run_tac
    let w := short (thin 35 0x8d5289ab65e336ca49e3976e512d9a8e568d9a1574c294bc882a4790acb215891628b30a50949109aac2099812b141e5461ad0a17da023894186b481a780a59f6a0b1d968ec20d60859add156b32226a857ad60b0da8930b4ea93d56526d2d745ae158b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2610 : ℕ := Short.expand stream stride rawCell2915
def rawCell2916 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1264)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2611 : ℕ := Short.expand stream stride rawCell2916
def rawCell2917 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1260)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2612 : ℕ := Short.expand stream stride rawCell2917
def rawCell2918 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1265)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2613 : ℕ := Short.expand stream stride rawCell2918
def rawCell2919 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1268)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2614 : ℕ := Short.expand stream stride rawCell2919
def rawCell2920 : ℕ := by
  run_tac
    let w := short (thin 10 0x1a1e5199aa0ea3e2b265484e8175d157b5a6066aa508d68b19a0b13341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2615 : ℕ := Short.expand stream stride rawCell2920
def rawCell2921 : ℕ := by
  run_tac
    let w := short (thin 10 0x1aaa519a720e31a43347c54e7db5d2e3b5a2af6aab6ad68a11a0963341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2616 : ℕ := Short.expand stream stride rawCell2921
def rawCell2922 : ℕ := by
  run_tac
    let w := short (thin 28 0x45e9515512959b65e3554a9687964d9c5558990544ea0f52443069c834cd50d2ac20798128b41e508c690b51f14d32a41aacad627db5bd02eaf5c769255ed4d819a9930b5ba93d66526d516d5a2942341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2617 : ℕ := Short.expand stream stride rawCell2922
def rawCell2923 : ℕ := by
  run_tac
    let w := short (thin 40 0x3562a15512a99b65c3554b768795427881db38a92f821da27406c4c8496f504b1721232c4312c8536480acd1594289d43ca4883cd390b19aa1055840730253683cac18d208a3e29a654875595a3116b4325a68d3edaca8175b904b49a67d76482d08abda130334b261683527a8ca4da5adab41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2618 : ℕ := Short.expand stream stride rawCell2923
def rawCell2924 : ℕ := by
  run_tac
    let w := short (thin 10 0x19b651a9220e9812b341e54c9ddad15d35a2a76aa4c2d6aa4f50949b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2619 : ℕ := Short.expand stream stride rawCell2924
def rawCell2925 : ℕ := by
  run_tac
    let w := short (thin 35 0x8bd289a9a5e5544a466d976d552d9a1e5689e2156ce294be08298990a99621892028b45650a27509a9220934e43066a8455610a4c0942a0f29863481a8f8a599520b56568e4eed60825add33eb32416a8574d60a9da8ae3b4e2af696c0cd2c985ae549ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2620 : ℕ := Short.expand stream stride rawCell2925
def rawCell2926 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1278)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2621 : ℕ := Short.expand stream stride rawCell2926
def rawCell2927 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1279)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2622 : ℕ := Short.expand stream stride rawCell2927
def rawCell2928 : ℕ := by
  run_tac
    let w := short (thin 10 0x2aa251c4ea0e34e43266a84ca79ad327b5a66c6aab8ed68abda0b03341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2623 : ℕ := Short.expand stream stride rawCell2928
def rawCell2929 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1327)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2624 : ℕ := Short.expand stream stride rawCell2929
def rawCell2930 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1329)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2625 : ℕ := Short.expand stream stride rawCell2930
def rawCell2931 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1353)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2626 : ℕ := Short.expand stream stride rawCell2931
def rawCell2932 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1330)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2627 : ℕ := Short.expand stream stride rawCell2932
def rawCell2933 : ℕ := by
  run_tac
    let w := short (thin 10 0x1b1251d1594e9a12b262e84c925ad533eba2416aa488d68939a0ae7b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2628 : ℕ := Short.expand stream stride rawCell2933
def rawCell2934 : ℕ := by
  run_tac
    let w := short (thin 10 0x1b7651c9014e2a243334254c8c5ad104b5aa67d6aaf6d68911a0927341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2629 : ℕ := Short.expand stream stride rawCell2934
def rawCell2935 : ℕ := by
  run_tac
    let w := short (thin 28 0x4c9950d4d295ab65e36eca96c4964df65557910519620f9642b12405368acad15e20791628b30a508a890b4d094d31741aa94d608c5ab924b4f2096934cfacc905a990b35ba2ad66444d515eda2922341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2630 : ℕ := Short.expand stream stride rawCell2935
def rawCell2936 : ℕ := by
  run_tac
    let w := short (thin 40 0x5362a0d4d2a9ab65c36ecb76c495438281dbeca947e21d5f0406bc884965504b1b212283430598834b690c9ab20232c43d2c853e480ab5159502bc40722c536614ac1512089a129a62e875529a30fcb4323268c462d48925abaabb492876b6b5ad0a99f51120b4b216683455a8c889a5abdb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2631 : ℕ := Short.expand stream stride rawCell2936
def rawCell2937 : ℕ := by
  run_tac
    let w := short (thin 10 0x1ab651cb214e9162b330a54d565ad4fb6baa05d6a42cd6a8ab50911341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2632 : ℕ := Short.expand stream stride rawCell2937
def rawCell2938 : ℕ := by
  run_tac
    let w := short (thin 35 0x99328a9665e3534a46ad976dbb2d9b12568e0a156fb2951f88297910a941a182da40a6ac808cb109cb21499202b1456544af10a48b14298529854481a684a598ba0b54a68eab2d6155dad943b535ad6a93edae281758904b4ea67d56482d2c859ae5156a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2633 : ℕ := Short.expand stream stride rawCell2938
def rawCell2939 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1360)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2634 : ℕ := Short.expand stream stride rawCell2939
def rawCell2940 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1367)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2635 : ℕ := Short.expand stream stride rawCell2940
def rawCell2941 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1372)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2636 : ℕ := Short.expand stream stride rawCell2941
def rawCell2942 : ℕ := by
  run_tac
    let w := short (thin 10 0x1a9a5199620e9202b345654c765ad116b5a25a6aa412d6a99f50920b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2637 : ℕ := Short.expand stream stride rawCell2942
def rawCell2943 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1378)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2638 : ℕ := Short.expand stream stride rawCell2943
def rawCell2944 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1380)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2639 : ℕ := Short.expand stream stride rawCell2944
def rawCell2945 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1383)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2640 : ℕ := Short.expand stream stride rawCell2945
def rawCell2946 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1394)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2641 : ℕ := Short.expand stream stride rawCell2946
def rawCell2947 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1399)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2642 : ℕ := Short.expand stream stride rawCell2947
def rawCell2948 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1404)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2643 : ℕ := Short.expand stream stride rawCell2948
def rawCell2949 : ℕ := by
  run_tac
    let w := short (thin 10 0x296651941a0e2da4326ac84d511ad0fcb5a2326aaaaed68a1da0ad6b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2644 : ℕ := Short.expand stream stride rawCell2949
def rawCell2950 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1410)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2645 : ℕ := Short.expand stream stride rawCell2950
def rawCell2951 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1412)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2646 : ℕ := Short.expand stream stride rawCell2951
def rawCell2952 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1415)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2647 : ℕ := Short.expand stream stride rawCell2952
def rawCell2953 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1418)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2648 : ℕ := Short.expand stream stride rawCell2953
def rawCell2954 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1421)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2649 : ℕ := Short.expand stream stride rawCell2954
def rawCell2955 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1423)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2650 : ℕ := Short.expand stream stride rawCell2955
def rawCell2956 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1426)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2651 : ℕ := Short.expand stream stride rawCell2956
def rawCell2957 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1439)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2652 : ℕ := Short.expand stream stride rawCell2957
def rawCell2958 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1443)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2653 : ℕ := Short.expand stream stride rawCell2958
def rawCell2959 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1801)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2654 : ℕ := Short.expand stream stride rawCell2959
def rawCell2960 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1806)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2655 : ℕ := Short.expand stream stride rawCell2960
def rawCell2961 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1811)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2656 : ℕ := Short.expand stream stride rawCell2961
def rawCell2962 : ℕ := by
  run_tac
    let w := short (thin 10 0xd2ca1b1720e5f64332a284cdb5ad1e535a7366aaf18d69ceda083fc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2657 : ℕ := Short.expand stream stride rawCell2962
def rawCell2963 : ℕ := by
  run_tac
    let w := short (thin 10 0x1304a1adea0e88d432bec84cee1ad37f35a3ca6aa0cb069e31a0b9db41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2658 : ℕ := Short.expand stream stride rawCell2963
def rawCell2964 : ℕ := by
  run_tac
    let w := short (thin 28 0x1a82906ac514cfcae26094934b2a4dec854e5755513a0f626430b7a8358b90d48f20764040ace480a2350b2fb20d95141acf2d60ee1ab9b6b4f6fe692794d4dcd9a9b8c35b4056a6e48d5019602bc6341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2659 : ℕ := Short.expand stream stride rawCell2964
def rawCell2965 : ℕ := by
  run_tac
    let w := short (thin 40 0x709d606ac528cfcac26095734b2940dda9dbd9091b96bd47ad4672bac8eb754a4d6b25f0430bc88356550cb1b202a2743cc4c83d6f50b31721091e406c808359c90c446a085f641b2a28759e5a31be34334968c770d48db5abb6cb493bb6b6dbcd08f29a139b34b71868280ad0dc91a5832c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2660 : ℕ := Short.expand stream stride rawCell2965
def rawCell2966 : ℕ := by
  run_tac
    let w := short (thin 10 0xcfca1b1320e640432ce484daf1ad1cb35a3976aae30d69015a0b92341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2661 : ℕ := Short.expand stream stride rawCell2966
def rawCell2967 : ℕ := by
  run_tac
    let w := short (thin 35 0x3505094d8ae1ab14433f2b6982558d2ca68376b56f64146e5aa8e575aaf821859540ac6c80a89d09b132095bd430c5c8464790a32020267241911a8197d905ca8a0b67968ed78d61b65ad9ddb536de6a872cd60e5da8b7f34e3ca696e6cd2dc61ae202b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2662 : ℕ := Short.expand stream stride rawCell2967
def rawCell2968 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1824)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2663 : ℕ := Short.expand stream stride rawCell2968
def rawCell2969 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1827)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2664 : ℕ := Short.expand stream stride rawCell2969
def rawCell2970 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1830)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2665 : ℕ := Short.expand stream stride rawCell2970
def rawCell2971 : ℕ := by
  run_tac
    let w := short (thin 10 0xd58a1d13a0e5bd432c5c84ce05ad39135a70b6aadfcd68f29a0b9b341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2666 : ℕ := Short.expand stream stride rawCell2971
def rawCell2972 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1834)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2667 : ℕ := Short.expand stream stride rawCell2972
def rawCell2973 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1838)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2668 : ℕ := Short.expand stream stride rawCell2973
def rawCell2974 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1906)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2669 : ℕ := Short.expand stream stride rawCell2974
def rawCell2975 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2063)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2670 : ℕ := Short.expand stream stride rawCell2975
def rawCell2976 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2067)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2671 : ℕ := Short.expand stream stride rawCell2976
def rawCell2977 : ℕ := by
  run_tac
    let w := short (thin 10 0x14d8a1af820e595432c6c84da85ad1be35a3496aadb2d68eeda0b6f341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2672 : ℕ := Short.expand stream stride rawCell2977
def rawCell2978 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2094)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2673 : ℕ := Short.expand stream stride rawCell2978
def rawCell2979 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1065)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2674 : ℕ := Short.expand stream stride rawCell2979
def wireM19R9S0 : ℕ × ℕ := by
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
    let x ← collect [647, 650, 651, 652, 977, 653, 1701, 972]
    let y ← collect [2837, 2840, 2841, 2842, 2843, 2844, 2845, 2866]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM19R9S0 : Bundle.Follows s 32768 wireM19R9S0.1 wireM19R9S0.2 :=
  Bundle.follow readyGate9 (by decide +kernel) (by decide +kernel)

def wireM19R6S0 : ℕ × ℕ := by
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
    let x ← collect [652, 962]
    let y ← collect [2838, 2862]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM19R6S0 : Bundle.Follows s 1024 wireM19R6S0.1 wireM19R6S0.2 :=
  Bundle.follow readyGate6 (by decide +kernel) (by decide +kernel)

def wireM19R15S0 : ℕ × ℕ := by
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
    let x ← collect [963, 962]
    let y ← collect [2847, 2868]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM19R15S0 : Bundle.Follows s 33554432 wireM19R15S0.1 wireM19R15S0.2 :=
  Bundle.follow readyGate15 (by decide +kernel) (by decide +kernel)

def wireM19R21S0 : ℕ × ℕ := by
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
    let x ← collect [734, 2207, 2253, 2256]
    let y ← collect [2848, 2852, 2853, 2854]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM19R21S0 : Bundle.Follows s 34359738368 wireM19R21S0.1 wireM19R21S0.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

def wireM19R24S0 : ℕ × ℕ := by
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
    let x ← collect [1343, 1344, 838, 835, 723, 712, 590, 591, 443, 445, 322, 332]
    let y ← collect [2869, 2870, 2871, 2872, 2873, 2874, 2875, 2876, 2877, 2878, 2879, 2880]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM19R24S0 : Bundle.Follows s 1099511627776 wireM19R24S0.1 wireM19R24S0.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

def wireM19R24S1 : ℕ × ℕ := by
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
    let x ← collect [593, 714, 1190, 1191, 725, 726, 727, 728, 729, 730, 731, 732]
    let y ← collect [2881, 2882, 2883, 2884, 2885, 2886, 2887, 2888, 2889, 2890, 2891, 2892]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM19R24S1 : Bundle.Follows s 1099511627776 wireM19R24S1.1 wireM19R24S1.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

def wireM19R24S2 : ℕ × ℕ := by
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
    let x ← collect [733, 734, 1215, 735, 1218, 1227, 736, 737, 1222, 1230, 1233, 1236]
    let y ← collect [2893, 2894, 2895, 2896, 2897, 2898, 2899, 2900, 2901, 2902, 2903, 2904]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM19R24S2 : Bundle.Follows s 1099511627776 wireM19R24S2.1 wireM19R24S2.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

def wireM19R24S3 : ℕ × ℕ := by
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
    let x ← collect [1264, 1260, 1265, 1268, 1278, 1279, 1327, 1329, 1353, 1330, 1360, 1367]
    let y ← collect [2916, 2917, 2918, 2919, 2926, 2927, 2929, 2930, 2931, 2932, 2939, 2940]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM19R24S3 : Bundle.Follows s 1099511627776 wireM19R24S3.1 wireM19R24S3.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

def wireM19R24S4 : ℕ × ℕ := by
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
    let x ← collect [1372, 1378, 1380, 1383, 1394, 1399, 1404, 1410, 1412, 1415, 1418, 1421]
    let y ← collect [2941, 2943, 2944, 2945, 2946, 2947, 2948, 2950, 2951, 2952, 2953, 2954]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM19R24S4 : Bundle.Follows s 1099511627776 wireM19R24S4.1 wireM19R24S4.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

def wireM19R24S5 : ℕ × ℕ := by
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
    let x ← collect [1423, 1426, 1439, 1443, 1801, 1806, 1811, 1824, 1827, 1830, 1834, 1838]
    let y ← collect [2955, 2956, 2957, 2958, 2959, 2960, 2961, 2968, 2969, 2970, 2972, 2973]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM19R24S5 : Bundle.Follows s 1099511627776 wireM19R24S5.1 wireM19R24S5.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

def wireM19R24S6 : ℕ × ℕ := by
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
    let x ← collect [1906, 2063, 2067, 2094, 1065]
    let y ← collect [2974, 2975, 2976, 2978, 2979]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM19R24S6 : Bundle.Follows s 1099511627776 wireM19R24S6.1 wireM19R24S6.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

lemma q2531 : Good s t2531 := shift hs t2531 34359837696 0x1ba50074e50003002e170057d7000e002b1100583a0019002b0200585e00130046ea0031a5001a004779003202001a0047c3003204001500476c003333001a0042960032ea000100478d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2532 : Good s t2532 := shift hs t2532 34359836672 0x16160074e50002001a700057e4001c0020050057d70004001ba50057fa001b001b5400583a0016001b0900585e000d00208d00349f0015002d2b00323f000a0029520031ac000a0029ea0031920015002dcd0031a60018002aa50031db0005002ac10031f9000200301b0032900013002e170031f40009002e1a0032020018002e350032040011002e230032a90014002b1100321e0002002b02003248000c002dde0033330006002afb0032ea000b002e000033b6000b004c620016ab00070046ea0016fc001800472f001a5b001b0042040015e200130046f9001a89001400477900139a00180047c30013970011004d4f0017b8000e0047fb0013d1000b004d550017f6000b00476c0017f4001c0042960013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2533 : Good s t2533 := Bundle.recover ready fiveMask_ok wiredM19R9S0 0 (by decide) t2533 q548 (by decide +kernel) (by decide +kernel)
lemma q2534 : Good s t2534 := Bundle.recover ready fiveMask_ok wiredM19R6S0 0 (by decide) t2534 q553 (by decide +kernel) (by decide +kernel)
lemma q2535 : Good s t2535 := shift hs t2535 34359869440 0x20050074e5000300301b0057d7000e002e1a00583a0019002e3500585e00130046e60031a5001a004d46003202001a004d800032040015004d4f003333001a0047fb0032ea0001004d550033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2536 : Good s t2536 := Bundle.recover ready fiveMask_ok wiredM19R9S0 5 (by decide) t2536 q551 (by decide +kernel) (by decide +kernel)
lemma q2537 : Good s t2537 := Bundle.recover ready fiveMask_ok wiredM19R9S0 10 (by decide) t2537 q552 (by decide +kernel) (by decide +kernel)
lemma q2538 : Good s t2538 := Bundle.recover ready fiveMask_ok wiredM19R9S0 15 (by decide) t2538 q553 (by decide +kernel) (by decide +kernel)
lemma q2539 : Good s t2539 := Bundle.recover ready fiveMask_ok wiredM19R9S0 20 (by decide) t2539 q852 (by decide +kernel) (by decide +kernel)
lemma q2540 : Good s t2540 := Bundle.recover ready fiveMask_ok wiredM19R9S0 25 (by decide) t2540 q554 (by decide +kernel) (by decide +kernel)
lemma q2541 : Good s t2541 := Bundle.recover ready fiveMask_ok wiredM19R9S0 30 (by decide) t2541 q1499 (by decide +kernel) (by decide +kernel)
lemma q2542 : Good s t2542 := shift hs t2542 34393292896 0x19590074e500030029a70057d7000e002d2300583a00190029fb00585e0013003fa90031a5001a0045ad003202001a0040c60032040015004b64003333001a0046210032ea00010045fd0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2543 : Good s t2543 := Bundle.recover ready fiveMask_ok wiredM19R15S0 0 (by decide) t2543 q841 (by decide +kernel) (by decide +kernel)
lemma q2544 : Good s t2544 := Bundle.recover ready fiveMask_ok wiredM19R21S0 0 (by decide) t2544 q626 (by decide +kernel) (by decide +kernel)
lemma q2545 : Good s t2545 := shift hs t2545 35467034626 0x13e60074e500030024560057d7000e00245c00583a00190027e000585e00130039520031a5001a003a1b003202001a003e0b0032040015003e38003333001a003e660032ea00010042910033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2546 : Good s t2546 := shift hs t2546 35467100160 0x13800074e500030029870057d7000e00244200583a001900244900585e0013003a2a0031a5001a003eff003202001a003eda0032040015003e05003333001a003a260032ea0001003e310033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2547 : Good s t2547 := shift hs t2547 35468083200 0x160100587b0010000f930057d7000a000fb20057fa0018000fad00583a0017000fed00585e000a00162600349f000700250800323f00120029740031ac001d00268f0031a8000300269200319200120026330031cd00090026de0031ba00120023330031a6001800232b0031a5000d0023810031db00190023da0031f900020023e7003290001e001fc90031f4000f001f030032020016001f5f00320400100023860032a90003001f0600321e000d001f5b003248001800239d0033330008001fa20032ea000d00235a0033b6001d003cef0016ab000600393900127c00030039760012fc00060039630012d8001200395a00130d0017003d5f001a5b00090039c00015e2001b003d69001a89000200363f0013d1000200396a0017f6000b0039690017f400010036390013bb0003003952001826000b003d6800235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2548 : Good s t2548 := Bundle.recover ready fiveMask_ok wiredM19R21S0 5 (by decide) t2548 p251 (by decide +kernel) (by decide +kernel)
lemma q2549 : Good s t2549 := Bundle.recover ready fiveMask_ok wiredM19R21S0 10 (by decide) t2549 p270 (by decide +kernel) (by decide +kernel)
lemma q2550 : Good s t2550 := Bundle.recover ready fiveMask_ok wiredM19R21S0 15 (by decide) t2550 p271 (by decide +kernel) (by decide +kernel)
lemma p304 : Good s v304 := Short.verify (d:=stride) hs stream_ok v304 [(0xf000000000000000000000000000000000000000000000,group22), (0x4417003000019299d60a800038000da4000001d01c00900000001de2c0d,group24), (0x3e289f3e590fb72f001b76c3918daff000a0000000000b80040002315ca706c00a80a00001006000,group25), (0x5b800e15e0f3520000e3f07a91bca000000000000000007accc888858fa2d7941294106ef411a334,group26), (0x5ad24c6059d8e0b370a89702d8b52da59df0,group27), (0x10001780001b0024006c000000000098001c004ccd00018300000000000000,group28), (0x78299acf63e701900000000000000000000000000000000000000000000000000000000000000000,group29), (0xaeb4bf6a0801a6100e292bd4ad67af622231208dee04dbc59102d290ce9de0010628fc0b15853b8,group30), (0x814ef7a5637998159d6a7066c10c5,group31), (0x8801607000c8000000000000a0000000000000000000000000000000006000000000000000000000,group32), (0x360800060000000019002aaa1b00e000020140060000480a00120e001200000000000010002c00,group33), (0x2400c826005c000035c0000202c0040000483600000c02800180006020006800d800bf0000e00b0,group34), (0xd800000000003c0000605800d058009a8190000080000600000201e001607800a,group35), (0x779a18bce5000000000000000000000000000000,group36), (0x262b72be4b3662df2c2b92b606000028000000000035600000000000000000000003c00000000000,group37), (0x5b82cbe86e058de00010ab217565f0894d9d5d918478dcf4af0f36339f0a761949b65d1b459370b4,group38), (0x90d4094396b2110d40959c7767469e1399c100194985099d5180ed51b13b1bc0d280cf04765a034c,group39), (0x8bee2131319780614cf87eabeefa726d151c0a6748419627271733d6e7694aba634d618fb96392dd,group40), (0x589c18d61b5ced5f720fe8304e68801e33e56797f413a3a33aaa22bd6c5e2c07dcf561e76a9d3836,group41), (0x380002af6b2a6bcc16b5b6207503cb5d5b99d8722d94fb4ee082ddce343b61e900ae36839dca53,group42), (0x94907d40b2cbf1b63f0b8246f33497e2b48e4ed03457b09ac90001a0001e69ef5400002000000000,group43)] (Packet.join (Packet.add 27 q2512 (Packet.add 1 q2513 (Packet.add 23 q2514 (Packet.add 28 q2515 (Packet.add 27 q2516 (Packet.add 16 q2517 (Packet.add 9 q2518 (Packet.add 1 q2519 (Packet.add 12 q2520 (Packet.add 12 q2521 (Packet.add 6 q2522 (Packet.add 16 q2523 (Packet.add 10 q2524 (Packet.add 12 q2525 (Packet.add 29 q2526 (Packet.add 15 q2527 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 21 q2528 (Packet.add 14 q2529 (Packet.add 8 q2530 (Packet.add 9 q2531 (Packet.add 13 q2532 (Packet.add 21 q2533 (Packet.add 10 q2534 (Packet.add 13 q2535 (Packet.add 12 q2536 (Packet.add 18 q2537 (Packet.add 12 q2538 (Packet.add 30 q2539 (Packet.add 16 q2540 (Packet.add 26 q2541 (Packet.add 2 q2542 (Packet.add 15 q2543 (partial_zero s))))))))))))))))) (Packet.add 23 q2544 (Packet.add 14 q2545 (Packet.add 29 q2546 (Packet.add 4 q2547 (Packet.add 11 q2548 (Packet.add 13 q2549 (Packet.add 18 q2550 (partial_zero s)))))))))) (by decide +kernel)
lemma q2551 : Good s t2551 := Quick.move hs ready readyGate0 t2551 p290 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2552 : Good s t2552 := shift hs t2552 2148534272 0x1ba20074e50003002b850057d7000e002be600583a0019002bdc00585e0013004f740031a5001a004546003202001a00455b0032040015004a84003333001a00458d0032ea0001004aba0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2553 : Good s t2553 := shift hs t2553 34359738372 0x213f0074e50003002df70057d7000e002e8400583a001900307100585e00130047420031a5001a0047f4003202001a004d6a0032040015004f4e003333001a004f4f0032ea00010054a20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2554 : Good s t2554 := shift hs t2554 34359739395 0x1b820074e50003002ae30057d7000e002b6a00583a0019002e0c00585e001300472c0031a5001a0042a2003202001a0047e80032040015004820003333001a0048540032ea0001004df10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2555 : Good s t2555 := shift hs t2555 34359740418 0x1b830074e50003002b270057d7000e002b2f00583a0019002e3600585e00130047650031a5001a0042ae003202001a0047b6003204001500483d003333001a0047f80032ea0001004da90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2556 : Good s t2556 := shift hs t2556 34359741441 0x1b810074e50003002b5e0057d7000e002b6800583a0019002e2800585e00130047510031a5001a004289003202001a0047e000320400150047e9003333001a0048190032ea0001004d7f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2557 : Good s t2557 := Bundle.recover ready fiveMask_ok wiredM19R6S0 5 (by decide) t2557 q840 (by decide +kernel) (by decide +kernel)
lemma q2558 : Good s t2558 := shift hs t2558 34359771139 0x1c1a0074e50003002e120057d7000e002b1900583a0019002df700585e00130041e20031a5001a00481d003202001a004d65003204001500487f003333001a0047f40032ea0001004d6a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2559 : Good s t2559 := shift hs t2559 34359772224 0x167a0074e50003002aba0057d7000e002acb00583a001900273800585e00130041940031a5001a004784003202001a0042b500320400150047aa003333001a0042a50032ea00010042aa0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2560 : Good s t2560 := shift hs t2560 34359803906 0x1b800074e50003002e000057d7000e002b1f00583a0019002e1200585e00130041a50031a5001a004802003202001a004d5e00320400150047e7003333001a00481d0032ea0001004d650033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2561 : Good s t2561 := Bundle.recover ready fiveMask_ok wiredM19R9S0 35 (by decide) t2561 q848 (by decide +kernel) (by decide +kernel)
lemma q2562 : Good s t2562 := shift hs t2562 34393292803 0x19b40074e500030029760057d7000e002a0000583a0019002d1800585e0013003fd00031a5001a0040db003202001a00458e0032040015004620003333001a0046270032ea0001004bb90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2563 : Good s t2563 := Bundle.recover ready fiveMask_ok wiredM19R15S0 5 (by decide) t2563 q840 (by decide +kernel) (by decide +kernel)
lemma q2564 : Good s t2564 := Bundle.recover ready fiveMask_ok wiredM19R24S0 0 (by decide) t2564 q1186 (by decide +kernel) (by decide +kernel)
lemma q2565 : Good s t2565 := Bundle.recover ready fiveMask_ok wiredM19R24S0 5 (by decide) t2565 q1187 (by decide +kernel) (by decide +kernel)
lemma q2566 : Good s t2566 := Bundle.recover ready fiveMask_ok wiredM19R24S0 10 (by decide) t2566 q725 (by decide +kernel) (by decide +kernel)
lemma q2567 : Good s t2567 := Bundle.recover ready fiveMask_ok wiredM19R24S0 15 (by decide) t2567 q723 (by decide +kernel) (by decide +kernel)
lemma q2568 : Good s t2568 := Bundle.recover ready fiveMask_ok wiredM19R24S0 20 (by decide) t2568 q615 (by decide +kernel) (by decide +kernel)
lemma q2569 : Good s t2569 := Bundle.recover ready fiveMask_ok wiredM19R24S0 25 (by decide) t2569 q607 (by decide +kernel) (by decide +kernel)
lemma q2570 : Good s t2570 := Bundle.recover ready fiveMask_ok wiredM19R24S0 30 (by decide) t2570 q500 (by decide +kernel) (by decide +kernel)
lemma q2571 : Good s t2571 := Bundle.recover ready fiveMask_ok wiredM19R24S0 35 (by decide) t2571 q501 (by decide +kernel) (by decide +kernel)
lemma q2572 : Good s t2572 := Bundle.recover ready fiveMask_ok wiredM19R24S0 40 (by decide) t2572 q365 (by decide +kernel) (by decide +kernel)
lemma q2573 : Good s t2573 := Bundle.recover ready fiveMask_ok wiredM19R24S0 45 (by decide) t2573 q367 (by decide +kernel) (by decide +kernel)
lemma q2574 : Good s t2574 := Bundle.recover ready fiveMask_ok wiredM19R24S0 50 (by decide) t2574 q253 (by decide +kernel) (by decide +kernel)
def cells44 : List ℕ := [rawCell2816, rawCell2817, rawCell2818, rawCell2819, rawCell2820, rawCell2821, rawCell2822, rawCell2823, rawCell2824, rawCell2825, rawCell2826, rawCell2827, rawCell2828, rawCell2829, rawCell2830, rawCell2831, rawCell2832, rawCell2833, rawCell2834, rawCell2835, rawCell2836, rawCell2837, rawCell2838, rawCell2839, rawCell2840, rawCell2841, rawCell2842, rawCell2843, rawCell2844, rawCell2845, rawCell2846, rawCell2847, rawCell2848, rawCell2849, rawCell2850, rawCell2851, rawCell2852, rawCell2853, rawCell2854, rawCell2855, rawCell2856, rawCell2857, rawCell2858, rawCell2859, rawCell2860, rawCell2861, rawCell2862, rawCell2863, rawCell2864, rawCell2865, rawCell2866, rawCell2867, rawCell2868, rawCell2869, rawCell2870, rawCell2871, rawCell2872, rawCell2873, rawCell2874, rawCell2875, rawCell2876, rawCell2877, rawCell2878, rawCell2879]
def group44 : Short.Bucket s stream stride := ⟨cells44,by decide +kernel,directPush (x:=rawCell2816) (by decide +kernel) q2512 (directPush (x:=rawCell2817) (by decide +kernel) q2513 (directPush (x:=rawCell2818) (by decide +kernel) q2514 (directPush (x:=rawCell2819) (by decide +kernel) q2515 (directPush (x:=rawCell2820) (by decide +kernel) q2516 (directPush (x:=rawCell2821) (by decide +kernel) q2517 (directPush (x:=rawCell2822) (by decide +kernel) q2518 (directPush (x:=rawCell2823) (by decide +kernel) q2519 (directPush (x:=rawCell2824) (by decide +kernel) q2520 (directPush (x:=rawCell2825) (by decide +kernel) q2521 (directPush (x:=rawCell2826) (by decide +kernel) q2522 (directPush (x:=rawCell2827) (by decide +kernel) q2523 (directPush (x:=rawCell2828) (by decide +kernel) q2524 (directPush (x:=rawCell2829) (by decide +kernel) q2525 (directPush (x:=rawCell2830) (by decide +kernel) q2526 (directPush (x:=rawCell2831) (by decide +kernel) q2527 (directPush (x:=rawCell2832) (by decide +kernel) q2528 (directPush (x:=rawCell2833) (by decide +kernel) q2529 (directPush (x:=rawCell2834) (by decide +kernel) q2530 (directPush (x:=rawCell2835) (by decide +kernel) q2531 (directPush (x:=rawCell2836) (by decide +kernel) q2532 (directPush (x:=rawCell2837) (by decide +kernel) q2533 (directPush (x:=rawCell2838) (by decide +kernel) q2534 (directPush (x:=rawCell2839) (by decide +kernel) q2535 (directPush (x:=rawCell2840) (by decide +kernel) q2536 (directPush (x:=rawCell2841) (by decide +kernel) q2537 (directPush (x:=rawCell2842) (by decide +kernel) q2538 (directPush (x:=rawCell2843) (by decide +kernel) q2539 (directPush (x:=rawCell2844) (by decide +kernel) q2540 (directPush (x:=rawCell2845) (by decide +kernel) q2541 (directPush (x:=rawCell2846) (by decide +kernel) q2542 (directPush (x:=rawCell2847) (by decide +kernel) q2543 (directPush (x:=rawCell2848) (by decide +kernel) q2544 (directPush (x:=rawCell2849) (by decide +kernel) q2545 (directPush (x:=rawCell2850) (by decide +kernel) q2546 (directPush (x:=rawCell2851) (by decide +kernel) q2547 (directPush (x:=rawCell2852) (by decide +kernel) q2548 (directPush (x:=rawCell2853) (by decide +kernel) q2549 (directPush (x:=rawCell2854) (by decide +kernel) q2550 (directPush (x:=rawCell2855) (by decide +kernel) p304 (directPush (x:=rawCell2856) (by decide +kernel) q2551 (directPush (x:=rawCell2857) (by decide +kernel) q2552 (directPush (x:=rawCell2858) (by decide +kernel) q2553 (directPush (x:=rawCell2859) (by decide +kernel) q2554 (directPush (x:=rawCell2860) (by decide +kernel) q2555 (directPush (x:=rawCell2861) (by decide +kernel) q2556 (directPush (x:=rawCell2862) (by decide +kernel) q2557 (directPush (x:=rawCell2863) (by decide +kernel) q2558 (directPush (x:=rawCell2864) (by decide +kernel) q2559 (directPush (x:=rawCell2865) (by decide +kernel) q2560 (directPush (x:=rawCell2866) (by decide +kernel) q2561 (directPush (x:=rawCell2867) (by decide +kernel) q2562 (directPush (x:=rawCell2868) (by decide +kernel) q2563 (directPush (x:=rawCell2869) (by decide +kernel) q2564 (directPush (x:=rawCell2870) (by decide +kernel) q2565 (directPush (x:=rawCell2871) (by decide +kernel) q2566 (directPush (x:=rawCell2872) (by decide +kernel) q2567 (directPush (x:=rawCell2873) (by decide +kernel) q2568 (directPush (x:=rawCell2874) (by decide +kernel) q2569 (directPush (x:=rawCell2875) (by decide +kernel) q2570 (directPush (x:=rawCell2876) (by decide +kernel) q2571 (directPush (x:=rawCell2877) (by decide +kernel) q2572 (directPush (x:=rawCell2878) (by decide +kernel) q2573 (directPush (x:=rawCell2879) (by decide +kernel) q2574 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q2575 : Good s t2575 := Bundle.recover ready fiveMask_ok wiredM19R24S0 55 (by decide) t2575 p69 (by decide +kernel) (by decide +kernel)
lemma q2576 : Good s t2576 := Bundle.recover ready fiveMask_ok wiredM19R24S1 0 (by decide) t2576 p90 (by decide +kernel) (by decide +kernel)
lemma q2577 : Good s t2577 := Bundle.recover ready fiveMask_ok wiredM19R24S1 5 (by decide) t2577 p105 (by decide +kernel) (by decide +kernel)
lemma q2578 : Good s t2578 := Bundle.recover ready fiveMask_ok wiredM19R24S1 10 (by decide) t2578 q1055 (by decide +kernel) (by decide +kernel)
lemma q2579 : Good s t2579 := Bundle.recover ready fiveMask_ok wiredM19R24S1 15 (by decide) t2579 q1056 (by decide +kernel) (by decide +kernel)
lemma q2580 : Good s t2580 := Bundle.recover ready fiveMask_ok wiredM19R24S1 20 (by decide) t2580 q617 (by decide +kernel) (by decide +kernel)
lemma q2581 : Good s t2581 := Bundle.recover ready fiveMask_ok wiredM19R24S1 25 (by decide) t2581 q618 (by decide +kernel) (by decide +kernel)
lemma q2582 : Good s t2582 := Bundle.recover ready fiveMask_ok wiredM19R24S1 30 (by decide) t2582 q619 (by decide +kernel) (by decide +kernel)
lemma q2583 : Good s t2583 := Bundle.recover ready fiveMask_ok wiredM19R24S1 35 (by decide) t2583 q620 (by decide +kernel) (by decide +kernel)
lemma q2584 : Good s t2584 := Bundle.recover ready fiveMask_ok wiredM19R24S1 40 (by decide) t2584 q621 (by decide +kernel) (by decide +kernel)
lemma q2585 : Good s t2585 := Bundle.recover ready fiveMask_ok wiredM19R24S1 45 (by decide) t2585 q622 (by decide +kernel) (by decide +kernel)
lemma q2586 : Good s t2586 := Bundle.recover ready fiveMask_ok wiredM19R24S1 50 (by decide) t2586 q623 (by decide +kernel) (by decide +kernel)
lemma q2587 : Good s t2587 := Bundle.recover ready fiveMask_ok wiredM19R24S1 55 (by decide) t2587 q624 (by decide +kernel) (by decide +kernel)
lemma q2588 : Good s t2588 := Bundle.recover ready fiveMask_ok wiredM19R24S2 0 (by decide) t2588 q625 (by decide +kernel) (by decide +kernel)
lemma q2589 : Good s t2589 := Bundle.recover ready fiveMask_ok wiredM19R24S2 5 (by decide) t2589 q626 (by decide +kernel) (by decide +kernel)
lemma q2590 : Good s t2590 := Bundle.recover ready fiveMask_ok wiredM19R24S2 10 (by decide) t2590 p141 (by decide +kernel) (by decide +kernel)
lemma q2591 : Good s t2591 := Bundle.recover ready fiveMask_ok wiredM19R24S2 15 (by decide) t2591 q627 (by decide +kernel) (by decide +kernel)
lemma q2592 : Good s t2592 := Bundle.recover ready fiveMask_ok wiredM19R24S2 20 (by decide) t2592 p142 (by decide +kernel) (by decide +kernel)
lemma q2593 : Good s t2593 := Bundle.recover ready fiveMask_ok wiredM19R24S2 25 (by decide) t2593 p144 (by decide +kernel) (by decide +kernel)
lemma q2594 : Good s t2594 := Bundle.recover ready fiveMask_ok wiredM19R24S2 30 (by decide) t2594 q628 (by decide +kernel) (by decide +kernel)
lemma q2595 : Good s t2595 := Bundle.recover ready fiveMask_ok wiredM19R24S2 35 (by decide) t2595 p108 (by decide +kernel) (by decide +kernel)
lemma q2596 : Good s t2596 := Bundle.recover ready fiveMask_ok wiredM19R24S2 40 (by decide) t2596 p143 (by decide +kernel) (by decide +kernel)
lemma q2597 : Good s t2597 := Bundle.recover ready fiveMask_ok wiredM19R24S2 45 (by decide) t2597 p145 (by decide +kernel) (by decide +kernel)
lemma q2598 : Good s t2598 := Bundle.recover ready fiveMask_ok wiredM19R24S2 50 (by decide) t2598 p146 (by decide +kernel) (by decide +kernel)
lemma q2599 : Good s t2599 := Bundle.recover ready fiveMask_ok wiredM19R24S2 55 (by decide) t2599 p147 (by decide +kernel) (by decide +kernel)
lemma q2600 : Good s t2600 := shift hs t2600 1099578736642 0x14f70074e5000300238c0057d7000e00241f00583a001900278200585e001300381b0031a5001a0038bf003202001a003c1f0032040015003c0e003333001a003c360032ea00010040ab0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2601 : Good s t2601 := shift hs t2601 1099578736673 0x12000074e50003001fd50057d7000e00240800583a001900241f00585e00130035580031a5001a00387d003202001a0038bf0032040015003c2f003333001a003c0e0032ea0001003c360033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2602 : Good s t2602 := shift hs t2602 1099578736704 0x15cd0074e5000300237c0057d7000e0027c700583a001900240800585e001300380f0031a5001a003bae003202001a00387d0032040015004095003333001a003c2f0032ea0001003c0e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2603 : Good s t2603 := shift hs t2603 1099578736672 0xfe90074e500080011760057d700050011f40057fa001c0015cd00583a000900120000585e00120020c100323f00150026a2003192000a0023b0003290000f001f180031f4001800237c003202000d001fd5003204001a00235d0032a900070023bc00321e0005001f7700324800020027c700333300160024080032ea000d00241f0033b6000d0037f20016ab001800380f0012d8001700355800130d000f003bae0017b8000900387d0013d100130038bf0017f60013003bdb0017f4001b0038ac0013bb0013003899001826001400409500235e0005003c2f001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2604 : Good s t2604 := shift hs t2604 1099578736672 0x1a5800587b00100011760057d7000a0011f40057fa00180015cd00583a001700120000585e000a0025e900349f00070020c100323f00120025f70031ac001d00261f0031a800030026a200319200120028ef0031cd00090026580031ba0012001eb70031a60018001ead0031a5000d0023040031db0019001f380031f900020023b0003290001e001f180031f4000f00237c0032020016001fd5003204001000235d0032a900030023bc00321e000d001f7700324800180027c700333300080024080032ea000d00241f0033b6001d0037f20016ab000600380200127c00030035950012fc000600380f0012d8001200355800130d0017003b74001a5b000900383d0015e2001b003847001a89000200387d0013d100020038bf0017f6000b003bdb0017f400010038ac0013bb0003003899001826000b00409500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2605 : Good s t2605 := shift hs t2605 1099578737665 0x116f0074e50003001fa60057d7000e001f7700583a001900244f00585e00130038380031a5001a0035c1003202001a00388c00320400150038ac003333001a0038990032ea0001003bf50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2606 : Good s t2606 := shift hs t2606 1099578737696 0x11f40074e50003001f180057d7000e0023bc00583a0019001f7700585e00130038290031a5001a00385a003202001a0035c10032040015003bdb003333001a0038ac0032ea00010038990033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2607 : Good s t2607 := shift hs t2607 1099578737664 0xf360074e500080011390057d700050014af0057fa001c0011f400583a000900116f00585e0012001ce300323f0015002980003192000a002586003290000f0025ba0031f40018001f18003202000d001fa6003204001a0028cd0032a9000700235d00321e00050023eb00324800020023bc0033330016001f770032ea000d00244f0033b6000d0037d20016ab00180038290012d8001700383800130d000f00385a0017b800090035c10013d1001300388c0017f60013003bca0017f4001b0038aa0013bb0013003bfe0018260014003bdb00235e00050038ac001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2608 : Good s t2608 := shift hs t2608 1099578737664 0x18d600587b00100011390057d7000a0014af0057fa00180011f400583a001700116f00585e000a00221500349f0007001ce300323f00120026460031ac001d0026880031a8000300298000319200120026a20031cd00090026d40031ba0012001efb0031a6001800231e0031a5000d001ead0031db0019001f1c0031f90002002586003290001e0025ba0031f4000f001f180032020016001fa600320400100028cd0032a9000300235d00321e000d0023eb00324800180023bc0033330008001f770032ea000d00244f0033b6001d0037d20016ab000600352400127c00030035330012fc00060038290012d8001200383800130d001700380f001a5b00090035580015e2001b00381b001a8900020035c10013d1000200388c0017f6000b003bca0017f400010038aa0013bb0003003bfe001826000b003bdb00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2609 : Good s t2609 := shift hs t2609 1099578738688 0x14af0074e500030025ba0057d7000e00235d00583a00190023eb00585e0013003c090031a5001a0038b6003202001a0038bc0032040015003bca003333001a0038aa0032ea0001003bfe0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2610 : Good s t2610 := shift hs t2610 1099578737664 0xf360074e500020011790057e4001c0011390057d700040014af0057fa001b0011f400583a001600116f00585e000d00221500349f0015001ce300323f000a0026460031ac000a0029800031920015001efb0031a60018001ead0031db0005001f1c0031f9000200258600329000130025ba0031f40009001f180032020018001fa600320400110028cd0032a9001400235d00321e00020023eb003248000c0023bc0033330006001f770032ea000b00244f0033b6000b0037d20016ab0007003c090016fc001800380f001a5b001b0035580015e2001300381b001a8900140038b600139a00180038bc001397001100385a0017b8000e0035c10013d1000b00388c0017f6000b003bca0017f4001c0038aa0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2611 : Good s t2611 := Bundle.recover ready fiveMask_ok wiredM19R24S3 0 (by decide) t2611 q1115 (by decide +kernel) (by decide +kernel)
lemma q2612 : Good s t2612 := Bundle.recover ready fiveMask_ok wiredM19R24S3 5 (by decide) t2612 p148 (by decide +kernel) (by decide +kernel)
lemma q2613 : Good s t2613 := Bundle.recover ready fiveMask_ok wiredM19R24S3 10 (by decide) t2613 p149 (by decide +kernel) (by decide +kernel)
lemma q2614 : Good s t2614 := Bundle.recover ready fiveMask_ok wiredM19R24S3 15 (by decide) t2614 p150 (by decide +kernel) (by decide +kernel)
lemma q2615 : Good s t2615 := shift hs t2615 1099578769409 0x11530074e500030023970057d7000e001fd500583a001900238c00585e00130035330031a5001a0038a8003202001a003bff003204001500387d003333001a0038bf0032ea0001003c1f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2616 : Good s t2616 := shift hs t2616 1099578769440 0x11760074e500030023b00057d7000e00237c00583a0019001fd500585e00130035240031a5001a003bc0003202001a0038a80032040015003bae003333001a00387d0032ea00010038bf0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2617 : Good s t2617 := shift hs t2617 1099578769408 0xf2a0074e500080015740057d700050011390057fa001c00117600583a000900115300585e0012001c6500323f0015002688003192000a0028ff003290000f0025860031f400180023b0003202000d002397003204001a0025ba0032a90007001f1800321e0005001fa6003248000200237c0033330016001fd50032ea000d00238c0033b6000d003b5e0016ab00180035240012d8001700353300130d000f003bc00017b800090038a80013d10013003bff0017f6001300385a0017f4001b0035c10013bb001300388c0018260014003bae00235e000500387d001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2618 : Good s t2618 := shift hs t2618 1099578769408 0x18ed00587b00100015740057d7000a0011390057fa001800117600583a001700115300585e000a00219e00349f0007001c6500323f00120026520031ac001d002a890031a80003002688003192001200261f0031cd00090026900031ba001200238e0031a60018001efb0031a5000d001eb70031db0019001fc20031f900020028ff003290001e0025860031f4000f0023b0003202001600239700320400100025ba0032a90003001f1800321e000d001fa6003248001800237c0033330008001fd50032ea000d00238c0033b6001d003b5e0016ab000600382600127c00030038530012fc00060035240012d8001200353300130d0017003802001a5b00090035950015e2001b00383a001a8900020038a80013d10002003bff0017f6000b00385a0017f400010035c10013bb000300388c001826000b003bae00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2619 : Good s t2619 := shift hs t2619 1099578770432 0x11390074e500030025860057d7000e001f1800583a0019001fa600585e00130038700031a5001a0038b3003202001a0038a0003204001500385a003333001a0035c10032ea000100388c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2620 : Good s t2620 := shift hs t2620 1099578769408 0xf2a0074e500020011720057e4001c0015740057d700040011390057fa001b00117600583a001600115300585e000d00219e00349f0015001c6500323f000a0026520031ac000a002688003192001500238e0031a60018001eb70031db0005001fc20031f900020028ff00329000130025860031f400090023b0003202001800239700320400110025ba0032a90014001f1800321e0002001fa6003248000c00237c0033330006001fd50032ea000b00238c0033b6000b003b5e0016ab00070038700016fc0018003802001a5b001b0035950015e2001300383a001a8900140038b300139a00180038a00013970011003bc00017b8000e0038a80013d1000b003bff0017f6000b00385a0017f4001c0035c10013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2621 : Good s t2621 := Bundle.recover ready fiveMask_ok wiredM19R24S3 20 (by decide) t2621 q1127 (by decide +kernel) (by decide +kernel)
lemma q2622 : Good s t2622 := Bundle.recover ready fiveMask_ok wiredM19R24S3 25 (by decide) t2622 p151 (by decide +kernel) (by decide +kernel)
lemma q2623 : Good s t2623 := shift hs t2623 1099578802176 0x15740074e500030028ff0057d7000e0023b000583a001900239700585e00130038970031a5001a003c48003202001a003c650032040015003bc0003333001a0038a80032ea0001003bff0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2624 : Good s t2624 := Bundle.recover ready fiveMask_ok wiredM19R24S3 30 (by decide) t2624 q1174 (by decide +kernel) (by decide +kernel)
lemma q2625 : Good s t2625 := Bundle.recover ready fiveMask_ok wiredM19R24S3 35 (by decide) t2625 q1176 (by decide +kernel) (by decide +kernel)
lemma q2626 : Good s t2626 := Bundle.recover ready fiveMask_ok wiredM19R24S3 40 (by decide) t2626 q1193 (by decide +kernel) (by decide +kernel)
lemma q2627 : Good s t2627 := Bundle.recover ready fiveMask_ok wiredM19R24S3 45 (by decide) t2627 p153 (by decide +kernel) (by decide +kernel)
lemma q2628 : Good s t2628 := shift hs t2628 1099579785217 0x11900074e50003001fc20057d7000e001f3800583a001900237900585e00130038420031a5001a003595003202001a00383a003204001500383d003333001a0038470032ea0001003bc80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2629 : Good s t2629 := shift hs t2629 1099579785248 0x11a90074e50003001eb70057d7000e00230400583a0019001f3800585e001300382a0031a5001a003802003202001a0035950032040015003b74003333001a00383d0032ea00010038470033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2630 : Good s t2630 := shift hs t2630 1099579785216 0xf950074e500080011720057d700050011790057fa001c0011a900583a000900119000585e0012001c9200323f0015002646003192000a00238e003290000f001efb0031f40018001eb7003202000d001fc2003204001a00231e0032a90007001ead00321e0005001f1c00324800020023040033330016001f380032ea000d0023790033b6000d003b430016ab001800382a0012d8001700384200130d000f0038020017b800090035950013d1001300383a0017f6001300380f0017f4001b0035580013bb001300381b0018260014003b7400235e000500383d001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2631 : Good s t2631 := shift hs t2631 1099579785216 0x1acd00587b00100011720057d7000a0011790057fa00180011a900583a001700119000585e000a00222300349f0007001c9200323f001200295e0031ac001d0026520031a8000300264600319200120025f70031cd00090026980031ba00120022e50031a6001800232e0031a5000d00233c0031db00190023b80031f9000200238e003290001e001efb0031f4000f001eb70032020016001fc2003204001000231e0032a90003001ead00321e000d001f1c00324800180023040033330008001f380032ea000d0023790033b6001d003b430016ab00060037f200127c000300382b0012fc000600382a0012d8001200384200130d0017003b50001a5b00090038800015e2001b003ba6001a8900020035950013d1000200383a0017f6000b00380f0017f400010035580013bb000300381b001826000b003b7400235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2632 : Good s t2632 := shift hs t2632 1099579786240 0x11790074e50003001efb0057d7000e001ead00583a0019001f1c00585e0013003b520031a5001a003524003202001a003533003204001500380f003333001a0035580032ea000100381b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2633 : Good s t2633 := shift hs t2633 1099579785216 0xf950074e500020015250057e4001c0011720057d700040011790057fa001b0011a900583a001600119000585e000d00222300349f0015001c9200323f000a00295e0031ac000a00264600319200150022e50031a6001800233c0031db00050023b80031f9000200238e0032900013001efb0031f40009001eb70032020018001fc2003204001100231e0032a90014001ead00321e0002001f1c003248000c0023040033330006001f380032ea000b0023790033b6000b003b430016ab0007003b520016fc0018003b50001a5b001b0038800015e20013003ba6001a89001400352400139a001800353300139700110038020017b8000e0035950013d1000b00383a0017f6000b00380f0017f4001c0035580013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2634 : Good s t2634 := Bundle.recover ready fiveMask_ok wiredM19R24S3 50 (by decide) t2634 p160 (by decide +kernel) (by decide +kernel)
lemma q2635 : Good s t2635 := Bundle.recover ready fiveMask_ok wiredM19R24S3 55 (by decide) t2635 p163 (by decide +kernel) (by decide +kernel)
lemma q2636 : Good s t2636 := Bundle.recover ready fiveMask_ok wiredM19R24S4 0 (by decide) t2636 p165 (by decide +kernel) (by decide +kernel)
lemma q2637 : Good s t2637 := shift hs t2637 1099579817984 0x11720074e5000300238e0057d7000e001eb700583a0019001fc200585e00130037d20031a5001a003826003202001a0038530032040015003802003333001a0035950032ea000100383a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2638 : Good s t2638 := Bundle.recover ready fiveMask_ok wiredM19R24S4 5 (by decide) t2638 p167 (by decide +kernel) (by decide +kernel)
def cells45 : List ℕ := [rawCell2880, rawCell2881, rawCell2882, rawCell2883, rawCell2884, rawCell2885, rawCell2886, rawCell2887, rawCell2888, rawCell2889, rawCell2890, rawCell2891, rawCell2892, rawCell2893, rawCell2894, rawCell2895, rawCell2896, rawCell2897, rawCell2898, rawCell2899, rawCell2900, rawCell2901, rawCell2902, rawCell2903, rawCell2904, rawCell2905, rawCell2906, rawCell2907, rawCell2908, rawCell2909, rawCell2910, rawCell2911, rawCell2912, rawCell2913, rawCell2914, rawCell2915, rawCell2916, rawCell2917, rawCell2918, rawCell2919, rawCell2920, rawCell2921, rawCell2922, rawCell2923, rawCell2924, rawCell2925, rawCell2926, rawCell2927, rawCell2928, rawCell2929, rawCell2930, rawCell2931, rawCell2932, rawCell2933, rawCell2934, rawCell2935, rawCell2936, rawCell2937, rawCell2938, rawCell2939, rawCell2940, rawCell2941, rawCell2942, rawCell2943]
def group45 : Short.Bucket s stream stride := ⟨cells45,by decide +kernel,directPush (x:=rawCell2880) (by decide +kernel) q2575 (directPush (x:=rawCell2881) (by decide +kernel) q2576 (directPush (x:=rawCell2882) (by decide +kernel) q2577 (directPush (x:=rawCell2883) (by decide +kernel) q2578 (directPush (x:=rawCell2884) (by decide +kernel) q2579 (directPush (x:=rawCell2885) (by decide +kernel) q2580 (directPush (x:=rawCell2886) (by decide +kernel) q2581 (directPush (x:=rawCell2887) (by decide +kernel) q2582 (directPush (x:=rawCell2888) (by decide +kernel) q2583 (directPush (x:=rawCell2889) (by decide +kernel) q2584 (directPush (x:=rawCell2890) (by decide +kernel) q2585 (directPush (x:=rawCell2891) (by decide +kernel) q2586 (directPush (x:=rawCell2892) (by decide +kernel) q2587 (directPush (x:=rawCell2893) (by decide +kernel) q2588 (directPush (x:=rawCell2894) (by decide +kernel) q2589 (directPush (x:=rawCell2895) (by decide +kernel) q2590 (directPush (x:=rawCell2896) (by decide +kernel) q2591 (directPush (x:=rawCell2897) (by decide +kernel) q2592 (directPush (x:=rawCell2898) (by decide +kernel) q2593 (directPush (x:=rawCell2899) (by decide +kernel) q2594 (directPush (x:=rawCell2900) (by decide +kernel) q2595 (directPush (x:=rawCell2901) (by decide +kernel) q2596 (directPush (x:=rawCell2902) (by decide +kernel) q2597 (directPush (x:=rawCell2903) (by decide +kernel) q2598 (directPush (x:=rawCell2904) (by decide +kernel) q2599 (directPush (x:=rawCell2905) (by decide +kernel) q2600 (directPush (x:=rawCell2906) (by decide +kernel) q2601 (directPush (x:=rawCell2907) (by decide +kernel) q2602 (directPush (x:=rawCell2908) (by decide +kernel) q2603 (directPush (x:=rawCell2909) (by decide +kernel) q2604 (directPush (x:=rawCell2910) (by decide +kernel) q2605 (directPush (x:=rawCell2911) (by decide +kernel) q2606 (directPush (x:=rawCell2912) (by decide +kernel) q2607 (directPush (x:=rawCell2913) (by decide +kernel) q2608 (directPush (x:=rawCell2914) (by decide +kernel) q2609 (directPush (x:=rawCell2915) (by decide +kernel) q2610 (directPush (x:=rawCell2916) (by decide +kernel) q2611 (directPush (x:=rawCell2917) (by decide +kernel) q2612 (directPush (x:=rawCell2918) (by decide +kernel) q2613 (directPush (x:=rawCell2919) (by decide +kernel) q2614 (directPush (x:=rawCell2920) (by decide +kernel) q2615 (directPush (x:=rawCell2921) (by decide +kernel) q2616 (directPush (x:=rawCell2922) (by decide +kernel) q2617 (directPush (x:=rawCell2923) (by decide +kernel) q2618 (directPush (x:=rawCell2924) (by decide +kernel) q2619 (directPush (x:=rawCell2925) (by decide +kernel) q2620 (directPush (x:=rawCell2926) (by decide +kernel) q2621 (directPush (x:=rawCell2927) (by decide +kernel) q2622 (directPush (x:=rawCell2928) (by decide +kernel) q2623 (directPush (x:=rawCell2929) (by decide +kernel) q2624 (directPush (x:=rawCell2930) (by decide +kernel) q2625 (directPush (x:=rawCell2931) (by decide +kernel) q2626 (directPush (x:=rawCell2932) (by decide +kernel) q2627 (directPush (x:=rawCell2933) (by decide +kernel) q2628 (directPush (x:=rawCell2934) (by decide +kernel) q2629 (directPush (x:=rawCell2935) (by decide +kernel) q2630 (directPush (x:=rawCell2936) (by decide +kernel) q2631 (directPush (x:=rawCell2937) (by decide +kernel) q2632 (directPush (x:=rawCell2938) (by decide +kernel) q2633 (directPush (x:=rawCell2939) (by decide +kernel) q2634 (directPush (x:=rawCell2940) (by decide +kernel) q2635 (directPush (x:=rawCell2941) (by decide +kernel) q2636 (directPush (x:=rawCell2942) (by decide +kernel) q2637 (directPush (x:=rawCell2943) (by decide +kernel) q2638 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q2639 : Good s t2639 := Bundle.recover ready fiveMask_ok wiredM19R24S4 10 (by decide) t2639 p168 (by decide +kernel) (by decide +kernel)
lemma q2640 : Good s t2640 := Bundle.recover ready fiveMask_ok wiredM19R24S4 15 (by decide) t2640 p169 (by decide +kernel) (by decide +kernel)
lemma q2641 : Good s t2641 := Bundle.recover ready fiveMask_ok wiredM19R24S4 20 (by decide) t2641 p172 (by decide +kernel) (by decide +kernel)
lemma q2642 : Good s t2642 := Bundle.recover ready fiveMask_ok wiredM19R24S4 25 (by decide) t2642 p174 (by decide +kernel) (by decide +kernel)
lemma q2643 : Good s t2643 := Bundle.recover ready fiveMask_ok wiredM19R24S4 30 (by decide) t2643 p176 (by decide +kernel) (by decide +kernel)
lemma q2644 : Good s t2644 := shift hs t2644 1099580833792 0x15250074e500030022e50057d7000e00233c00583a00190023b800585e0013003b3d0031a5001a0037f2003202001a00382b0032040015003b50003333001a0038800032ea0001003ba60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2645 : Good s t2645 := Bundle.recover ready fiveMask_ok wiredM19R24S4 35 (by decide) t2645 p178 (by decide +kernel) (by decide +kernel)
lemma q2646 : Good s t2646 := Bundle.recover ready fiveMask_ok wiredM19R24S4 40 (by decide) t2646 p179 (by decide +kernel) (by decide +kernel)
lemma q2647 : Good s t2647 := Bundle.recover ready fiveMask_ok wiredM19R24S4 45 (by decide) t2647 p180 (by decide +kernel) (by decide +kernel)
lemma q2648 : Good s t2648 := Bundle.recover ready fiveMask_ok wiredM19R24S4 50 (by decide) t2648 p181 (by decide +kernel) (by decide +kernel)
lemma q2649 : Good s t2649 := Bundle.recover ready fiveMask_ok wiredM19R24S4 55 (by decide) t2649 p182 (by decide +kernel) (by decide +kernel)
lemma q2650 : Good s t2650 := Bundle.recover ready fiveMask_ok wiredM19R24S5 0 (by decide) t2650 p183 (by decide +kernel) (by decide +kernel)
lemma q2651 : Good s t2651 := Bundle.recover ready fiveMask_ok wiredM19R24S5 5 (by decide) t2651 p184 (by decide +kernel) (by decide +kernel)
lemma q2652 : Good s t2652 := Bundle.recover ready fiveMask_ok wiredM19R24S5 10 (by decide) t2652 p187 (by decide +kernel) (by decide +kernel)
lemma q2653 : Good s t2653 := Bundle.recover ready fiveMask_ok wiredM19R24S5 15 (by decide) t2653 p188 (by decide +kernel) (by decide +kernel)
lemma q2654 : Good s t2654 := Bundle.recover ready fiveMask_ok wiredM19R24S5 20 (by decide) t2654 p204 (by decide +kernel) (by decide +kernel)
lemma q2655 : Good s t2655 := Bundle.recover ready fiveMask_ok wiredM19R24S5 25 (by decide) t2655 p205 (by decide +kernel) (by decide +kernel)
lemma q2656 : Good s t2656 := Bundle.recover ready fiveMask_ok wiredM19R24S5 30 (by decide) t2656 p206 (by decide +kernel) (by decide +kernel)
lemma q2657 : Good s t2657 := shift hs t2657 1099612291073 0x18e20074e500030026900057d7000e00265800583a00190029b300585e00130039660031a5001a0039c3003202001a003d2f0032040015003d85003333001a003d340032ea00010041430033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2658 : Good s t2658 := shift hs t2658 1099612291104 0x1a580074e5000300261f0057d7000e0028ef00583a001900265800585e00130039b10031a5001a003cf7003202001a0039c30032040015004129003333001a003d850032ea0001003d340033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2659 : Good s t2659 := shift hs t2659 1099612291072 0x173f0074e500080018ed0057d700050018d60057fa001c001a5800583a00090018e200585e001200275800323f0015002ec3003192000a002a89003290000f0026880031f4001800261f003202000d002690003204001a0029800032a900070026a200321e00050026d400324800020028ef00333300160026580032ea000d0029b30033b6000d003c720016ab00180039b10012d8001700396600130d000f003cf70017b800090039c30013d10013003d2f0017f60013003d110017f4001b0039fe0013bb0013003d1d001826001400412900235e0005003d85001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2660 : Good s t2660 := shift hs t2660 1099612291072 0x323700587b00100018ed0057d7000a0018d60057fa0018001a5800583a00170018e200585e000a002b9c00349f000700275800323f0012002ea00031ac001d002fa80031a80003002ec30031920012002edb0031cd0009002fc80031ba00120026520031a600180026460031a5000d0025f70031db00190026980031f90002002a89003290001e0026880031f4000f00261f003202001600269000320400100029800032a900030026a200321e000d0026d400324800180028ef00333300080026580032ea000d0029b30033b6001d003c720016ab000600397500127c00030039420012fc00060039b10012d8001200396600130d0017003cd2001a5b00090039b40015e2001b003cd7001a8900020039c30013d10002003d2f0017f6000b003d110017f400010039fe0013bb0003003d1d001826000b00412900235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2661 : Good s t2661 := shift hs t2661 1099612292096 0x18d60074e500030026880057d7000e0026a200583a00190026d400585e0013003cb50031a5001a00398f003202001a0039900032040015003d11003333001a0039fe0032ea0001003d1d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2662 : Good s t2662 := shift hs t2662 1099612291072 0x173f0074e50002001acd0057e4001c0018ed0057d700040018d60057fa001b001a5800583a00160018e200585e000d002b9c00349f001500275800323f000a002ea00031ac000a002ec300319200150026520031a600180025f70031db00050026980031f90002002a8900329000130026880031f4000900261f003202001800269000320400110029800032a900140026a200321e00020026d4003248000c0028ef00333300060026580032ea000b0029b30033b6000b003c720016ab0007003cb50016fc0018003cd2001a5b001b0039b40015e20013003cd7001a89001400398f00139a00180039900013970011003cf70017b8000e0039c30013d1000b003d2f0017f6000b003d110017f4001c0039fe0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2663 : Good s t2663 := Bundle.recover ready fiveMask_ok wiredM19R24S5 35 (by decide) t2663 p208 (by decide +kernel) (by decide +kernel)
lemma q2664 : Good s t2664 := Bundle.recover ready fiveMask_ok wiredM19R24S5 40 (by decide) t2664 p209 (by decide +kernel) (by decide +kernel)
lemma q2665 : Good s t2665 := Bundle.recover ready fiveMask_ok wiredM19R24S5 45 (by decide) t2665 p210 (by decide +kernel) (by decide +kernel)
lemma q2666 : Good s t2666 := shift hs t2666 1099612323840 0x18ed0074e50003002a890057d7000e00261f00583a001900269000585e001300397a0031a5001a003d1b003202001a003d040032040015003cf7003333001a0039c30032ea0001003d2f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2667 : Good s t2667 := Bundle.recover ready fiveMask_ok wiredM19R24S5 50 (by decide) t2667 p211 (by decide +kernel) (by decide +kernel)
lemma q2668 : Good s t2668 := Bundle.recover ready fiveMask_ok wiredM19R24S5 55 (by decide) t2668 p212 (by decide +kernel) (by decide +kernel)
lemma q2669 : Good s t2669 := Bundle.recover ready fiveMask_ok wiredM19R24S6 0 (by decide) t2669 p213 (by decide +kernel) (by decide +kernel)
lemma q2670 : Good s t2670 := Bundle.recover ready fiveMask_ok wiredM19R24S6 5 (by decide) t2670 p215 (by decide +kernel) (by decide +kernel)
lemma q2671 : Good s t2671 := Bundle.recover ready fiveMask_ok wiredM19R24S6 10 (by decide) t2671 p216 (by decide +kernel) (by decide +kernel)
lemma q2672 : Good s t2672 := shift hs t2672 1099613339648 0x1acd0074e500030026520057d7000e0025f700583a001900269800585e0013003c9a0031a5001a003975003202001a0039420032040015003cd2003333001a0039b40032ea0001003cd70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2673 : Good s t2673 := Bundle.recover ready fiveMask_ok wiredM19R24S6 15 (by decide) t2673 p218 (by decide +kernel) (by decide +kernel)
lemma q2674 : Good s t2674 := Bundle.recover ready fiveMask_ok wiredM19R24S6 20 (by decide) t2674 q939 (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
