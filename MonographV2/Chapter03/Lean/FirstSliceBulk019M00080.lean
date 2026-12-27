module
public import FirstSliceBulk019M00079
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
noncomputable def rawCell9764 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5557)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8144 : ℕ := Short.expand stream stride rawCell9764
noncomputable def rawCell9765 : ℕ := by
  run_tac
    let w := short (thin 10 0x2b2401c2514e5d32b33d454e2e6ad112d5a496aab16356953aa0c3c541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8145 : ℕ := Short.expand stream stride rawCell9765
noncomputable def rawCell9766 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5559)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8146 : ℕ := Short.expand stream stride rawCell9766
noncomputable def rawCell9767 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5560)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8147 : ℕ := Short.expand stream stride rawCell9767
noncomputable def rawCell9768 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5561)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8148 : ℕ := Short.expand stream stride rawCell9768
noncomputable def rawCell9769 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5562)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8149 : ℕ := Short.expand stream stride rawCell9769
noncomputable def rawCell9770 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5563)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8150 : ℕ := Short.expand stream stride rawCell9770
noncomputable def rawCell9771 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5564)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8151 : ℕ := Short.expand stream stride rawCell9771
noncomputable def rawCell9772 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5565)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8152 : ℕ := Short.expand stream stride rawCell9772
noncomputable def rawCell9773 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5566)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8153 : ℕ := Short.expand stream stride rawCell9773
noncomputable def rawCell9774 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5567)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8154 : ℕ := Short.expand stream stride rawCell9774
noncomputable def rawCell9775 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5568)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8155 : ℕ := Short.expand stream stride rawCell9775
noncomputable def rawCell9776 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1806)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8156 : ℕ := Short.expand stream stride rawCell9776
noncomputable def rawCell9777 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 9776)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8157 : ℕ := Short.expand stream stride rawCell9777
noncomputable def rawCell9778 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5569)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8158 : ℕ := Short.expand stream stride rawCell9778
noncomputable def rawCell9779 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5570)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8159 : ℕ := Short.expand stream stride rawCell9779
noncomputable def rawCell9780 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x8c4e727379250599d710781800722f47ae0000000000000000000000000000000000000000000000,134), (0xe1278e9969c144f4c7a9f4e929c02272fcfba29e0c74e816d41935633443206fa2b2de1a6d87ca88,135), (0x6bda814458bac7031c91cf67c7b75a4711516cfda89f5e19135985c60ef1d06ae63113298a92df26,136), (0x6f784a8cbe95143daa72244556e2fc78f6a90628b122a5270da3912bd4cad91db95a32f3a62ceeab,137), (0xcec2bf0963e7388a52f8efbba262b1cf5dcb20a2b226230f7dc56b1870650ea2d0dcd0dac8f734c1,138), (0xb2f2a8c26764cbc630e485ad1a1f423b0e173516536b69c672f0d7947a923a8f22b45a254158471,139), (0x404883de0d357bc34c462d2642a978ecca92a20d2c10cb70dbab9a65e691a9cf0a10f663e91a16db,140), (0xd1c56c3494ed0891f077838dc84473b75b16391bf27d94afc8e943e10ab8e97d2325e886905f1dbc,141), (0xc2e0590c7c39b648e0f1617dc7a7aa949d020c5326c7bc46660b8c9de16b865179f22d538316cc97,142), (0xd1e99b9a851298426f417e68f544e326fa582e96e1435740d48254fe867959c4cc5e4692137a3158,143), (0x7b0a69b4ecd85f2d25dd3cca633da3ac63b76548e98a62e286ef1d00acdb8c158f5ab343ab37eb8e,144), (0x7930e61af42224da40fbbb4aef7544265e4961446a09da492609067395210f08e3710c12603e0f53,145), (0x25cb940426ab5e4b7029f73b0bc64cd3538b8d9a22a77ef8719470aa1dafb70efe31e982d573a8bd,146), (0x9e88d9ba2623eabb446ff60e4985174d68c1d09ac27b26dde1a48fb8aa709050976ddd7184b70dd4,147), (0xb24c4b6add98b996f7544774f84e53ea444a88f170e3416cc7b9446b3a760ce9a44b1d332c3909ab,148), (0xd894337430490d0330be65f8edbd2a4bfcec39556d71162c2299b82769cdab68298627ed50709778,149), (0xa2369659e26309833b730f6e5811c8f52198e4d42467c4663163bda62af83f98ceb5a144a726b685,150), (0xf000fa6f1040c281ccf7cd4b7d59cd8f52fe0d82c758bedf02a0f9aa79e86ca842dbd22d57b1,151), (0x99f807e50751abb5396a12acb915a657774dd979ad61961ba58bb016e213db528,152)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v1620 : ℕ := Short.expand stream stride rawCell9780
noncomputable def rawCell9781 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 5856)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8160 : ℕ := Short.expand stream stride rawCell9781
noncomputable def rawCell9782 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5746)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8161 : ℕ := Short.expand stream stride rawCell9782
noncomputable def rawCell9783 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5799)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8162 : ℕ := Short.expand stream stride rawCell9783
noncomputable def rawCell9784 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5835)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8163 : ℕ := Short.expand stream stride rawCell9784
noncomputable def rawCell9785 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5837)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8164 : ℕ := Short.expand stream stride rawCell9785
noncomputable def rawCell9786 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x5000000000000000000000000000000000000000000000,22), (0x501600320002a39ae4098000e8000150000000406c00d80000000885013,24), (0xfae73df5948a2e977b65cc88884bdf00060000000000500030000fa5a8f00400701e00000007000,25), (0x3ad8a79cbc573a0003da4746ab5500000000000000000079410bd6c04427f3d779b683010b9f19a5,26), (0x13de618f60e14844f0df8b5f4f478d1b08784,27), (0x800245000090000007800000000024700240030eb00003280000000000000,28), (0xa32b906358905dc00000000000000000000000000000000000000000000000000000000000000000,29), (0xea9f4dde66a71068eeb1221ea0e9c9d20818aa8b544657bf3c0e01b0c1fd3e08eeddda504fb2866c,30), (0x5000c4c75554c7208b56cf182989e6,31), (0x2001e070008800000000000070000000000000000000000000000000028000000000000000000000,32), (0x2e060012000000001e000f2a3c0080000780c0050000340900320c000e00000000000036005800,33), (0x5400e80a007800003840001c06c0010000d80a00001e00c00c8000a0380050000000a78000701e1,34), (0x6c800680000000098011f610a60300002a06801c00c00e1c0e0000000000800000741b001e04001c,35), (0xd2551abafa00064364ae855e03804a2a48000240,36), (0x32000000000000029a000053a00f2800000000002e00023cd2011,37), (0x790cd88dc5b85fd5958e941a4a5f2d40fbd7eb9df64039c15c3ad1572e23360cc41d96e66c400000,40), (0xf7ae1d5da497a1e9d2e6345d34e89a766d933fa72cd659bd20cbbdb69c108c99e0919c975abcf730,41), (0xcc80000000093fd6682b20ceeacb4246bfcd84569927b0f1bd1cb922ecc814654f8e797,42), (0xa6fa294ed0c3aa66515081eac8c5be7176e7395881c7898000000000000000000000000000000000,43), (0x185960d0e7361740007704379c66859e1516a027934f9f88e8e9cfbd5516cce1cba,44), (0x6a610b39b0767f9a600017ace599cfd4e880000000000000000000000,60), (0x3600000000000000000000000000002d400000000000000000000000000016000000,61), (0x280000000000000000000000000000000000000000000000000000000000000000000d0000000000,62), (0x100000000000000000000000004c0000000000000000000000000000000002400000000000000000,65), (0xb800000000000000000000000000000000000000000000000000000000000000000000,66), (0x18000000000000000000001600000000000000000000003a0000000000000000,67), (0xc00000000000,68), (0x12000000000000000000000000007000000000000000000,69), (0x13000000000000000000000000000140000000000000000000000010000000,70), (0xc0000000000000000,71), (0x300000160000000000000000000000000,72), (0x29c9f43a5d7064ec70bd035202aa8000000000000000000000000000000,78), (0x7165df70000098000000000000000000000000000002300,79), (0xd000000000000000000000000000000001900000c80000000000000,80), (0x40000000000000000000000000002400000000000000000000000000000800001e,81), (0x15280bab00260000000000000000000000001d00000000000000000000000000000000000,82), (0xa8000000000000000000000006800c0000000000000000000000000000000000000000,83), (0x12000000000000000000000000080014000000000000000000000000000000,84), (0x38000000000000000000000001600000000000,85), (0x800000000000000000000000000000000000000003800000000000000000000000000,91), (0xa000000000000000000000000000c00000000000000000,92), (0xc0000000000000000,94), (0x1a00000000000000000000000000000000000003200000000000000000000000000,95), (0xa8000000000000000000000000000d000000000000000000000000000000,97), (0x280000000000000000000000000000000000000005400000000000000000000000100000000,98), (0x12c000000000000000d80000000000000000000000000000000000000000000,99), (0x4c00000000000000000000000000000000000004800000000,100), (0x5c00000000000000000000000000004400000000000000000000000000000000000000000000000,101), (0x4800000000000000000000200000000000002c00000000000000000000000000,102), (0x84f5e2508000397a33aa0f5010b03312d7daebc92800030000000000,103), (0x7016073c000000000000000000000000000000000000004c00000000000000000000000000007400,104), (0x18080070000000000000000000000050200d35e000000000000000000000,105), (0x64000000000000000000000000482a01ac00000000000000000000e010031,106), (0x180000000000000000680000000000000000c0000000000000000000000000000000,109), (0x1000000000000000500000000000001c000000000000014000000000000000e800000000,110), (0xb0000000000000000120000000000000080000000000000000000000000000280000000000000000,111), (0x380000000000000000000000d80000000000000680000000000000d80000000000000,112), (0x1700000000000001300000000000000000000000000000002c000000000000010000000000000,113), (0x1d000000000000000000000006000000000000000060000000000000000000000020000000000,114), (0x11000000000000018000000000000015000000000000000078000000000000002600000000000,115), (0x8000000000000001a0000000000000000000005800000000000000540000000000000780000000,116), (0x680000000000000380000000000000c00000000000000048000000000000,117), (0x4c00000000000005400000000000003000000000000001c000000000000000c0,118), (0xa000000000000000000000000000001500000000000000d,119), (0x98000000000000000000000000000000000000000000000000000000000000000000000000000000,133), (0x1000000000020000000000005800000000000000000000000340005400,134), (0x15cf6edcea8ac0700000000000000000000000000000000000000000000000000000000000000000,138), (0x34657e0c000d76cd01c0c6fab00010003771d4003226c56023000177990fd5b3859b000038998e0d,139), (0x14865b1d90006a414506140394381396ef800054000cafc00399,140), (0x1500000000000000000140000000001900002b00000000000000,144), (0x4b75d0000000000000000000000000000000000000000000000000000000000000000000,152)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v1621 : ℕ := Short.expand stream stride rawCell9786
noncomputable def rawCell9787 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 5838)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8165 : ℕ := Short.expand stream stride rawCell9787
noncomputable def rawCell9788 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 855)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8166 : ℕ := Short.expand stream stride rawCell9788
noncomputable def rawCell9789 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5745)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8167 : ℕ := Short.expand stream stride rawCell9789
noncomputable def rawCell9790 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x9000000000000000000000000000000000000000000000,22), (0x4409001c0002e7db7802000058000cb4000000306000900000000cd2c12,24), (0x945a379b3024b9e3ea9a96c4fc74aad001500000000003000a00088524e503800880800001504000,25), (0x2ec16bc24412360003b3f71bc5ab8000000000000000007aa857b8fba2e27be64f6d2606ee7649f3,26), (0xca49c8f1824e8dcd169cbf649de4d2e0c2b8,27), (0x1c0030400017001600600000000001cf0014005ba900002100000000000000,28), (0xdf021bc7b15b0ca00000000000000000000000000000000000000000000000000000000000000000,29), (0xe449b9269246e8f99702011d40282a15278dcc3aa5de8269057e20ee162394885cc17b4675356ab7,30), (0xd0015bdc143c6115646f7eb0c6250a,31), (0x1801b0740060000000000000f000000000000000000000000000000002e000000000000000000000,32), (0x20060010000000000f00347e93a038000a03400600002009002203801600000000000010002c00,33), (0x3c00600e003c00002c80001d05c00e8000d02400001805800180005004006c00e001e7800018045,34), (0x9680030000000007000f280a748180001a02000e058002f0150000088000900000040500080d000b,35), (0x73f805ab120005b567503e8609817063960c83c0,36), (0x600000000000001220000114d32580000000000320002e2f140e,37), (0x47b948846454427dcec78eb1d580db88dc6e8bdba14d50355bd5f033666418039c64f9c577bc0000,40), (0x6f9c0bba09aceefa1973c91e0392d87b1c158b28334c7350412196b7ac7b0241624435222d143c57,41), (0x16600000000085f57a22634da92dc8e6227510d1189c7968b955f22413b4c30d2f8d705b,42), (0x77630370b9231218f10882a102c89b3ea00ef83089c7cc6000000000000000000000000000000000,43), (0x1adc6beb4aa372c00005e8c28918b743150adbbbaab2dd43a5919823699586aea60,44), (0x2f7e35427b90cc84480000a80169a99a8ce80000000000000000000000,60), (0x10000000000000000000000000000037100000000000000000000000000020000000,61), (0xd0000000000000000000000000000000000000000000000000000000000000000000070000000000,62), (0xe8000000000000000000000000040000000000000000000000000000000005000000000000000000,65), (0xb800000000000000000000000000000000000000000000000000000000000000000000,66), (0x60000000000000000000001e00000000000000000000001e0000000000000000,67), (0x1600000000000,68), (0x12000000000000000000000000003400000000000000000,69), (0x600000000000000000000000000038000000000000000000000002e000000,70), (0x100000000000000000,71), (0xa0000070000000000000000000000000,72), (0x652c41c3e876ee72406acc011b616000000000000000000000000000000,78), (0x2bbf5c4900000e80000000000000000000000000000000e0,79), (0xd000000000000000000000000000000000500000c80000000000000,80), (0xf0000000000000000000000000000c00000000000000000000000000001800000d,81), (0xf96c246003a00000000000000000000000005000000000000000000000001c0000000000,82), (0x800000000000000000000000b801e0000000000000000000000000000000000000000,83), (0xe0000000000000000000000000e8019000000000000000000000000000000,84), (0x32000000000000000000000001200000000000,85), (0x7000000000000000000000000000000000000000001a00000000000000000000000000,91), (0x1e000000000000000000000000000400000000000000000,92), (0x1c0000000000000000,94), (0x700000000000000000000000000000000000002000000000000000000000000000,95), (0xb00000000000000000000000000016000000000000000000000000000000,97), (0x1800000000000000000000000000000000000000040000000000000000000000003c0000000,98), (0x1da000000000000000780000000000000000000000000000000000000000000,99), (0x4c0000000000000000000000000000000000000c800000000,100), (0x1800000000000000000000000000003000000000000000000000000000000000000000000000000,101), (0x6c00000000000000000000a00000000000003a00000000000000000000000000,102), (0x28f60bc6800b52467d7573131026b0cdc0aa4cde6480130000000000,103), (0x401e0b14000000000000000000000000000000000000007800000000000000000000000000002800,104), (0xb80808540000000000000000000000780e037bc000000000000000000000,105), (0xd100000000000000000000000008360d7400000000000000000002c0b805a,106), (0x240000000000000000e80000000000000002a0000000000000000000000000000000,109), (0x1800000000000000500000000000000100000000000001d0000000000000008000000000,110), (0x980000000000000000e00000000000003800000000000003c0000000000000140000000000000000,111), (0x280000000000000000000000700000000000000700000000000000600000000000000,112), (0xb00000000000001100000000000000000000000000000005c000000000000040000000000000,113), (0x8000000000000000000000004000000000000000048000000000000000000000010000000000,114), (0x10000000000000003000000000000007000000000000000078000000000000000000000000000,115), (0x38000000000000002a00000000000000000000050000000000000006800000000000000c0000000,116), (0x300000000000000c0000000000000002c000000000000,117), (0x2800000000000005000000000000007000000000000003c00000000000000220,118), (0x60000000000000000000000000000002000000000000005,119), (0x38000000000000000000000000000000000000000000000000000000000000000000000000000000,133), (0xa00000000140000000000006400000000000000000000000300000c00,134), (0x4f3aecc6b28ba7800000000000000000000000000000000000000000000000000000000000000000,138), (0x2c1cb7ec0031b53c39a6068b700015000e05580047b443de1d0000c0f1c253b7141700001db4c5f8,139), (0xa582bdf2800414119e6460332e5f213cc00005000665bd0004d,140), (0x1900000000000000000260000000000400013a00000000000000,144), (0x148bf6accdc0000000000000000000000000000000000000000000000000000000000000000000,152)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v1622 : ℕ := Short.expand stream stride rawCell9790
noncomputable def rawCell9791 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 5856)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8168 : ℕ := Short.expand stream stride rawCell9791
noncomputable def rawCell9792 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 3614)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8169 : ℕ := Short.expand stream stride rawCell9792
noncomputable def rawCell9793 : ℕ := by
  run_tac
    let w := short (thin 10 0x1178019b9cae47f972dd72ce7b05d5280ba39daaa88b56911ea0c3bd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8170 : ℕ := Short.expand stream stride rawCell9793
noncomputable def rawCell9794 : ℕ := by
  run_tac
    let w := short (thin 10 0xd14018ec4ae44d9728ff2cd6885d5330baa5016a84f569116a0a23d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8171 : ℕ := Short.expand stream stride rawCell9794
noncomputable def rawCell9795 : ℕ := by
  run_tac
    let w := short (thin 10 0xd64018d54ae49497289b2cd6385d5368baa6616a82b56909ea0a22d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8172 : ℕ := Short.expand stream stride rawCell9795
noncomputable def rawCell9796 : ℕ := by
  run_tac
    let w := short (thin 10 0x1120019adcae6c79729292ce6a45d1a7d5aa6d16b0b7569056a0a13d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8173 : ℕ := Short.expand stream stride rawCell9796
noncomputable def rawCell9797 : ℕ := by
  run_tac
    let w := short (thin 28 0x780105b8014b780e2240093590253e92d4d0a551a44af1899706b72b46aa5d2ef4a739994a3af289b1e5b24a4ad44d95b3742e26a45bac70af34fa934da2ce998599d4d5ba7416750c2d216ea2a0ad41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8174 : ℕ := Short.expand stream stride rawCell9797
noncomputable def rawCell9798 : ℕ := by
  run_tac
    let w := short (thin 40 0x3060205b8028b780c224017359014a0529e7d2591a24bd3069466852c969e549c74b21729702e32b4dba5c8f74a234897c3132bcd6e5b0d54b05de9467332b475e5c363ca849495a89b2f66e8535040a357614d3522c96385b9bfd49a5c17748e28a9b4515330ab3a9a834e828ea1855c2dd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8175 : ℕ := Short.expand stream stride rawCell9798
noncomputable def rawCell9799 : ℕ := by
  run_tac
    let w := short (thin 10 0xbc8018d34ae1c89727712ce8345d2c98ba9ff16b50c2eaa04509e1541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8176 : ℕ := Short.expand stream stride rawCell9799
noncomputable def rawCell9800 : ℕ := by
  run_tac
    let w := short (thin 10 0x8b8018684ae1d79723912cd5c05d2cc0ba59316b4e82eaa1850d408a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8177 : ℕ := Short.expand stream stride rawCell9800
noncomputable def rawCell9801 : ℕ := by
  run_tac
    let w := short (thin 10 0xb78018c4cae3999723af2ce6e45d4de8ba59816a75356a9d050d430a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8178 : ℕ := Short.expand stream stride rawCell9801
noncomputable def rawCell9802 : ℕ := by
  run_tac
    let w := short (thin 28 0x20010404014d240e16f00922e024da72d58765519bcaf3aa9703132b43425d51dca75de94a739288e665b0ebcad1c895a9d62e26e45bab80af9bd152b302cd64c599d855baa51674b42d0ea6a2d3a0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8179 : ℕ := Short.expand stream stride rawCell9802
noncomputable def rawCell9803 : ℕ := by
  run_tac
    let w := short (thin 40 0x239020404028d240c16f01722e01481b29db4e590c6cbd1b6946c3b2c8d0a548eacb20bd97035b2b45c65c8624a233797c7552bc6265b0684b0a3b946bbd2b4e725c1ccca81d795a3912f53ac532850a303f14d3722c95c05bcd48a958e176b44289660512c98ab3b0a8354a28e968559d4d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8180 : ℕ := Short.expand stream stride rawCell9803
noncomputable def rawCell9804 : ℕ := by
  run_tac
    let w := short (thin 10 0xd24019d54ae5de9727392ce96c5d5098ba5a316a76156aa9450d2d0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8181 : ℕ := Short.expand stream stride rawCell9804
noncomputable def rawCell9805 : ℕ := by
  run_tac
    let w := short (thin 28 0x5301067c0152000e1a48093650244c2554c18a505c94f0dd2b07552b4f6e5d23b947a3b94b53128977a5b1ce4ad40895a0ab56296c5b8d954fa13152b462cc446a9b32d5b2d9aa6d21550ec2a2d528a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8182 : ℕ := Short.expand stream stride rawCell9805
noncomputable def rawCell9806 : ℕ := by
  run_tac
    let w := short (thin 40 0x39802067c0292000c1a4817365014cbb29c984a9199cbd9dd94660c54987654b6dcb2316970be12b46b65c8f04a20b92bc1ba53ceaa5b1edcb04772874772b6a625c2ef4a839c95a8112f4156a32a30a368a14d4b62c86caabcdc8a957017741a28968c51088d4b665a825b350da42a59d8541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8183 : ℕ := Short.expand stream stride rawCell9806
noncomputable def rawCell9807 : ℕ := by
  run_tac
    let w := short (thin 10 0x12000186e94ea3b9735312cda6aad17cd5a2c3aaaccb568b66a0b48541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8184 : ℕ := Short.expand stream stride rawCell9807
noncomputable def rawCell9808 : ℕ := by
  run_tac
    let w := short (thin 35 0xa6008a840e19f004480036692058d9406b2ecb52612946672a8c18aa98b4b81ad94a3c12882e4a986e9493aa9707b72c51dcaa51dca2a98958bbd298e7255a044ab055a8ed355626e45dab80b3a0d1685f3560b0ea8d098ae5a315622352d996ae16cd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8185 : ℕ := Short.expand stream stride rawCell9808
noncomputable def rawCell9809 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 7877)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8186 : ℕ := Short.expand stream stride rawCell9809
noncomputable def rawCell9810 : ℕ := by
  run_tac
    let w := short (thin 10 0xb8c019dccae1d89726e72cd5305d5240ba3c3aab4cc2ea940509ced41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8187 : ℕ := Short.expand stream stride rawCell9810
noncomputable def rawCell9811 : ℕ := by
  run_tac
    let w := short (thin 10 0x890018d3cae1aa9723b12cc0fc5d51d0baa4816b4da2ea99850d280a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8188 : ℕ := Short.expand stream stride rawCell9811
noncomputable def rawCell9812 : ℕ := by
  run_tac
    let w := short (thin 10 0xb70019a44ae35b9723552cd4285d1bbd5aa3a16a69f56a9b450d330a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8189 : ℕ := Short.expand stream stride rawCell9812
noncomputable def rawCell9813 : ℕ := by
  run_tac
    let w := short (thin 28 0x150105580148080e16e009224024d172d46da553064af3379706912b469e5d1d54a718994a1a1288d6e5b0d54ad1d895b3ae2e14285b81f8af377a934742ce92059cde8bb598166b262d0d3ea2d368a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8190 : ℕ := Short.expand stream stride rawCell9813
noncomputable def rawCell9814 : ℕ := by
  run_tac
    let w := short (thin 40 0x21b0205580288080c16e0172240144e129da2e590cc4bd31f94636d2c8c1a548ddcb218697017b2b45ca5c85fca260c97c66f2bcd225b0d3cb03aa9463132b43425c1adca81aa95a3b12f675c534f20a354d14ca142c80fc5bd040a9576176aa828a8e8515240ab9bd142b3028d64c559a7d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8191 : ℕ := Short.expand stream stride rawCell9814
noncomputable def rawCell9815 : ℕ := by
  run_tac
    let w := short (thin 10 0x810019b0cae0d097234d2cda285d2b50ba0b1aaab302e964c50cff8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8192 : ℕ := Short.expand stream stride rawCell9815
noncomputable def rawCell9816 : ℕ := by
  run_tac
    let w := short (thin 10 0x8080199bcae1899721a12cd5185d50d0ba56a16b37a2e966050ac98a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8193 : ℕ := Short.expand stream stride rawCell9816
noncomputable def rawCell9817 : ℕ := by
  run_tac
    let w := short (thin 28 0x1401066e014cf80e1010092040248332d67765507294f0b92b066f2b4d865d06e9473aa94a7b72886265b0684ad1a695a0a75615185bb450afa1a152ad42cc2c6a9d098bb5a31662235526f452acc0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8194 : ℕ := Short.expand stream stride rawCell9817
noncomputable def rawCell9818 : ℕ := by
  run_tac
    let w := short (thin 40 0x28c02066e028cf80c10101720401436929d066590d5cbd99e9473bb2c86da548eccb233e97062d2b42f65c861ca20e52bc17253ccde5b1b0cb00dd2867552b4f6e5c0c4ca80d095a34d2f414ea32a98a36c614ca8c2c9a285ba850a903f176a982895a851058d4ba13142b4628c446a5cde8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8195 : ℕ := Short.expand stream stride rawCell9818
noncomputable def rawCell9819 : ℕ := by
  run_tac
    let w := short (thin 10 0xcf80185c94e3aa9727b72cc60aad0fb55a1e5aab4262e968c50888d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8196 : ℕ := Short.expand stream stride rawCell9819
noncomputable def rawCell9820 : ℕ := by
  run_tac
    let w := short (thin 35 0x2800872c0e19b80433e036404058810068da4b54199543572aa7765a99f4b80bd94a187288394a985c9493379706c32c4374aa1d54a23db958313298342558d34ab053a8e3055614285d81f8b354c1683ed560796a8d0d0ae56a15616352e84c5e2d18a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8197 : ℕ := Short.expand stream stride rawCell9820
noncomputable def rawCell9821 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 7877)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8198 : ℕ := Short.expand stream stride rawCell9821
noncomputable def rawCell9822 : ℕ := by
  run_tac
    let w := short (thin 10 0xb6c01b2d4ae1a79727732cdb185d52f8ba532aab4742ea920509e1d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8199 : ℕ := Short.expand stream stride rawCell9822
noncomputable def rawCell9823 : ℕ := by
  run_tac
    let w := short (thin 10 0xab001b064ae34897234f2cd54c5d1ccd5aa5f16a6ef56a8e850d240a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8200 : ℕ := Short.expand stream stride rawCell9823
noncomputable def rawCell9824 : ℕ := by
  run_tac
    let w := short (thin 28 0x52010922014cdc0e1560092db024d3f2d667a5523c94f0e52b0c192b596a5d05c94733794a6c3288d225b0d3cad3b995ab4956154c5bb630af399a934be2cd4caa9d0d0bb56a166163550ddea2d1d0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8201 : ℕ := Short.expand stream stride rawCell9824
noncomputable def rawCell9825 : ℕ := by
  run_tac
    let w := short (thin 40 0x37b020922028cdc0c1560172db01471129da7e59327cbd23828733d2c8c7e549a4cb29c697067d2b461a5c8d04a24792bc1ca53d8325b32d4b00b928666f2b4d865c1a44a81a795a7732f5692a309ad430f4a8caa62c9b185bcf20a954d17741228a97c5129954ba1a142ad428c2c6a59bbd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8202 : ℕ := Short.expand stream stride rawCell9825
noncomputable def rawCell9826 : ℕ := by
  run_tac
    let w := short (thin 10 0xcdc0187294e3379726c32cc5c6ad10b55a1eaaab4342e95a850858d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8203 : ℕ := Short.expand stream stride rawCell9826
noncomputable def rawCell9827 : ℕ := by
  run_tac
    let w := short (thin 35 0xa4008c140e248804337036558058b6c069c44b569f954c9f2aa67a5ace34b818694a3412891e4a987294960c970cb52c42e4aa19bca236195869129869e559dccab5a4a8e2e35627905daa68b3a0916842d5607aaa89ccd4ea5f156a6552e8685e2b50a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8204 : ℕ := Short.expand stream stride rawCell9827
noncomputable def rawCell9828 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 7883)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8205 : ℕ := Short.expand stream stride rawCell9828
noncomputable def rawCell9829 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 7888)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8206 : ℕ := Short.expand stream stride rawCell9829
noncomputable def rawCell9830 : ℕ := by
  run_tac
    let w := short (thin 10 0x124401a3c94e60c972cb52cc82aad30bd5a622aaa73356a97c50a99541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8207 : ℕ := Short.expand stream stride rawCell9830
noncomputable def rawCell9831 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 7887)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8208 : ℕ := Short.expand stream stride rawCell9831
noncomputable def rawCell9832 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 7888)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8209 : ℕ := Short.expand stream stride rawCell9832
noncomputable def rawCell9833 : ℕ := by
  run_tac
    let w := short (thin 10 0x87c0185fcae1ee9723cd2cd6005d2bb0ba55416b4b82ea91c50d270a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8210 : ℕ := Short.expand stream stride rawCell9833
noncomputable def rawCell9834 : ℕ := by
  run_tac
    let w := short (thin 10 0xaf8018b94ae36e9723dd2ce6a85d5040ba57616a6ff56a97050d238a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8211 : ℕ := Short.expand stream stride rawCell9834
noncomputable def rawCell9835 : ℕ := by
  run_tac
    let w := short (thin 28 0x190103b80147740e15f00921f024d1b2d4636550c34af0bd9702e52b42fe5d0d6ca717194a189288dba5b0f74ad1e695b36c2e26a85bac00afa08152aec2cd55059cd48bb58e166b442d0dfea2d2e0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8212 : ℕ := Short.expand stream stride rawCell9835
noncomputable def rawCell9836 : ℕ := by
  run_tac
    let w := short (thin 40 0x2270203b80287740c15f01721f01472529da36592564bd19894631b2c8d12548e24b21669702bd2b4c8a5c8d4ca218697c17b2bc5ca5b05fcb01ad9462e32b43125c1b74a81ee95a3cd2f66d8534dd0a356f14d3542c96005b9d1549a381774282895d8512aa0ab9a9142b1c28d688559bfd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8213 : ℕ := Short.expand stream stride rawCell9836
noncomputable def rawCell9837 : ℕ := by
  run_tac
    let w := short (thin 10 0x79c01861cae0c49723592cea5c5d01f8ba54c16ab1c2e968850cf60a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8214 : ℕ := Short.expand stream stride rawCell9837
noncomputable def rawCell9838 : ℕ := by
  run_tac
    let w := short (thin 10 0x7740185ecae1719721892ce7785d2850ba03f16b3522e963850ad10a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8215 : ℕ := Short.expand stream stride rawCell9838
noncomputable def rawCell9839 : ℕ := by
  run_tac
    let w := short (thin 28 0x11010396014a840e0ee8091e70248052d4cce5519f4af31697017b2b430e5d2f84a71ad94a3c12885c65b0624ad1ac95b3be2e27785bd4b8af50a15207e2cd53059cdc8bb57016741a2d26a452ac70a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8216 : ℕ := Short.expand stream stride rawCell9839
noncomputable def rawCell9840 : ℕ := by
  run_tac
    let w := short (thin 40 0x229020396028a840c0ee8171e70142af29d00a591ae4bd1ab9466672c8636548e0cb215f97098d2b457a5c8daca233e97c62d2bc2f65b061cb05f094635b2b47825c0b8ca80c495a3592f677c532758a357a14d3bc2caa5c5bcd50a95801774222880fc512a60ab9b9142ae028e83455cd48a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8217 : ℕ := Short.expand stream stride rawCell9840
noncomputable def rawCell9841 : ℕ := by
  run_tac
    let w := short (thin 10 0xa840198b4ae1ad9723c12cd41ead2a30ba68a16b3722e95c050d068a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8218 : ℕ := Short.expand stream stride rawCell9841
noncomputable def rawCell9842 : ℕ := by
  run_tac
    let w := short (thin 35 0x22008a6c0e0e58042a10363ba05879c068abcb54029546b92a8cce5a8afcb815e94a36b288cfa5998b4a90bd9701872c57c25a0d6ca21e09582e3298312558d64ab9df14ea0f5626a85dac00b3a11168a8c2e1a2858a850ae03f156a982ae6e45e2b80a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8219 : ℕ := Short.expand stream stride rawCell9842
noncomputable def rawCell9843 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 7877)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8220 : ℕ := Short.expand stream stride rawCell9843
noncomputable def rawCell9844 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 5799)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8221 : ℕ := Short.expand stream stride rawCell9844
noncomputable def rawCell9845 : ℕ := by
  run_tac
    let w := short (thin 10 0x7a4018d04ae0bf9723012cd5e85d2a68baa0916aaec2e955050ce38a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8222 : ℕ := Short.expand stream stride rawCell9845
noncomputable def rawCell9846 : ℕ := by
  run_tac
    let w := short (thin 10 0x770018c34ae17297217f2cd3ac5d4f20ba54d16b4102e95d850aaa0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8223 : ℕ := Short.expand stream stride rawCell9846
noncomputable def rawCell9847 : ℕ := by
  run_tac
    let w := short (thin 28 0xd01060a01472c0e0ee0091e90248352d46ae554e34af33e97030d2b46825d18b4a70bd94a1872885ca5b05fcad18095a7cd5613ac5babd0af9e4152a9a2ce82459a850bb03f166a982d282052abb0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8224 : ℕ := Short.expand stream stride rawCell9847
noncomputable def rawCell9848 : ℕ := by
  run_tac
    let w := short (thin 40 0x23302060a02872c0c0ee0171e901433529d06a59191cbd64f9463572c8662548e94b23749702bf2b459a5c8c9ca29c697c67d2bc61a5b0d04b031694617b2b430e5c0b94a80bf95a3012f4f9aa34eb8a3a2a14c9d62c95e85bcdd0a956f1773b4289534515048ab50a14207e28d53055d040a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8225 : ℕ := Short.expand stream stride rawCell9848
noncomputable def rawCell9849 : ℕ := by
  run_tac
    let w := short (thin 10 0x72c0199f4ae0bd9721872cc156ad2a98ba6c616aa142e80fc50aa60a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8226 : ℕ := Short.expand stream stride rawCell9849
noncomputable def rawCell9850 : ℕ := by
  run_tac
    let w := short (thin 35 0x1a008a680e1828041cb0363b80587a4068cd4b541a9546472a86ae5a9ba4b816694a32728a71a5999f4a91869703412c4c5a5a05eca20c39582e52982fe558c04ab3e6a8e0ab5626e85dab78b39da168aa62e1b1858cf20ae54d1574122ad4285e01f8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8227 : ℕ := Short.expand stream stride rawCell9850
noncomputable def rawCell9851 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 5807)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8228 : ℕ := Short.expand stream stride rawCell9851
noncomputable def rawCell9852 : ℕ := by
  run_tac
    let w := short (thin 10 0xc1401ce34ae1869723412cc14ead09ad5a0f4aab3c82e953450d048a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8229 : ℕ := Short.expand stream stride rawCell9852
noncomputable def rawCell9853 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 7886)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8230 : ℕ := Short.expand stream stride rawCell9853
noncomputable def rawCell9854 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 7887)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8231 : ℕ := Short.expand stream stride rawCell9854
noncomputable def rawCell9855 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 7888)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8232 : ℕ := Short.expand stream stride rawCell9855
noncomputable def rawCell9856 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 5812)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8233 : ℕ := Short.expand stream stride rawCell9856
noncomputable def rawCell9857 : ℕ := by
  run_tac
    let w := short (thin 10 0xb4c018c9cae1a997273d2ceaa05d2b78ba9da16b4702ea850509c3d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8234 : ℕ := Short.expand stream stride rawCell9857
noncomputable def rawCell9858 : ℕ := by
  run_tac
    let w := short (thin 10 0xb60018b34ae3229723532ce7c05d4dd0ba56f16a74556a8e050d0a0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8235 : ℕ := Short.expand stream stride rawCell9858
noncomputable def rawCell9859 : ℕ := by
  run_tac
    let w := short (thin 28 0x50010534014a6c0e16c0092d30250bf2d4d72551ba4af15f9702cd2b464e5d2634a715e94a36b288c8a5b0d4cad39e95aa5b5627c05bd540af9ba152ade2ce76859cd50bb5801674222d0e8aa2d1c0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8236 : ℕ := Short.expand stream stride rawCell9859
noncomputable def rawCell9860 : ℕ := by
  run_tac
    let w := short (thin 40 0x321020534028a6c0c16c0172d3014b5f29e17e594d14bd3239466b92c92b254aa44b232e970b0f2b5b425cb87ca237497c2bf2bc59a5b0c9cb04c69462bd2b46d65c1914a81a995a73d2f54b6a34db0a3a1c14d3e02caaa05b9c6d49a571767735095bc514ed0ab9aa142b0028e844559d1541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8237 : ℕ := Short.expand stream stride rawCell9860
noncomputable def rawCell9861 : ℕ := by
  run_tac
    let w := short (thin 10 0xa6c018afcae15e97236b2cce7aad2758ba57a16b3542e960050d088a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8238 : ℕ := Short.expand stream stride rawCell9861
noncomputable def rawCell9862 : ℕ := by
  run_tac
    let w := short (thin 35 0xa00094200e14d00429b0365b0058b4c06ad7cb585f9553452a8d725a9974b86d094ae1f288dd2598afca91669703272c531a5a0af4a21b59586452986a6559cf4ab52da8e73d560e36add2b8b33b9aa89d62e15e858cdd0ae56f1573b42ae6a85e2c00a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8239 : ℕ := Short.expand stream stride rawCell9862
noncomputable def rawCell9863 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 5819)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8240 : ℕ := Short.expand stream stride rawCell9863
noncomputable def rawCell9864 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 5820)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8241 : ℕ := Short.expand stream stride rawCell9864
noncomputable def rawCell9865 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 5821)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8242 : ℕ := Short.expand stream stride rawCell9865
noncomputable def rawCell9866 : ℕ := by
  run_tac
    let w := short (thin 10 0xa68019ba4ae1669723272ce77c5d4eb8baa2a16b3742e95bc50ced0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8243 : ℕ := Short.expand stream stride rawCell9866
noncomputable def rawCell9867 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 5823)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8244 : ℕ := Short.expand stream stride rawCell9867
noncomputable def rawCell9868 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 5824)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8245 : ℕ := Short.expand stream stride rawCell9868
noncomputable def rawCell9869 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 5825)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8246 : ℕ := Short.expand stream stride rawCell9869
noncomputable def rawCell9870 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 5826)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8247 : ℕ := Short.expand stream stride rawCell9870
noncomputable def rawCell9871 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 5827)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8248 : ℕ := Short.expand stream stride rawCell9871
noncomputable def rawCell9872 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 5828)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8249 : ℕ := Short.expand stream stride rawCell9872
noncomputable def rawCell9873 : ℕ := by
  run_tac
    let w := short (thin 10 0x1420019974ae6d0972e1f2cd946ad4db0baa1c16a71b56a95c509dcd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8250 : ℕ := Short.expand stream stride rawCell9873
noncomputable def rawCell9874 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 5830)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8251 : ℕ := Short.expand stream stride rawCell9874
noncomputable def rawCell9875 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 5831)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8252 : ℕ := Short.expand stream stride rawCell9875
noncomputable def rawCell9876 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 5832)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8253 : ℕ := Short.expand stream stride rawCell9876
noncomputable def rawCell9877 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 5833)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8254 : ℕ := Short.expand stream stride rawCell9877
noncomputable def rawCell9878 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 5834)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8255 : ℕ := Short.expand stream stride rawCell9878
noncomputable def rawCell9879 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 5835)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8256 : ℕ := Short.expand stream stride rawCell9879
noncomputable def rawCell9880 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 5836)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8257 : ℕ := Short.expand stream stride rawCell9880
noncomputable def rawCell9881 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 5837)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8258 : ℕ := Short.expand stream stride rawCell9881
noncomputable def rawCell9882 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8069)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8259 : ℕ := Short.expand stream stride rawCell9882
noncomputable def rawCell9883 : ℕ := by
  run_tac
    let w := short (thin 10 0xc34019a1cae3cc972c2b2cd7245d3018baaa316a007568032a0a0fd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8260 : ℕ := Short.expand stream stride rawCell9883
noncomputable def rawCell9884 : ℕ := by
  run_tac
    let w := short (thin 10 0x90c018ddcae38e9727992cc3e85d2f80ba60316b57a2e800ea0806541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8261 : ℕ := Short.expand stream stride rawCell9884
noncomputable def rawCell9885 : ℕ := by
  run_tac
    let w := short (thin 10 0xc18019834ae5a797271d2cd6c85d53a8ba5f016a80956aaf450801d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8262 : ℕ := Short.expand stream stride rawCell9885
noncomputable def rawCell9886 : ℕ := by
  run_tac
    let w := short (thin 28 0x1f0104360148e40e1830092430240e05568b25518fcaf1b697060d2b46ee5d30eca734294a3ab28969e5b1c74ad3cc95ac002e16c85b87d0afa75152be02cd80c59d300bb616166c482d1012a2d5e8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8263 : ℕ := Short.expand stream stride rawCell9886
noncomputable def rawCell9887 : ℕ := by
  run_tac
    let w := short (thin 40 0x55c0204360288e40c183017243014de729c1c0a95214bd8fb9474592c85e8a4cb94b219897031b2b4d125c8e24a231f97c36d2bcc1a5b0ddcb061d9466852b47565c2d3ca838e95a7992f5800532ce0a30dc14cb642c83e85bd438a95f8176bfe2897c0513018aba60142c2c28d89055a02541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8264 : ℕ := Short.expand stream stride rawCell9887
noncomputable def rawCell9888 : ℕ := by
  run_tac
    let w := short (thin 10 0x934018eccae1d59726d72cd8ec5d0830ba61916ac2c2e989050d580a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8265 : ℕ := Short.expand stream stride rawCell9888
noncomputable def rawCell9889 : ℕ := by
  run_tac
    let w := short (thin 10 0x8e4018db4ae3429723ab2cd8205d2de8ba10616b4c02e985850b120a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8266 : ℕ := Short.expand stream stride rawCell9889
noncomputable def rawCell9890 : ℕ := by
  run_tac
    let w := short (thin 28 0x18010518014e600e11c80924d02482c556680a54cf4af9dd97036d2b47665d18314761d94adb7288d0a5b0eacad36b95ab3a2e18205bb1d8af5bd15220c2cd8645985ad5b7bd16615155298052b0b0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8267 : ℕ := Short.expand stream stride rawCell9890
noncomputable def rawCell9891 : ℕ := by
  run_tac
    let w := short (thin 40 0x536020518028e600c11c81724d014aa129d058a94b3cbd5e728734054a8b254d1a4b21ab9706672b46365c8e0ca299e97d3bb2bc6da5b0eccb0306286c3b2b5b6e5c1a14a81d595a6d72f5674530700a30b314cc102c98ec5bad90a90fa176b922884185130c8ab0b5a82f7a28c2a2a5d300a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8268 : ℕ := Short.expand stream stride rawCell9891
noncomputable def rawCell9892 : ℕ := by
  run_tac
    let w := short (thin 10 0xe6001ceecae61d972db72cc232ad3e30ba76316a16b569ef450854541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8269 : ℕ := Short.expand stream stride rawCell9892
noncomputable def rawCell9893 : ℕ := by
  run_tac
    let w := short (thin 35 0x300088a40e14600439803647205893406aa84b54162952cf2aa680aa8d5cb818d94a38328a67a59ceeca91b69703b32c4c18aa30eca26db958685298756559b5cab59d14e1195616c85d87d0b35c9168f8c2e1d8c58ade8ae106156c322ac2d6ae3de8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8270 : ℕ := Short.expand stream stride rawCell9893
noncomputable def rawCell9894 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 7877)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8271 : ℕ := Short.expand stream stride rawCell9894
noncomputable def rawCell9895 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 8090)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8272 : ℕ := Short.expand stream stride rawCell9895
noncomputable def rawCell9896 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 8094)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8273 : ℕ := Short.expand stream stride rawCell9896
noncomputable def rawCell9897 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 8098)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8274 : ℕ := Short.expand stream stride rawCell9897
noncomputable def rawCell9898 : ℕ := by
  run_tac
    let w := short (thin 10 0x918019a4cae1bb9726872cc2cc5d2f10baabf16abe02e980c50d518a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8275 : ℕ := Short.expand stream stride rawCell9898
noncomputable def rawCell9899 : ℕ := by
  run_tac
    let w := short (thin 10 0x86c0198fcae3069723772cc3805d53d0ba5e216b4ea2e97c050b018a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8276 : ℕ := Short.expand stream stride rawCell9899
noncomputable def rawCell9900 : ℕ := by
  run_tac
    let w := short (thin 28 0x130106f6014a300e10d809246024f732d579ca511c14f99e97063f2b4d265d4eeca71b694a3b3288c1a5b0ddcad34395a0535603805b8598afa7a152bc42ceafc59ade8bb106166c322d29d452af80a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8277 : ℕ := Short.expand stream stride rawCell9900
noncomputable def rawCell9901 : ℕ := by
  run_tac
    let w := short (thin 40 0x53e0206f6028a300c10d8172460148af29dee6594fd4bda1e286bce54a3ee54cbf4b264f9703572b46625c8e94a22382bd33d2bcc7e5b1a4cb09dd94636d2b47665c1834a81bb95a6872f40a6a331b8a363c14c1c02c82cc5bace0a90dc176b8e2897885155f8ab5bd14220c28d86455d3a8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8278 : ℕ := Short.expand stream stride rawCell9901
noncomputable def rawCell9902 : ℕ := by
  run_tac
    let w := short (thin 10 0xa3001ccf4ae1b69723b32cd9645d3580ba6af16ab7a2e841850b0c8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8279 : ℕ := Short.expand stream stride rawCell9902
noncomputable def rawCell9903 : ℕ := by
  run_tac
    let w := short (thin 35 0x260088cc0e1bd80428c03643605891806a2bcb57b99553f52a979caab27cb819894a3a52888e0a9ccf4a931f9706932c67765a0db4a21d995860d2986ee559a1cab029a8ecb22e16705d86e0b35c7168d602e1abc58d3d0ae5e215757e2ad6f45e0830a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8280 : ℕ := Short.expand stream stride rawCell9903
noncomputable def rawCell9904 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 7883)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8281 : ℕ := Short.expand stream stride rawCell9904
noncomputable def rawCell9905 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 8117)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8282 : ℕ := Short.expand stream stride rawCell9905
noncomputable def rawCell9906 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 8121)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8283 : ℕ := Short.expand stream stride rawCell9906
noncomputable def rawCell9907 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 8125)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8284 : ℕ := Short.expand stream stride rawCell9907
noncomputable def rawCell9908 : ℕ := by
  run_tac
    let w := short (thin 10 0xdec0191c14e31f9726932cdc205d04ed5a0acaab4f42e978850d5f8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8285 : ℕ := Short.expand stream stride rawCell9908
noncomputable def rawCell9909 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 7886)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8286 : ℕ := Short.expand stream stride rawCell9909
noncomputable def rawCell9910 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 7887)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8287 : ℕ := Short.expand stream stride rawCell9910
private noncomputable def wireM80R28S0 : ℕ × ℕ := ⟨(t4735 + ((t4737 + ((t4738 + ((t4739 + ((t4740 + ((t4741 + ((t4742 + ((t4743 + ((t4744 + ((t4745 + ((t4746 + ((v205 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8144 + ((t8146 + ((t8147 + ((t8148 + ((t8149 + ((t8150 + ((t8151 + ((t8152 + ((t8153 + ((t8154 + ((t8155 + ((t8156 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM80R28S0 : Bundle.Follows s 35184372088832 wireM80R28S0.1 wireM80R28S0.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM80R28S1 : ℕ × ℕ := ⟨(t8156 + ((t4747 + ((t4748 + ((v119 + ((t6516 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8157 + ((t8158 + ((t8159 + ((t8166 + ((t8259 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM80R28S1 : Bundle.Follows s 35184372088832 wireM80R28S1.1 wireM80R28S1.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM80R21S0 : ℕ × ℕ := ⟨(v832 + ((v825 + ((t4974 + ((t4982 + ((t4987 + ((t4994 + ((t4995 + ((t4996 + ((t4998 + ((t4999 + ((t5000 + ((t5001 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8160 + ((t8165 + ((t8221 + ((t8228 + ((t8233 + ((t8240 + ((t8241 + ((t8242 + ((t8244 + ((t8245 + ((t8246 + ((t8247 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM80R21S0 : Bundle.Follows s 34359738368 wireM80R21S0.1 wireM80R21S0.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM80R21S1 : ℕ × ℕ := ⟨(t5002 + ((t5003 + ((t5005 + ((t5006 + ((t5007 + ((t5008 + ((t5009 + ((t5010 + ((t5011 + ((t5012 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8248 + ((t8249 + ((t8251 + ((t8252 + ((t8253 + ((t8254 + ((t8255 + ((t8256 + ((t8257 + ((t8258 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM80R21S1 : Bundle.Follows s 34359738368 wireM80R21S1.1 wireM80R21S1.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM80R24S0 : ℕ × ℕ := ⟨(t4921 + ((t4974 + ((t5010 + ((t5012 + ((t4920 + ((t3309 + ((t6536 + ((t6538 + ((t6540 + ((t6557 + ((t6559 + ((t6561 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8161 + ((t8162 + ((t8163 + ((t8164 + ((t8167 + ((t8169 + ((t8272 + ((t8273 + ((t8274 + ((t8282 + ((t8283 + ((t8284 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM80R24S0 : Bundle.Follows s 1099511627776 wireM80R24S0.1 wireM80R24S0.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM80R6S0 : ℕ × ℕ := ⟨(t6333 + ((t6344 + (0 <<< 5)) <<< 5)), (t8186 + ((t8206 + (0 <<< 5)) <<< 5))⟩

private theorem wiredM80R6S0 : Bundle.Follows s 1024 wireM80R6S0.1 wireM80R6S0.2 :=
  Bundle.follow readyGate6 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM80R9S0 : ℕ × ℕ := ⟨(t6333 + ((t6339 + ((t6343 + ((t6344 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8198 + ((t8205 + ((t8208 + ((t8209 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM80R9S0 : Bundle.Follows s 32768 wireM80R9S0.1 wireM80R9S0.2 :=
  Bundle.follow readyGate9 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM80R12S0 : ℕ × ℕ := ⟨(t6333 + ((t6342 + ((t6343 + ((t6344 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8220 + ((t8230 + ((t8231 + ((t8232 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM80R12S0 : Bundle.Follows s 1048576 wireM80R12S0.1 wireM80R12S0.2 :=
  Bundle.follow readyGate12 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM80R15S0 : ℕ × ℕ := ⟨(t6333 + ((t6339 + ((t6342 + ((t6343 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8271 + ((t8281 + ((t8286 + ((t8287 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM80R15S0 : Bundle.Follows s 33554432 wireM80R15S0.1 wireM80R15S0.2 :=
  Bundle.follow readyGate15 (by decide +kernel) (by decide +kernel)

lemma q8144 : Good s t8144 := Bundle.recover ready fiveMask_ok wiredM80R28S0 0 (by decide) t8144 q4735 (by decide +kernel) (by decide +kernel)
lemma q8145 : Good s t8145 := shift hs t8145 70368813383680 0xac90074e50003001de10057d7000e001b6a00583a0019001f8100585e0013005f140031a5001a005880003202001a005af10032040015005f0c003333001a005ba90032ea0001005ed30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8146 : Good s t8146 := Bundle.recover ready fiveMask_ok wiredM80R28S0 5 (by decide) t8146 q4737 (by decide +kernel) (by decide +kernel)
lemma q8147 : Good s t8147 := Bundle.recover ready fiveMask_ok wiredM80R28S0 10 (by decide) t8147 q4738 (by decide +kernel) (by decide +kernel)
lemma q8148 : Good s t8148 := Bundle.recover ready fiveMask_ok wiredM80R28S0 15 (by decide) t8148 q4739 (by decide +kernel) (by decide +kernel)
lemma q8149 : Good s t8149 := Bundle.recover ready fiveMask_ok wiredM80R28S0 20 (by decide) t8149 q4740 (by decide +kernel) (by decide +kernel)
lemma q8150 : Good s t8150 := Bundle.recover ready fiveMask_ok wiredM80R28S0 25 (by decide) t8150 q4741 (by decide +kernel) (by decide +kernel)
lemma q8151 : Good s t8151 := Bundle.recover ready fiveMask_ok wiredM80R28S0 30 (by decide) t8151 q4742 (by decide +kernel) (by decide +kernel)
lemma q8152 : Good s t8152 := Bundle.recover ready fiveMask_ok wiredM80R28S0 35 (by decide) t8152 q4743 (by decide +kernel) (by decide +kernel)
lemma q8153 : Good s t8153 := Bundle.recover ready fiveMask_ok wiredM80R28S0 40 (by decide) t8153 q4744 (by decide +kernel) (by decide +kernel)
lemma q8154 : Good s t8154 := Bundle.recover ready fiveMask_ok wiredM80R28S0 45 (by decide) t8154 q4745 (by decide +kernel) (by decide +kernel)
lemma q8155 : Good s t8155 := Bundle.recover ready fiveMask_ok wiredM80R28S0 50 (by decide) t8155 q4746 (by decide +kernel) (by decide +kernel)
lemma q8156 : Good s t8156 := Bundle.recover ready fiveMask_ok wiredM80R28S0 55 (by decide) t8156 p205 (by decide +kernel) (by decide +kernel)
lemma q8157 : Good s t8157 := Bundle.recover ready fiveMask_ok wiredM80R28S1 0 (by decide) t8157 q8156 (by decide +kernel) (by decide +kernel)
lemma q8158 : Good s t8158 := Bundle.recover ready fiveMask_ok wiredM80R28S1 5 (by decide) t8158 q4747 (by decide +kernel) (by decide +kernel)
lemma q8159 : Good s t8159 := Bundle.recover ready fiveMask_ok wiredM80R28S1 10 (by decide) t8159 q4748 (by decide +kernel) (by decide +kernel)
lemma p1620 : Good s v1620 := Short.verify (d:=stride) hs stream_ok v1620 [(0x8c4e727379250599d710781800722f47ae0000000000000000000000000000000000000000000000,group134), (0xe1278e9969c144f4c7a9f4e929c02272fcfba29e0c74e816d41935633443206fa2b2de1a6d87ca88,group135), (0x6bda814458bac7031c91cf67c7b75a4711516cfda89f5e19135985c60ef1d06ae63113298a92df26,group136), (0x6f784a8cbe95143daa72244556e2fc78f6a90628b122a5270da3912bd4cad91db95a32f3a62ceeab,group137), (0xcec2bf0963e7388a52f8efbba262b1cf5dcb20a2b226230f7dc56b1870650ea2d0dcd0dac8f734c1,group138), (0xb2f2a8c26764cbc630e485ad1a1f423b0e173516536b69c672f0d7947a923a8f22b45a254158471,group139), (0x404883de0d357bc34c462d2642a978ecca92a20d2c10cb70dbab9a65e691a9cf0a10f663e91a16db,group140), (0xd1c56c3494ed0891f077838dc84473b75b16391bf27d94afc8e943e10ab8e97d2325e886905f1dbc,group141), (0xc2e0590c7c39b648e0f1617dc7a7aa949d020c5326c7bc46660b8c9de16b865179f22d538316cc97,group142), (0xd1e99b9a851298426f417e68f544e326fa582e96e1435740d48254fe867959c4cc5e4692137a3158,group143), (0x7b0a69b4ecd85f2d25dd3cca633da3ac63b76548e98a62e286ef1d00acdb8c158f5ab343ab37eb8e,group144), (0x7930e61af42224da40fbbb4aef7544265e4961446a09da492609067395210f08e3710c12603e0f53,group145), (0x25cb940426ab5e4b7029f73b0bc64cd3538b8d9a22a77ef8719470aa1dafb70efe31e982d573a8bd,group146), (0x9e88d9ba2623eabb446ff60e4985174d68c1d09ac27b26dde1a48fb8aa709050976ddd7184b70dd4,group147), (0xb24c4b6add98b996f7544774f84e53ea444a88f170e3416cc7b9446b3a760ce9a44b1d332c3909ab,group148), (0xd894337430490d0330be65f8edbd2a4bfcec39556d71162c2299b82769cdab68298627ed50709778,group149), (0xa2369659e26309833b730f6e5811c8f52198e4d42467c4663163bda62af83f98ceb5a144a726b685,group150), (0xf000fa6f1040c281ccf7cd4b7d59cd8f52fe0d82c758bedf02a0f9aa79e86ca842dbd22d57b1,group151)] (Packet.join (Packet.join (Packet.add 8 q8108 (Packet.add 9 q8109 (Packet.add 13 q8110 (Packet.add 27 q8111 (Packet.add 19 q8112 (Packet.add 16 q8113 (Packet.add 24 q8114 (Packet.add 13 q8115 (Packet.add 1 q8116 (Packet.add 24 q8117 (Packet.add 14 q8118 (Packet.add 17 q8119 (Packet.add 5 q8120 (Packet.add 29 q8121 (Packet.add 6 q8122 (Packet.add 12 q8123 (partial_zero s))))))))))))))))) (Packet.add 25 q8124 (Packet.add 16 q8125 (Packet.add 21 q8126 (Packet.add 21 q8127 (Packet.add 25 q8128 (Packet.add 11 q8129 (Packet.add 22 q8130 (Packet.add 27 q8131 (Packet.add 20 q8132 (Packet.add 27 q8133 (Packet.add 29 q8134 (Packet.add 10 q8135 (Packet.add 6 q8136 (Packet.add 13 q8137 (Packet.add 5 q8138 (Packet.add 18 q8139 (partial_zero s)))))))))))))))))) (Packet.join (Packet.add 11 q8140 (Packet.add 22 q8141 (Packet.add 10 q8142 (Packet.add 2 q8143 (Packet.add 10 q8144 (Packet.add 11 q8145 (Packet.add 14 q8146 (Packet.add 10 q8147 (Packet.add 27 q8148 (Packet.add 21 q8149 (Packet.add 6 q8150 (Packet.add 10 q8151 (Packet.add 7 q8152 (Packet.add 8 q8153 (Packet.add 25 q8154 (Packet.add 15 q8155 (partial_zero s))))))))))))))))) (Packet.add 28 q8157 (Packet.add 7 q8158 (Packet.add 19 q8159 (partial_zero s)))))) (by decide +kernel)
lemma q8160 : Good s t8160 := Bundle.recover ready fiveMask_ok wiredM80R21S0 0 (by decide) t8160 p832 (by decide +kernel) (by decide +kernel)
lemma q8161 : Good s t8161 := Bundle.recover ready fiveMask_ok wiredM80R24S0 0 (by decide) t8161 q4921 (by decide +kernel) (by decide +kernel)
lemma q8162 : Good s t8162 := Bundle.recover ready fiveMask_ok wiredM80R24S0 5 (by decide) t8162 q4974 (by decide +kernel) (by decide +kernel)
lemma q8163 : Good s t8163 := Bundle.recover ready fiveMask_ok wiredM80R24S0 10 (by decide) t8163 q5010 (by decide +kernel) (by decide +kernel)
lemma q8164 : Good s t8164 := Bundle.recover ready fiveMask_ok wiredM80R24S0 15 (by decide) t8164 q5012 (by decide +kernel) (by decide +kernel)
lemma p1621 : Good s v1621 := Short.verify (d:=stride) hs stream_ok v1621 [(0x5000000000000000000000000000000000000000000000,group22), (0x501600320002a39ae4098000e8000150000000406c00d80000000885013,group24), (0xfae73df5948a2e977b65cc88884bdf00060000000000500030000fa5a8f00400701e00000007000,group25), (0x3ad8a79cbc573a0003da4746ab5500000000000000000079410bd6c04427f3d779b683010b9f19a5,group26), (0x13de618f60e14844f0df8b5f4f478d1b08784,group27), (0x800245000090000007800000000024700240030eb00003280000000000000,group28), (0xa32b906358905dc00000000000000000000000000000000000000000000000000000000000000000,group29), (0xea9f4dde66a71068eeb1221ea0e9c9d20818aa8b544657bf3c0e01b0c1fd3e08eeddda504fb2866c,group30), (0x5000c4c75554c7208b56cf182989e6,group31), (0x2001e070008800000000000070000000000000000000000000000000028000000000000000000000,group32), (0x2e060012000000001e000f2a3c0080000780c0050000340900320c000e00000000000036005800,group33), (0x5400e80a007800003840001c06c0010000d80a00001e00c00c8000a0380050000000a78000701e1,group34), (0x6c800680000000098011f610a60300002a06801c00c00e1c0e0000000000800000741b001e04001c,group35), (0xd2551abafa00064364ae855e03804a2a48000240,group36), (0x32000000000000029a000053a00f2800000000002e00023cd2011,group37), (0x790cd88dc5b85fd5958e941a4a5f2d40fbd7eb9df64039c15c3ad1572e23360cc41d96e66c400000,group40), (0xf7ae1d5da497a1e9d2e6345d34e89a766d933fa72cd659bd20cbbdb69c108c99e0919c975abcf730,group41), (0xcc80000000093fd6682b20ceeacb4246bfcd84569927b0f1bd1cb922ecc814654f8e797,group42), (0xa6fa294ed0c3aa66515081eac8c5be7176e7395881c7898000000000000000000000000000000000,group43), (0x185960d0e7361740007704379c66859e1516a027934f9f88e8e9cfbd5516cce1cba,group44), (0x6a610b39b0767f9a600017ace599cfd4e880000000000000000000000,group60), (0x3600000000000000000000000000002d400000000000000000000000000016000000,group61), (0x280000000000000000000000000000000000000000000000000000000000000000000d0000000000,group62), (0x100000000000000000000000004c0000000000000000000000000000000002400000000000000000,group65), (0xb800000000000000000000000000000000000000000000000000000000000000000000,group66), (0x18000000000000000000001600000000000000000000003a0000000000000000,group67), (0xc00000000000,group68), (0x12000000000000000000000000007000000000000000000,group69), (0x13000000000000000000000000000140000000000000000000000010000000,group70), (0xc0000000000000000,group71), (0x300000160000000000000000000000000,group72), (0x29c9f43a5d7064ec70bd035202aa8000000000000000000000000000000,group78), (0x7165df70000098000000000000000000000000000002300,group79), (0xd000000000000000000000000000000001900000c80000000000000,group80), (0x40000000000000000000000000002400000000000000000000000000000800001e,group81), (0x15280bab00260000000000000000000000001d00000000000000000000000000000000000,group82), (0xa8000000000000000000000006800c0000000000000000000000000000000000000000,group83), (0x12000000000000000000000000080014000000000000000000000000000000,group84), (0x38000000000000000000000001600000000000,group85), (0x800000000000000000000000000000000000000003800000000000000000000000000,group91), (0xa000000000000000000000000000c00000000000000000,group92), (0xc0000000000000000,group94), (0x1a00000000000000000000000000000000000003200000000000000000000000000,group95), (0xa8000000000000000000000000000d000000000000000000000000000000,group97), (0x280000000000000000000000000000000000000005400000000000000000000000100000000,group98), (0x12c000000000000000d80000000000000000000000000000000000000000000,group99), (0x4c00000000000000000000000000000000000004800000000,group100), (0x5c00000000000000000000000000004400000000000000000000000000000000000000000000000,group101), (0x4800000000000000000000200000000000002c00000000000000000000000000,group102), (0x84f5e2508000397a33aa0f5010b03312d7daebc92800030000000000,group103), (0x7016073c000000000000000000000000000000000000004c00000000000000000000000000007400,group104), (0x18080070000000000000000000000050200d35e000000000000000000000,group105), (0x64000000000000000000000000482a01ac00000000000000000000e010031,group106), (0x180000000000000000680000000000000000c0000000000000000000000000000000,group109), (0x1000000000000000500000000000001c000000000000014000000000000000e800000000,group110), (0xb0000000000000000120000000000000080000000000000000000000000000280000000000000000,group111), (0x380000000000000000000000d80000000000000680000000000000d80000000000000,group112), (0x1700000000000001300000000000000000000000000000002c000000000000010000000000000,group113), (0x1d000000000000000000000006000000000000000060000000000000000000000020000000000,group114), (0x11000000000000018000000000000015000000000000000078000000000000002600000000000,group115), (0x8000000000000001a0000000000000000000005800000000000000540000000000000780000000,group116), (0x680000000000000380000000000000c00000000000000048000000000000,group117), (0x4c00000000000005400000000000003000000000000001c000000000000000c0,group118), (0xa000000000000000000000000000001500000000000000d,group119), (0x98000000000000000000000000000000000000000000000000000000000000000000000000000000,group133), (0x1000000000020000000000005800000000000000000000000340005400,group134), (0x15cf6edcea8ac0700000000000000000000000000000000000000000000000000000000000000000,group138), (0x34657e0c000d76cd01c0c6fab00010003771d4003226c56023000177990fd5b3859b000038998e0d,group139), (0x14865b1d90006a414506140394381396ef800054000cafc00399,group140), (0x1500000000000000000140000000001900002b00000000000000,group144)] (Packet.add 8 q8160 (Packet.add 23 q8161 (Packet.add 14 q8162 (Packet.add 11 q8163 (Packet.add 2 q8164 (partial_zero s)))))) (by decide +kernel)
lemma q8165 : Good s t8165 := Bundle.recover ready fiveMask_ok wiredM80R21S0 5 (by decide) t8165 p825 (by decide +kernel) (by decide +kernel)
lemma q8166 : Good s t8166 := Bundle.recover ready fiveMask_ok wiredM80R28S1 15 (by decide) t8166 p119 (by decide +kernel) (by decide +kernel)
lemma q8167 : Good s t8167 := Bundle.recover ready fiveMask_ok wiredM80R24S0 20 (by decide) t8167 q4920 (by decide +kernel) (by decide +kernel)
lemma p1622 : Good s v1622 := Short.verify (d:=stride) hs stream_ok v1622 [(0x9000000000000000000000000000000000000000000000,group22), (0x4409001c0002e7db7802000058000cb4000000306000900000000cd2c12,group24), (0x945a379b3024b9e3ea9a96c4fc74aad001500000000003000a00088524e503800880800001504000,group25), (0x2ec16bc24412360003b3f71bc5ab8000000000000000007aa857b8fba2e27be64f6d2606ee7649f3,group26), (0xca49c8f1824e8dcd169cbf649de4d2e0c2b8,group27), (0x1c0030400017001600600000000001cf0014005ba900002100000000000000,group28), (0xdf021bc7b15b0ca00000000000000000000000000000000000000000000000000000000000000000,group29), (0xe449b9269246e8f99702011d40282a15278dcc3aa5de8269057e20ee162394885cc17b4675356ab7,group30), (0xd0015bdc143c6115646f7eb0c6250a,group31), (0x1801b0740060000000000000f000000000000000000000000000000002e000000000000000000000,group32), (0x20060010000000000f00347e93a038000a03400600002009002203801600000000000010002c00,group33), (0x3c00600e003c00002c80001d05c00e8000d02400001805800180005004006c00e001e7800018045,group34), (0x9680030000000007000f280a748180001a02000e058002f0150000088000900000040500080d000b,group35), (0x73f805ab120005b567503e8609817063960c83c0,group36), (0x600000000000001220000114d32580000000000320002e2f140e,group37), (0x47b948846454427dcec78eb1d580db88dc6e8bdba14d50355bd5f033666418039c64f9c577bc0000,group40), (0x6f9c0bba09aceefa1973c91e0392d87b1c158b28334c7350412196b7ac7b0241624435222d143c57,group41), (0x16600000000085f57a22634da92dc8e6227510d1189c7968b955f22413b4c30d2f8d705b,group42), (0x77630370b9231218f10882a102c89b3ea00ef83089c7cc6000000000000000000000000000000000,group43), (0x1adc6beb4aa372c00005e8c28918b743150adbbbaab2dd43a5919823699586aea60,group44), (0x2f7e35427b90cc84480000a80169a99a8ce80000000000000000000000,group60), (0x10000000000000000000000000000037100000000000000000000000000020000000,group61), (0xd0000000000000000000000000000000000000000000000000000000000000000000070000000000,group62), (0xe8000000000000000000000000040000000000000000000000000000000005000000000000000000,group65), (0xb800000000000000000000000000000000000000000000000000000000000000000000,group66), (0x60000000000000000000001e00000000000000000000001e0000000000000000,group67), (0x1600000000000,group68), (0x12000000000000000000000000003400000000000000000,group69), (0x600000000000000000000000000038000000000000000000000002e000000,group70), (0x100000000000000000,group71), (0xa0000070000000000000000000000000,group72), (0x652c41c3e876ee72406acc011b616000000000000000000000000000000,group78), (0x2bbf5c4900000e80000000000000000000000000000000e0,group79), (0xd000000000000000000000000000000000500000c80000000000000,group80), (0xf0000000000000000000000000000c00000000000000000000000000001800000d,group81), (0xf96c246003a00000000000000000000000005000000000000000000000001c0000000000,group82), (0x800000000000000000000000b801e0000000000000000000000000000000000000000,group83), (0xe0000000000000000000000000e8019000000000000000000000000000000,group84), (0x32000000000000000000000001200000000000,group85), (0x7000000000000000000000000000000000000000001a00000000000000000000000000,group91), (0x1e000000000000000000000000000400000000000000000,group92), (0x1c0000000000000000,group94), (0x700000000000000000000000000000000000002000000000000000000000000000,group95), (0xb00000000000000000000000000016000000000000000000000000000000,group97), (0x1800000000000000000000000000000000000000040000000000000000000000003c0000000,group98), (0x1da000000000000000780000000000000000000000000000000000000000000,group99), (0x4c0000000000000000000000000000000000000c800000000,group100), (0x1800000000000000000000000000003000000000000000000000000000000000000000000000000,group101), (0x6c00000000000000000000a00000000000003a00000000000000000000000000,group102), (0x28f60bc6800b52467d7573131026b0cdc0aa4cde6480130000000000,group103), (0x401e0b14000000000000000000000000000000000000007800000000000000000000000000002800,group104), (0xb80808540000000000000000000000780e037bc000000000000000000000,group105), (0xd100000000000000000000000008360d7400000000000000000002c0b805a,group106), (0x240000000000000000e80000000000000002a0000000000000000000000000000000,group109), (0x1800000000000000500000000000000100000000000001d0000000000000008000000000,group110), (0x980000000000000000e00000000000003800000000000003c0000000000000140000000000000000,group111), (0x280000000000000000000000700000000000000700000000000000600000000000000,group112), (0xb00000000000001100000000000000000000000000000005c000000000000040000000000000,group113), (0x8000000000000000000000004000000000000000048000000000000000000000010000000000,group114), (0x10000000000000003000000000000007000000000000000078000000000000000000000000000,group115), (0x38000000000000002a00000000000000000000050000000000000006800000000000000c0000000,group116), (0x300000000000000c0000000000000002c000000000000,group117), (0x2800000000000005000000000000007000000000000003c00000000000000220,group118), (0x60000000000000000000000000000002000000000000005,group119), (0x38000000000000000000000000000000000000000000000000000000000000000000000000000000,group133), (0xa00000000140000000000006400000000000000000000000300000c00,group134), (0x4f3aecc6b28ba7800000000000000000000000000000000000000000000000000000000000000000,group138), (0x2c1cb7ec0031b53c39a6068b700015000e05580047b443de1d0000c0f1c253b7141700001db4c5f8,group139), (0xa582bdf2800414119e6460332e5f213cc00005000665bd0004d,group140), (0x1900000000000000000260000000000400013a00000000000000,group144)] (Packet.add 23 q8165 (Packet.add 8 q8166 (Packet.add 10 q8167 (Packet.add 23 q8161 (Packet.add 25 q8162 (Packet.add 12 q8163 (Packet.add 21 q8164 (Packet.add 29 p1621 (partial_zero s))))))))) (by decide +kernel)
lemma q8168 : Good s t8168 := Quick.move hs ready readyGate18 t8168 p832 (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def cells152 : List ℕ := [rawCell9728, rawCell9729, rawCell9730, rawCell9731, rawCell9732, rawCell9733, rawCell9734, rawCell9735, rawCell9736, rawCell9737, rawCell9738, rawCell9739, rawCell9740, rawCell9741, rawCell9742, rawCell9743, rawCell9744, rawCell9745, rawCell9746, rawCell9747, rawCell9748, rawCell9749, rawCell9750, rawCell9751, rawCell9752, rawCell9753, rawCell9754, rawCell9755, rawCell9756, rawCell9757, rawCell9758, rawCell9759, rawCell9760, rawCell9761, rawCell9762, rawCell9763, rawCell9764, rawCell9765, rawCell9766, rawCell9767, rawCell9768, rawCell9769, rawCell9770, rawCell9771, rawCell9772, rawCell9773, rawCell9774, rawCell9775, rawCell9776, rawCell9777, rawCell9778, rawCell9779, rawCell9780, rawCell9781, rawCell9782, rawCell9783, rawCell9784, rawCell9785, rawCell9786, rawCell9787, rawCell9788, rawCell9789, rawCell9790, rawCell9791]
noncomputable def group152 : Short.Bucket s stream stride := ⟨cells152,by decide +kernel,directPush (x:=rawCell9728) (by decide +kernel) q8108 (directPush (x:=rawCell9729) (by decide +kernel) q8109 (directPush (x:=rawCell9730) (by decide +kernel) q8110 (directPush (x:=rawCell9731) (by decide +kernel) q8111 (directPush (x:=rawCell9732) (by decide +kernel) q8112 (directPush (x:=rawCell9733) (by decide +kernel) q8113 (directPush (x:=rawCell9734) (by decide +kernel) q8114 (directPush (x:=rawCell9735) (by decide +kernel) q8115 (directPush (x:=rawCell9736) (by decide +kernel) q8116 (directPush (x:=rawCell9737) (by decide +kernel) q8117 (directPush (x:=rawCell9738) (by decide +kernel) q8118 (directPush (x:=rawCell9739) (by decide +kernel) q8119 (directPush (x:=rawCell9740) (by decide +kernel) q8120 (directPush (x:=rawCell9741) (by decide +kernel) q8121 (directPush (x:=rawCell9742) (by decide +kernel) q8122 (directPush (x:=rawCell9743) (by decide +kernel) q8123 (directPush (x:=rawCell9744) (by decide +kernel) q8124 (directPush (x:=rawCell9745) (by decide +kernel) q8125 (directPush (x:=rawCell9746) (by decide +kernel) q8126 (directPush (x:=rawCell9747) (by decide +kernel) q8127 (directPush (x:=rawCell9748) (by decide +kernel) q8128 (directPush (x:=rawCell9749) (by decide +kernel) q8129 (directPush (x:=rawCell9750) (by decide +kernel) q8130 (directPush (x:=rawCell9751) (by decide +kernel) q8131 (directPush (x:=rawCell9752) (by decide +kernel) q8132 (directPush (x:=rawCell9753) (by decide +kernel) q8133 (directPush (x:=rawCell9754) (by decide +kernel) q8134 (directPush (x:=rawCell9755) (by decide +kernel) q8135 (directPush (x:=rawCell9756) (by decide +kernel) q8136 (directPush (x:=rawCell9757) (by decide +kernel) q8137 (directPush (x:=rawCell9758) (by decide +kernel) q8138 (directPush (x:=rawCell9759) (by decide +kernel) q8139 (directPush (x:=rawCell9760) (by decide +kernel) q8140 (directPush (x:=rawCell9761) (by decide +kernel) q8141 (directPush (x:=rawCell9762) (by decide +kernel) q8142 (directPush (x:=rawCell9763) (by decide +kernel) q8143 (directPush (x:=rawCell9764) (by decide +kernel) q8144 (directPush (x:=rawCell9765) (by decide +kernel) q8145 (directPush (x:=rawCell9766) (by decide +kernel) q8146 (directPush (x:=rawCell9767) (by decide +kernel) q8147 (directPush (x:=rawCell9768) (by decide +kernel) q8148 (directPush (x:=rawCell9769) (by decide +kernel) q8149 (directPush (x:=rawCell9770) (by decide +kernel) q8150 (directPush (x:=rawCell9771) (by decide +kernel) q8151 (directPush (x:=rawCell9772) (by decide +kernel) q8152 (directPush (x:=rawCell9773) (by decide +kernel) q8153 (directPush (x:=rawCell9774) (by decide +kernel) q8154 (directPush (x:=rawCell9775) (by decide +kernel) q8155 (directPush (x:=rawCell9776) (by decide +kernel) q8156 (directPush (x:=rawCell9777) (by decide +kernel) q8157 (directPush (x:=rawCell9778) (by decide +kernel) q8158 (directPush (x:=rawCell9779) (by decide +kernel) q8159 (directPush (x:=rawCell9780) (by decide +kernel) p1620 (directPush (x:=rawCell9781) (by decide +kernel) q8160 (directPush (x:=rawCell9782) (by decide +kernel) q8161 (directPush (x:=rawCell9783) (by decide +kernel) q8162 (directPush (x:=rawCell9784) (by decide +kernel) q8163 (directPush (x:=rawCell9785) (by decide +kernel) q8164 (directPush (x:=rawCell9786) (by decide +kernel) p1621 (directPush (x:=rawCell9787) (by decide +kernel) q8165 (directPush (x:=rawCell9788) (by decide +kernel) q8166 (directPush (x:=rawCell9789) (by decide +kernel) q8167 (directPush (x:=rawCell9790) (by decide +kernel) p1622 (directPush (x:=rawCell9791) (by decide +kernel) q8168 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q8169 : Good s t8169 := Bundle.recover ready fiveMask_ok wiredM80R24S0 25 (by decide) t8169 q3309 (by decide +kernel) (by decide +kernel)
lemma q8170 : Good s t8170 := shift hs t8170 36318243454979 0x45e0074e50003000e3f0057d7000e000f4b00583a00190011b700585e001300557b0031a5001a0055df003202001a0059f80032040015005aa0003333001a005aa20032ea0001005ed20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8171 : Good s t8171 := shift hs t8171 36318243455010 0x3450074e50003000ca40057d7000e000f1900583a0019000f4b00585e00130051310031a5001a0055f5003202001a0055df0032040015005a82003333001a005aa00032ea0001005aa20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8172 : Good s t8172 := shift hs t8172 36318243455041 0x3590074e50003000c760057d7000e000f6000583a0019000f1900585e001300511d0031a5001a0055fc003202001a0055f50032040015005a70003333001a005a820032ea0001005aa00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8173 : Good s t8173 := shift hs t8173 36318243455072 0x4480074e50003000e270057d7000e00119300583a0019000f6000585e00130055380031a5001a0059aa003202001a0055fc0032040015005eb6003333001a005a700032ea0001005a820033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8174 : Good s t8174 := shift hs t8174 36318243455040 0x780074e500080002dc0057d700050002de0057fa001c00044800583a000900035900585e00120014c000323f0015000e0e003192000a000e14003290000f000c550031f40018000e27003202000d000c76003204001a0010aa0032a90007000e6500321e0005000ca300324800020011930033330016000f600032ea000d000f190033b6000d0055490016ab00180055380012d8001700511d00130d000f0059aa0017b800090055fc0013d100130055f50017f60013005a040017f4001b0056030013bb00130056150018260014005eb600235e0005005a70001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8175 : Good s t8175 := shift hs t8175 36318243455040 0x30600587b00100002dc0057d7000a0002de0057fa001800044800583a001700035900585e000a000fce00349f00070014c000323f0012000e100031ac001d000dd20031a80003000e0e00319200120010730031cd0009000e5a0031ba0012000c3e0031a60018000c3d0031a5000d000e3a0031db0019000cba0031f90002000e14003290001e000c550031f4000f000e270032020016000c7600320400100010aa0032a90003000e6500321e000d000ca300324800180011930033330008000f600032ea000d000f190033b6001d0055490016ab000600559700127c00030051050012fc00060055380012d8001200511d00130d00170059da001a5b00090055eb0015e2001b0055d6001a8900020055fc0013d100020055f50017f6000b005a040017f400010056030013bb0003005615001826000b005eb600235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8176 : Good s t8176 := shift hs t8176 36318243456002 0x2f20074e50003000c720057d7000e000c9400583a0019000e8400585e001300559c0031a5001a005122003202001a00558e0032040015005615003333001a0056100032ea0001005a1d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8177 : Good s t8177 := shift hs t8177 36318243456033 0x22e0074e50003000b9c0057d7000e000ca300583a0019000c9400585e00130050ff0031a5001a005127003202001a0051220032040015005603003333001a0056150032ea00010056100033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8178 : Good s t8178 := shift hs t8178 36318243456064 0x2de0074e50003000c550057d7000e000e6500583a0019000ca300585e00130055480031a5001a00554c003202001a0051270032040015005a04003333001a0056030032ea00010056150033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8179 : Good s t8179 := shift hs t8179 36318243456032 0x200074e500080002020057d700050003490057fa001c0002de00583a000900022e00585e001200119f00323f00150010e9003192000a000e03003290000f000e760031f40018000c55003202000d000b9c003204001a0015070032a900070010aa00321e0005000e680032480002000e650033330016000ca30032ea000d000c940033b6000d00507a0016ab00180055480012d800170050ff00130d000f00554c0017b800090051270013d100130051220017f60013005a0b0017f4001b0056340013bb00130055e90018260014005a0400235e0005005603001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8180 : Good s t8180 := shift hs t8180 36318243456032 0x23900587b00100002020057d7000a0003490057fa00180002de00583a001700022e00585e000a000ed900349f000700119f00323f0012000c590031ac001d000c820031a800030010e90031920012000e0e0031cd0009000ca10031ba0012000b890031a60018000c790031a5000d000c3d0031db0019000b900031f90002000e03003290001e000e760031f4000f000c550032020016000b9c00320400100015070032a900030010aa00321e000d000e680032480018000e650033330008000ca30032ea000d000c940033b6001d00507a0016ab000600509900127c0003004bce0012fc00060055480012d800120050ff00130d0017005538001a5b000900511d0015e2001b005131001a8900020051270013d100020051220017f6000b005a0b0017f400010056340013bb00030055e9001826000b005a0400235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8181 : Good s t8181 := shift hs t8181 36318243457056 0x3490074e50003000e760057d7000e0010aa00583a0019000e6800585e00130055ea0031a5001a0055a2003202001a0051320032040015005a0b003333001a0056340032ea00010055e90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8182 : Good s t8182 := shift hs t8182 36318243457024 0x530074e5000800033e0057d700050004800057fa001c00034900583a000900036500585e00120017f800323f001500189d003192000a001650003290000f0016740031f40018000e76003202000d000ea7003204001a001a0e0032a9000700150700321e000500156400324800020010aa0033330016000e680032ea000d000ed40033b6000d0056b00016ab00180055ea0012d8001700580d00130d000f0055a20017b800090051320013d1001300576c0017f60013005cc00017f4001b0059340013bb0013005ceb0018260014005a0b00235e0005005634001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8183 : Good s t8183 := shift hs t8183 36318243457024 0x39800587b001000033e0057d7000a0004800057fa001800034900583a001700036500585e000a00112900349f00070017f800323f0012000dff0031ac001d0014a90031a8000300189d00319200120010e90031cd00090011a70031ba0012000de20031a600180010bc0031a5000d000c790031db0019000cac0031f90002001650003290001e0016740031f4000f000e760032020016000ea70032040010001a0e0032a9000300150700321e000d00156400324800180010aa0033330008000e680032ea000d000ed40033b6001d0056b00016ab00060050d500127c00030052190012fc00060055ea0012d8001200580d00130d0017005548001a5b00090050ff0015e2001b00559c001a8900020051320013d1000200576c0017f6000b005cc00017f400010059340013bb0003005ceb001826000b005a0b00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8184 : Good s t8184 := shift hs t8184 36318243458048 0x4800074e500030016740057d7000e00150700583a001900156400585e0013005cf50031a5001a005954003202001a00591e0032040015005cc0003333001a0059340032ea0001005ceb0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8185 : Good s t8185 := shift hs t8185 36318243457024 0x530074e500020002a10057e4001c00033e0057d700040004800057fa001b00034900583a001600036500585e000d00112900349f00150017f800323f000a000dff0031ac000a00189d0031920015000de20031a60018000c790031db0005000cac0031f9000200165000329000130016740031f40009000e760032020018000ea70032040011001a0e0032a9001400150700321e0002001564003248000c0010aa0033330006000e680032ea000b000ed40033b6000b0056b00016ab0007005cf50016fc0018005548001a5b001b0050ff0015e2001300559c001a89001400595400139a001800591e00139700110055a20017b8000e0051320013d1000b00576c0017f6000b005cc00017f4001c0059340013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8186 : Good s t8186 := Bundle.recover ready fiveMask_ok wiredM80R6S0 0 (by decide) t8186 q6333 (by decide +kernel) (by decide +kernel)
lemma q8187 : Good s t8187 := shift hs t8187 36318243487746 0x2e30074e50003000e850057d7000e000ca400583a0019000e3f00585e00130050db0031a5001a0055d7003202001a005a1e00320400150055f5003333001a0055df0032ea00010059f80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8188 : Good s t8188 := shift hs t8188 36318243487777 0x2240074e50003000c730057d7000e000c7600583a0019000ca400585e0013004bce0031a5001a0055c9003202001a0055d700320400150055fc003333001a0055f50032ea00010055df0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8189 : Good s t8189 := shift hs t8189 36318243487808 0x2dc0074e50003000e140057d7000e000e2700583a0019000c7600585e00130050990031a5001a0059d2003202001a0055c900320400150059aa003333001a0055fc0032ea00010055f50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8190 : Good s t8190 := shift hs t8190 36318243487776 0x150074e500080002ac0057d700050002020057fa001c0002dc00583a000900022400585e001200115700323f0015000c82003192000a0010d8003290000f000e030031f40018000e14003202000d000c73003204001a000e760032a90007000c5500321e0005000b9c0032480002000e270033330016000c760032ea000d000ca40033b6000d0055660016ab00180050990012d80017004bce00130d000f0059d20017b800090055c90013d100130055d70017f6001300554c0017f4001b0051270013bb001300512200182600140059aa00235e00050055fc001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8191 : Good s t8191 := shift hs t8191 36318243487776 0x21b00587b00100002ac0057d7000a0002020057fa00180002dc00583a001700022400585e000a000d3c00349f000700115700323f0012000c640031ac001d000deb0031a80003000c820031920012000dd20031cd0009000c870031ba0012000c520031a60018000b890031a5000d000c3e0031db0019000b8b0031f900020010d8003290001e000e030031f4000f000e140032020016000c730032040010000e760032a90003000c5500321e000d000b9c0032480018000e270033330008000c760032ea000d000ca40033b6001d0055660016ab000600557300127c00030050dc0012fc00060050990012d80012004bce00130d0017005597001a5b00090051050015e2001b0050e3001a8900020055c90013d100020055d70017f6000b00554c0017f400010051270013bb0003005122001826000b0059aa00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8192 : Good s t8192 := shift hs t8192 36318243488769 0x2040074e50003000e2d0057d7000e000b9c00583a0019000c7200585e00130052190031a5001a0050f9003202001a00570c0032040015005127003333001a0051220032ea000100558e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8193 : Good s t8193 := shift hs t8193 36318243488800 0x2020074e50003000e030057d7000e000c5500583a0019000b9c00585e00130050d50031a5001a0055a9003202001a0050f9003204001500554c003333001a0051270032ea00010051220033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8194 : Good s t8194 := shift hs t8194 36318243488768 0x140074e500080003370057d7000500033e0057fa001c00020200583a000900020400585e0012000ee500323f00150014a9003192000a00167c003290000f0016500031f40018000e03003202000d000e2d003204001a0016740032a90007000e7600321e0005000ea70032480002000c550033330016000b9c0032ea000d000c720033b6000d0056ae0016ab00180050d50012d8001700521900130d000f0055a90017b800090050f90013d1001300570c0017f600130055a20017f4001b0051320013bb001300576c001826001400554c00235e0005005127001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8195 : Good s t8195 := shift hs t8195 36318243488768 0x28c00587b00100003370057d7000a00033e0057fa001800020200583a001700020400585e000a000c8000349f0007000ee500323f0012000c770031ac001d00146a0031a800030014a90031920012000c820031cd0009000ca50031ba0012000e0a0031a60018000de20031a5000d000b890031db0019000b8f0031f9000200167c003290001e0016500031f4000f000e030032020016000e2d00320400100016740032a90003000e7600321e000d000ea70032480018000c550033330008000b9c0032ea000d000c720033b6001d0056ae0016ab00060050e200127c00030052550012fc00060050d50012d8001200521900130d0017005099001a5b0009004bce0015e2001b0050db001a8900020050f90013d1000200570c0017f6000b0055a20017f400010051320013bb000300576c001826000b00554c00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8196 : Good s t8196 := shift hs t8196 36318243489792 0x33e0074e500030016500057d7000e000e7600583a0019000ea700585e00130057dd0031a5001a005851003202001a00584000320400150055a2003333001a0051320032ea000100576c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8197 : Good s t8197 := shift hs t8197 36318243488768 0x140074e500020001cb0057e4001c0003370057d7000400033e0057fa001b00020200583a001600020400585e000d000c8000349f0015000ee500323f000a000c770031ac000a0014a90031920015000e0a0031a60018000b890031db0005000b8f0031f9000200167c00329000130016500031f40009000e030032020018000e2d00320400110016740032a90014000e7600321e0002000ea7003248000c000c550033330006000b9c0032ea000b000c720033b6000b0056ae0016ab00070057dd0016fc0018005099001a5b001b004bce0015e200130050db001a89001400585100139a001800584000139700110055a90017b8000e0050f90013d1000b00570c0017f6000b0055a20017f4001c0051320013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8198 : Good s t8198 := Bundle.recover ready fiveMask_ok wiredM80R9S0 0 (by decide) t8198 q6333 (by decide +kernel) (by decide +kernel)
lemma q8199 : Good s t8199 := shift hs t8199 36318243520513 0x2db0074e500030011260057d7000e000c7300583a0019000e8500585e00130052550031a5001a0055ee003202001a005b8d00320400150055c9003333001a0055d70032ea0001005a1e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8200 : Good s t8200 := shift hs t8200 36318243520544 0x2ac0074e500030010d80057d7000e000e1400583a0019000c7300585e00130050e20031a5001a0059f4003202001a0055ee00320400150059d2003333001a0055c90032ea00010055d70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8201 : Good s t8201 := shift hs t8201 36318243520512 0x520074e500080004910057d700050003370057fa001c0002ac00583a00090002db00585e001200116b00323f001500146a003192000a001a10003290000f00167c0031f400180010d8003202000d001126003204001a0016500032a90007000e0300321e0005000e2d0032480002000e140033330016000c730032ea000d000e850033b6000d005bff0016ab00180050e20012d8001700525500130d000f0059f40017b800090055ee0013d10013005b8d0017f600130055a90017f4001b0050f90013bb001300570c00182600140059d200235e00050055c9001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8202 : Good s t8202 := shift hs t8202 36318243520512 0x37b00587b00100004910057d7000a0003370057fa00180002ac00583a00170002db00585e000a000e5400349f000700116b00323f001200111b0031ac001d0017cf0031a8000300146a0031920012000deb0031cd0009000e150031ba00120014920031a60018000e0a0031a5000d000c520031db0019000c6c0031f90002001a10003290001e00167c0031f4000f0010d8003202001600112600320400100016500032a90003000e0300321e000d000e2d0032480018000e140033330008000c730032ea000d000e850033b6001d005bff0016ab000600579000127c000300574f0012fc00060050e20012d8001200525500130d0017005573001a5b00090050dc0015e2001b005598001a8900020055ee0013d10002005b8d0017f6000b0055a90017f400010050f90013bb000300570c001826000b0059d200235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8203 : Good s t8203 := shift hs t8203 36318243521536 0x3370074e5000300167c0057d7000e000e0300583a0019000e2d00585e00130057cc0031a5001a005871003202001a00584500320400150055a9003333001a0050f90032ea000100570c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8204 : Good s t8204 := shift hs t8204 36318243520512 0x520074e500020003050057e4001c0004910057d700040003370057fa001b0002ac00583a00160002db00585e000d000e5400349f001500116b00323f000a00111b0031ac000a00146a00319200150014920031a60018000c520031db0005000c6c0031f90002001a10003290001300167c0031f400090010d8003202001800112600320400110016500032a90014000e0300321e0002000e2d003248000c000e140033330006000c730032ea000b000e850033b6000b005bff0016ab00070057cc0016fc0018005573001a5b001b0050dc0015e20013005598001a89001400587100139a001800584500139700110059f40017b8000e0055ee0013d1000b005b8d0017f6000b0055a90017f4001c0050f90013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8205 : Good s t8205 := Bundle.recover ready fiveMask_ok wiredM80R9S0 5 (by decide) t8205 q6339 (by decide +kernel) (by decide +kernel)
lemma q8206 : Good s t8206 := Bundle.recover ready fiveMask_ok wiredM80R6S0 5 (by decide) t8206 q6344 (by decide +kernel) (by decide +kernel)
lemma q8207 : Good s t8207 := shift hs t8207 36318243553280 0x4910074e50003001a100057d7000e0010d800583a001900112600585e00130058650031a5001a005c72003202001a005c7d00320400150059f4003333001a0055ee0032ea0001005b8d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8208 : Good s t8208 := Bundle.recover ready fiveMask_ok wiredM80R9S0 10 (by decide) t8208 q6343 (by decide +kernel) (by decide +kernel)
lemma q8209 : Good s t8209 := Bundle.recover ready fiveMask_ok wiredM80R9S0 15 (by decide) t8209 q6344 (by decide +kernel) (by decide +kernel)
lemma q8210 : Good s t8210 := shift hs t8210 36318244503585 0x21f0074e50003000b8b0057d7000e000cba00583a0019000cb200585e001300510f0031a5001a005105003202001a0050e300320400150055eb003333001a0055d60032ea00010055dd0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8211 : Good s t8211 := shift hs t8211 36318244503616 0x2be0074e50003000c3e0057d7000e000e3a00583a0019000cba00585e00130055390031a5001a005597003202001a00510500320400150059da003333001a0055eb0032ea00010055d60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8212 : Good s t8212 := shift hs t8212 36318244503584 0x190074e500080001dc0057d700050001dd0057fa001c0002be00583a000900021f00585e001200115900323f0015000c59003192000a000c52003290000f000b890031f40018000c3e003202000d000b8b003204001a000c790032a90007000c3d00321e0005000b900032480002000e3a0033330016000cba0032ea000d000cb20033b6000d0055450016ab00180055390012d8001700510f00130d000f0055970017b800090051050013d100130050e30017f600130055380017f4001b00511d0013bb001300513100182600140059da00235e00050055eb001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8213 : Good s t8213 := shift hs t8213 36318244503584 0x22700587b00100001dc0057d7000a0001dd0057fa00180002be00583a001700021f00585e000a000e5e00349f000700115900323f0012000f780031ac001d000c640031a80003000c590031920012000e100031cd0009000c900031ba0012000c320031a60018000c2a0031a5000d000dee0031db0019000c750031f90002000c52003290001e000b890031f4000f000c3e0032020016000b8b0032040010000c790032a90003000c3d00321e000d000b900032480018000e3a0033330008000cba0032ea000d000cb20033b6001d0055450016ab000600554900127c00030050fe0012fc00060055390012d8001200510f00130d00170059fd001a5b00090055c70015e2001b0055a3001a8900020051050013d100020050e30017f6000b0055380017f4000100511d0013bb0003005131001826000b0059da00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8214 : Good s t8214 := shift hs t8214 36318244504577 0x1e70074e50003000b8f0057d7000e000b9000583a0019000c7800585e00130056260031a5001a004bce003202001a0050db003204001500511d003333001a0051310032ea000100557b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8215 : Good s t8215 := shift hs t8215 36318244504608 0x1dd0074e50003000b890057d7000e000c3d00583a0019000b9000585e001300556d0031a5001a005099003202001a004bce0032040015005538003333001a00511d0032ea00010051310033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8216 : Good s t8216 := shift hs t8216 36318244504576 0x110074e500080001cb0057d700050002a10057fa001c0001dd00583a00090001e700585e0012000ece00323f0015000dff003192000a000e0a003290000f000de20031f40018000b89003202000d000b8f003204001a0010bc0032a90007000c7900321e0005000cac0032480002000c3d0033330016000b900032ea000d000c780033b6000d00556e0016ab001800556d0012d8001700562600130d000f0050990017b80009004bce0013d100130050db0017f600130055480017f4001b0050ff0013bb001300559c001826001400553800235e000500511d001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8217 : Good s t8217 := shift hs t8217 36318244504576 0x22900587b00100001cb0057d7000a0002a10057fa00180001dd00583a00170001e700585e000a000c2300349f0007000ece00323f0012000e280031ac001d000c770031a80003000dff0031920012000c590031cd0009000c8d0031ba0012000c2b0031a60018000f920031a5000d000c2a0031db0019000c810031f90002000e0a003290001e000de20031f4000f000b890032020016000b8f00320400100010bc0032a90003000c7900321e000d000cac0032480018000c3d0033330008000b900032ea000d000c780033b6001d00556e0016ab000600507a00127c00030051090012fc000600556d0012d8001200562600130d0017005539001a5b000900510f0015e2001b0055a0001a890002004bce0013d100020050db0017f6000b0055480017f400010050ff0013bb000300559c001826000b00553800235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8218 : Good s t8218 := shift hs t8218 36318244505600 0x2a10074e50003000de20057d7000e000c7900583a0019000cac00585e0013005b620031a5001a0050d5003202001a0052190032040015005548003333001a0050ff0032ea000100559c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8219 : Good s t8219 := shift hs t8219 36318244504576 0x110074e5000200029b0057e4001c0001cb0057d700040002a10057fa001b0001dd00583a00160001e700585e000d000c2300349f0015000ece00323f000a000e280031ac000a000dff0031920015000c2b0031a60018000c2a0031db0005000c810031f90002000e0a0032900013000de20031f40009000b890032020018000b8f00320400110010bc0032a90014000c7900321e0002000cac003248000c000c3d0033330006000b900032ea000b000c780033b6000b00556e0016ab0007005b620016fc0018005539001a5b001b00510f0015e200130055a0001a8900140050d500139a001800521900139700110050990017b8000e004bce0013d1000b0050db0017f6000b0055480017f4001c0050ff0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8220 : Good s t8220 := Bundle.recover ready fiveMask_ok wiredM80R12S0 0 (by decide) t8220 q6333 (by decide +kernel) (by decide +kernel)
lemma q8221 : Good s t8221 := Bundle.recover ready fiveMask_ok wiredM80R21S0 10 (by decide) t8221 q4974 (by decide +kernel) (by decide +kernel)
lemma q8222 : Good s t8222 := shift hs t8222 36318244536321 0x1e90074e50003000c6c0057d7000e000b8b00583a0019000c4c00585e00130051090031a5001a0050dc003202001a0055980032040015005105003333001a0050e30032ea00010055560033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8223 : Good s t8223 := shift hs t8223 36318244536352 0x1dc0074e50003000c520057d7000e000c3e00583a0019000b8b00585e001300507a0031a5001a005573003202001a0050dc0032040015005597003333001a0051050032ea00010050e30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8224 : Good s t8224 := shift hs t8224 36318244536320 0xd0074e500080003050057d700050001cb0057fa001c0001dc00583a00090001e900585e0012000ee600323f0015000c77003192000a001492003290000f000e0a0031f40018000c52003202000d000c6c003204001a000de20032a90007000b8900321e0005000b8f0032480002000c3e0033330016000b8b0032ea000d000c4c0033b6000d005a410016ab001800507a0012d8001700510900130d000f0055730017b800090050dc0013d100130055980017f600130050990017f4001b004bce0013bb00130050db001826001400559700235e0005005105001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8225 : Good s t8225 := shift hs t8225 36318244536320 0x23300587b00100003050057d7000a0001cb0057fa00180001dc00583a00170001e900585e000a000c6600349f0007000ee600323f0012000def0031ac001d00111b0031a80003000c770031920012000c640031cd0009000c9e0031ba0012000e400031a60018000c2b0031a5000d000c320031db0019000c5f0031f90002001492003290001e000e0a0031f4000f000c520032020016000c6c0032040010000de20032a90003000b8900321e000d000b8f0032480018000c3e0033330008000b8b0032ea000d000c4c0033b6001d005a410016ab000600556600127c00030055b90012fc000600507a0012d8001200510900130d0017005549001a5b00090050fe0015e2001b005569001a8900020050dc0013d100020055980017f6000b0050990017f40001004bce0013bb00030050db001826000b00559700235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8226 : Good s t8226 := shift hs t8226 36318244537344 0x1cb0074e50003000e0a0057d7000e000b8900583a0019000b8f00585e00130056b00031a5001a0050e2003202001a0052550032040015005099003333001a004bce0032ea00010050db0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8227 : Good s t8227 := shift hs t8227 36318244536320 0xd0074e5000200029a0057e4001c0003050057d700040001cb0057fa001b0001dc00583a00160001e900585e000d000c6600349f0015000ee600323f000a000def0031ac000a000c770031920015000e400031a60018000c320031db0005000c5f0031f900020014920032900013000e0a0031f40009000c520032020018000c6c0032040011000de20032a90014000b8900321e0002000b8f003248000c000c3e0033330006000b8b0032ea000b000c4c0033b6000b005a410016ab00070056b00016fc0018005549001a5b001b0050fe0015e20013005569001a8900140050e200139a001800525500139700110055730017b8000e0050dc0013d1000b0055980017f6000b0050990017f4001c004bce0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8228 : Good s t8228 := Bundle.recover ready fiveMask_ok wiredM80R21S0 15 (by decide) t8228 q4982 (by decide +kernel) (by decide +kernel)
lemma q8229 : Good s t8229 := shift hs t8229 36318244569088 0x3050074e500030014920057d7000e000c5200583a0019000c6c00585e00130056ae0031a5001a005790003202001a00574f0032040015005573003333001a0050dc0032ea00010055980033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8230 : Good s t8230 := Bundle.recover ready fiveMask_ok wiredM80R12S0 5 (by decide) t8230 q6342 (by decide +kernel) (by decide +kernel)
lemma q8231 : Good s t8231 := Bundle.recover ready fiveMask_ok wiredM80R12S0 10 (by decide) t8231 q6343 (by decide +kernel) (by decide +kernel)
lemma q8232 : Good s t8232 := Bundle.recover ready fiveMask_ok wiredM80R12S0 15 (by decide) t8232 q6344 (by decide +kernel) (by decide +kernel)
noncomputable def cells153 : List ℕ := [rawCell9792, rawCell9793, rawCell9794, rawCell9795, rawCell9796, rawCell9797, rawCell9798, rawCell9799, rawCell9800, rawCell9801, rawCell9802, rawCell9803, rawCell9804, rawCell9805, rawCell9806, rawCell9807, rawCell9808, rawCell9809, rawCell9810, rawCell9811, rawCell9812, rawCell9813, rawCell9814, rawCell9815, rawCell9816, rawCell9817, rawCell9818, rawCell9819, rawCell9820, rawCell9821, rawCell9822, rawCell9823, rawCell9824, rawCell9825, rawCell9826, rawCell9827, rawCell9828, rawCell9829, rawCell9830, rawCell9831, rawCell9832, rawCell9833, rawCell9834, rawCell9835, rawCell9836, rawCell9837, rawCell9838, rawCell9839, rawCell9840, rawCell9841, rawCell9842, rawCell9843, rawCell9844, rawCell9845, rawCell9846, rawCell9847, rawCell9848, rawCell9849, rawCell9850, rawCell9851, rawCell9852, rawCell9853, rawCell9854, rawCell9855]
noncomputable def group153 : Short.Bucket s stream stride := ⟨cells153,by decide +kernel,directPush (x:=rawCell9792) (by decide +kernel) q8169 (directPush (x:=rawCell9793) (by decide +kernel) q8170 (directPush (x:=rawCell9794) (by decide +kernel) q8171 (directPush (x:=rawCell9795) (by decide +kernel) q8172 (directPush (x:=rawCell9796) (by decide +kernel) q8173 (directPush (x:=rawCell9797) (by decide +kernel) q8174 (directPush (x:=rawCell9798) (by decide +kernel) q8175 (directPush (x:=rawCell9799) (by decide +kernel) q8176 (directPush (x:=rawCell9800) (by decide +kernel) q8177 (directPush (x:=rawCell9801) (by decide +kernel) q8178 (directPush (x:=rawCell9802) (by decide +kernel) q8179 (directPush (x:=rawCell9803) (by decide +kernel) q8180 (directPush (x:=rawCell9804) (by decide +kernel) q8181 (directPush (x:=rawCell9805) (by decide +kernel) q8182 (directPush (x:=rawCell9806) (by decide +kernel) q8183 (directPush (x:=rawCell9807) (by decide +kernel) q8184 (directPush (x:=rawCell9808) (by decide +kernel) q8185 (directPush (x:=rawCell9809) (by decide +kernel) q8186 (directPush (x:=rawCell9810) (by decide +kernel) q8187 (directPush (x:=rawCell9811) (by decide +kernel) q8188 (directPush (x:=rawCell9812) (by decide +kernel) q8189 (directPush (x:=rawCell9813) (by decide +kernel) q8190 (directPush (x:=rawCell9814) (by decide +kernel) q8191 (directPush (x:=rawCell9815) (by decide +kernel) q8192 (directPush (x:=rawCell9816) (by decide +kernel) q8193 (directPush (x:=rawCell9817) (by decide +kernel) q8194 (directPush (x:=rawCell9818) (by decide +kernel) q8195 (directPush (x:=rawCell9819) (by decide +kernel) q8196 (directPush (x:=rawCell9820) (by decide +kernel) q8197 (directPush (x:=rawCell9821) (by decide +kernel) q8198 (directPush (x:=rawCell9822) (by decide +kernel) q8199 (directPush (x:=rawCell9823) (by decide +kernel) q8200 (directPush (x:=rawCell9824) (by decide +kernel) q8201 (directPush (x:=rawCell9825) (by decide +kernel) q8202 (directPush (x:=rawCell9826) (by decide +kernel) q8203 (directPush (x:=rawCell9827) (by decide +kernel) q8204 (directPush (x:=rawCell9828) (by decide +kernel) q8205 (directPush (x:=rawCell9829) (by decide +kernel) q8206 (directPush (x:=rawCell9830) (by decide +kernel) q8207 (directPush (x:=rawCell9831) (by decide +kernel) q8208 (directPush (x:=rawCell9832) (by decide +kernel) q8209 (directPush (x:=rawCell9833) (by decide +kernel) q8210 (directPush (x:=rawCell9834) (by decide +kernel) q8211 (directPush (x:=rawCell9835) (by decide +kernel) q8212 (directPush (x:=rawCell9836) (by decide +kernel) q8213 (directPush (x:=rawCell9837) (by decide +kernel) q8214 (directPush (x:=rawCell9838) (by decide +kernel) q8215 (directPush (x:=rawCell9839) (by decide +kernel) q8216 (directPush (x:=rawCell9840) (by decide +kernel) q8217 (directPush (x:=rawCell9841) (by decide +kernel) q8218 (directPush (x:=rawCell9842) (by decide +kernel) q8219 (directPush (x:=rawCell9843) (by decide +kernel) q8220 (directPush (x:=rawCell9844) (by decide +kernel) q8221 (directPush (x:=rawCell9845) (by decide +kernel) q8222 (directPush (x:=rawCell9846) (by decide +kernel) q8223 (directPush (x:=rawCell9847) (by decide +kernel) q8224 (directPush (x:=rawCell9848) (by decide +kernel) q8225 (directPush (x:=rawCell9849) (by decide +kernel) q8226 (directPush (x:=rawCell9850) (by decide +kernel) q8227 (directPush (x:=rawCell9851) (by decide +kernel) q8228 (directPush (x:=rawCell9852) (by decide +kernel) q8229 (directPush (x:=rawCell9853) (by decide +kernel) q8230 (directPush (x:=rawCell9854) (by decide +kernel) q8231 (directPush (x:=rawCell9855) (by decide +kernel) q8232 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q8233 : Good s t8233 := Bundle.recover ready fiveMask_ok wiredM80R21S0 20 (by decide) t8233 q4987 (by decide +kernel) (by decide +kernel)
lemma q8234 : Good s t8234 := shift hs t8234 36318245552129 0x2d30074e50003000c5f0057d7000e000c7500583a0019000e6a00585e00130056370031a5001a0050fe003202001a00556900320400150055c7003333001a0055a30032ea00010059e20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8235 : Good s t8235 := shift hs t8235 36318245552160 0x2d80074e50003000c320057d7000e000dee00583a0019000c7500585e001300557f0031a5001a005549003202001a0050fe00320400150059fd003333001a0055c70032ea00010055a30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8236 : Good s t8236 := shift hs t8236 36318245552128 0x500074e5000800029a0057d7000500029b0057fa001c0002d800583a00090002d300585e001200132b00323f0015000e28003192000a000e40003290000f000c2b0031f40018000c32003202000d000c5f003204001a000f920032a90007000c2a00321e0005000c810032480002000dee0033330016000c750032ea000d000e6a0033b6000d005b880016ab001800557f0012d8001700563700130d000f0055490017b800090050fe0013d100130055690017f600130055390017f4001b00510f0013bb00130055a000182600140059fd00235e00050055c7001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8237 : Good s t8237 := shift hs t8237 36318245552128 0x32100587b001000029a0057d7000a00029b0057fa00180002d800583a00170002d300585e000a00107b00349f000700132b00323f001200146e0031ac001d000def0031a80003000e280031920012000f780031cd00090010140031ba0012000dfa0031a600180010530031a5000d00119c0031db00190011db0031f90002000e40003290001e000c2b0031f4000f000c320032020016000c5f0032040010000f920032a90003000c2a00321e000d000c810032480018000dee0033330008000c750032ea000d000e6a0033b6001d005b880016ab000600554500127c00030055ab0012fc000600557f0012d8001200563700130d00170059e8001a5b00090055e60015e2001b005a14001a8900020050fe0013d100020055690017f6000b0055390017f4000100510f0013bb00030055a0001826000b0059fd00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8238 : Good s t8238 := shift hs t8238 36318245553152 0x29b0074e50003000c2b0057d7000e000c2a00583a0019000c8100585e00130059f90031a5001a00507a003202001a0051090032040015005539003333001a00510f0032ea00010055a00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8239 : Good s t8239 := shift hs t8239 36318245552128 0x500074e500020005080057e4001c00029a0057d7000400029b0057fa001b0002d800583a00160002d300585e000d00107b00349f001500132b00323f000a00146e0031ac000a000e280031920015000dfa0031a6001800119c0031db00050011db0031f90002000e400032900013000c2b0031f40009000c320032020018000c5f0032040011000f920032a90014000c2a00321e0002000c81003248000c000dee0033330006000c750032ea000b000e6a0033b6000b005b880016ab00070059f90016fc00180059e8001a5b001b0055e60015e20013005a14001a89001400507a00139a001800510900139700110055490017b8000e0050fe0013d1000b0055690017f6000b0055390017f4001c00510f0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8240 : Good s t8240 := Bundle.recover ready fiveMask_ok wiredM80R21S0 25 (by decide) t8240 q4994 (by decide +kernel) (by decide +kernel)
lemma q8241 : Good s t8241 := Bundle.recover ready fiveMask_ok wiredM80R21S0 30 (by decide) t8241 q4995 (by decide +kernel) (by decide +kernel)
lemma q8242 : Good s t8242 := Bundle.recover ready fiveMask_ok wiredM80R21S0 35 (by decide) t8242 q4996 (by decide +kernel) (by decide +kernel)
lemma q8243 : Good s t8243 := shift hs t8243 36318245584896 0x29a0074e50003000e400057d7000e000c3200583a0019000c5f00585e001300556e0031a5001a005566003202001a0055b90032040015005549003333001a0050fe0032ea00010055690033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8244 : Good s t8244 := Bundle.recover ready fiveMask_ok wiredM80R21S0 40 (by decide) t8244 q4998 (by decide +kernel) (by decide +kernel)
lemma q8245 : Good s t8245 := Bundle.recover ready fiveMask_ok wiredM80R21S0 45 (by decide) t8245 q4999 (by decide +kernel) (by decide +kernel)
lemma q8246 : Good s t8246 := Bundle.recover ready fiveMask_ok wiredM80R21S0 50 (by decide) t8246 q5000 (by decide +kernel) (by decide +kernel)
lemma q8247 : Good s t8247 := Bundle.recover ready fiveMask_ok wiredM80R21S0 55 (by decide) t8247 q5001 (by decide +kernel) (by decide +kernel)
lemma q8248 : Good s t8248 := Bundle.recover ready fiveMask_ok wiredM80R21S1 0 (by decide) t8248 q5002 (by decide +kernel) (by decide +kernel)
lemma q8249 : Good s t8249 := Bundle.recover ready fiveMask_ok wiredM80R21S1 5 (by decide) t8249 q5003 (by decide +kernel) (by decide +kernel)
lemma q8250 : Good s t8250 := shift hs t8250 36318246600704 0x5080074e50003000dfa0057d7000e00119c00583a00190011db00585e0013005cac0031a5001a005545003202001a0055ab00320400150059e8003333001a0055e60032ea0001005a140033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8251 : Good s t8251 := Bundle.recover ready fiveMask_ok wiredM80R21S1 10 (by decide) t8251 q5005 (by decide +kernel) (by decide +kernel)
lemma q8252 : Good s t8252 := Bundle.recover ready fiveMask_ok wiredM80R21S1 15 (by decide) t8252 q5006 (by decide +kernel) (by decide +kernel)
lemma q8253 : Good s t8253 := Bundle.recover ready fiveMask_ok wiredM80R21S1 20 (by decide) t8253 q5007 (by decide +kernel) (by decide +kernel)
lemma q8254 : Good s t8254 := Bundle.recover ready fiveMask_ok wiredM80R21S1 25 (by decide) t8254 q5008 (by decide +kernel) (by decide +kernel)
lemma q8255 : Good s t8255 := Bundle.recover ready fiveMask_ok wiredM80R21S1 30 (by decide) t8255 q5009 (by decide +kernel) (by decide +kernel)
lemma q8256 : Good s t8256 := Bundle.recover ready fiveMask_ok wiredM80R21S1 35 (by decide) t8256 q5010 (by decide +kernel) (by decide +kernel)
lemma q8257 : Good s t8257 := Bundle.recover ready fiveMask_ok wiredM80R21S1 40 (by decide) t8257 q5011 (by decide +kernel) (by decide +kernel)
lemma q8258 : Good s t8258 := Bundle.recover ready fiveMask_ok wiredM80R21S1 45 (by decide) t8258 q5012 (by decide +kernel) (by decide +kernel)
lemma q8259 : Good s t8259 := Bundle.recover ready fiveMask_ok wiredM80R28S1 20 (by decide) t8259 q6516 (by decide +kernel) (by decide +kernel)
lemma q8260 : Good s t8260 := shift hs t8260 36318277009410 0x30d0074e50003000e0f0057d7000e000e9800583a00190010e100585e00130051580031a5001a005192003202001a005632003204001500565e003333001a0056670032ea0001005a7a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8261 : Good s t8261 := shift hs t8261 36318277009441 0x2430074e50003000c870057d7000e000e5a00583a0019000e9800585e0013004c890031a5001a00517f003202001a005192003204001500564c003333001a00565e0032ea00010056670033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8262 : Good s t8262 := shift hs t8262 36318277009472 0x3060074e50003000dd20057d7000e00107300583a0019000e5a00585e00130051410031a5001a005604003202001a00517f0032040015005a5f003333001a00564c0032ea000100565e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8263 : Good s t8263 := shift hs t8263 36318277009440 0x1f0074e5000800021b0057d700050002390057fa001c00030600583a000900024300585e001200160700323f00150014f8003192000a000deb003290000f000c820031f40018000dd2003202000d000c87003204001a0010e90032a90007000e0e00321e0005000ca100324800020010730033330016000e5a0032ea000d000e980033b6000d00518f0016ab00180051410012d80017004c8900130d000f0056040017b8000900517f0013d100130051920017f600130055ef0017f4001b0051a50013bb00130051b30018260014005a5f00235e000500564c001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8264 : Good s t8264 := shift hs t8264 36318277009440 0x55c00587b001000021b0057d7000a0002390057fa001800030600583a001700024300585e000a0011bf00349f000700160700323f001200150e0031ac001d0013c70031a800030014f800319200120017110031cd000900143e0031ba0012000c640031a60018000c590031a5000d000e100031db0019000c900031f90002000deb003290001e000c820031f4000f000dd20032020016000c8700320400100010e90032a90003000e0e00321e000d000ca100324800180010730033330008000e5a0032ea000d000e980033b6001d00518f0016ab000600512b00127c0003004c6b0012fc00060051410012d80012004c8900130d0017005616001a5b00090051870015e2001b00518e001a89000200517f0013d100020051920017f6000b0055ef0017f400010051a50013bb00030051b3001826000b005a5f00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8265 : Good s t8265 := shift hs t8265 36318277010433 0x24d0074e50003000ca50057d7000e000ca100583a0019000e3700585e00130051ca0031a5001a004c95003202001a0051a800320400150051a5003333001a0051b30032ea000100563f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8266 : Good s t8266 := shift hs t8266 36318277010464 0x2390074e50003000c820057d7000e000e0e00583a0019000ca100585e00130051970031a5001a00514c003202001a004c9500320400150055ef003333001a0051a50032ea00010051b30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8267 : Good s t8267 := shift hs t8267 36318277010432 0x180074e5000800028c0057d700050003980057fa001c00023900583a000900024d00585e00120019ad00323f0015001f37003192000a00146a003290000f0014a90031f40018000c82003202000d000ca5003204001a00189d0032a900070010e900321e00050011a70032480002000e0e0033330016000ca10032ea000d000e370033b6000d00512c0016ab00180051970012d800170051ca00130d000f00514c0017b80009004c950013d100130051a80017f600130057100017f4001b00534c0013bb001300570300182600140055ef00235e00050051a5001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8268 : Good s t8268 := shift hs t8268 36318277010432 0x53600587b001000028c0057d7000a0003980057fa001800023900583a001700024d00585e000a00101c00349f00070019ad00323f00120014330031ac001d001b7e0031a80003001f3700319200120014f80031cd00090015000031ba0012000c770031a60018000dff0031a5000d000c590031db0019000c8d0031f9000200146a003290001e0014a90031f4000f000c820032020016000ca5003204001000189d0032a900030010e900321e000d0011a70032480018000e0e0033330008000ca10032ea000d000e370033b6001d00512c0016ab0006004c6f00127c0003004c420012fc00060051970012d800120051ca00130d0017005141001a5b0009004c890015e2001b005158001a890002004c950013d100020051a80017f6000b0057100017f4000100534c0013bb0003005703001826000b0055ef00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8269 : Good s t8269 := shift hs t8269 36318277011456 0x3980074e500030014a90057d7000e0010e900583a00190011a700585e00130056e70031a5001a005355003202001a0052f20032040015005710003333001a00534c0032ea00010057030033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8270 : Good s t8270 := shift hs t8270 36318277010432 0x180074e500020002290057e4001c00028c0057d700040003980057fa001b00023900583a001600024d00585e000d00101c00349f00150019ad00323f000a0014330031ac000a001f370031920015000c770031a60018000c590031db0005000c8d0031f9000200146a00329000130014a90031f40009000c820032020018000ca5003204001100189d0032a900140010e900321e00020011a7003248000c000e0e0033330006000ca10032ea000b000e370033b6000b00512c0016ab00070056e70016fc0018005141001a5b001b004c890015e20013005158001a89001400535500139a00180052f2001397001100514c0017b8000e004c950013d1000b0051a80017f6000b0057100017f4001c00534c0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8271 : Good s t8271 := Bundle.recover ready fiveMask_ok wiredM80R15S0 0 (by decide) t8271 q6333 (by decide +kernel) (by decide +kernel)
lemma q8272 : Good s t8272 := Bundle.recover ready fiveMask_ok wiredM80R24S0 30 (by decide) t8272 q6536 (by decide +kernel) (by decide +kernel)
lemma q8273 : Good s t8273 := Bundle.recover ready fiveMask_ok wiredM80R24S0 35 (by decide) t8273 q6538 (by decide +kernel) (by decide +kernel)
lemma q8274 : Good s t8274 := Bundle.recover ready fiveMask_ok wiredM80R24S0 40 (by decide) t8274 q6540 (by decide +kernel) (by decide +kernel)
lemma q8275 : Good s t8275 := shift hs t8275 36318277042177 0x2460074e50003000e150057d7000e000c8700583a0019000e0f00585e0013004c420031a5001a005171003202001a00564e003204001500517f003333001a0051920032ea00010056320033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8276 : Good s t8276 := shift hs t8276 36318277042208 0x21b0074e50003000deb0057d7000e000dd200583a0019000c8700585e0013004c6f0031a5001a005609003202001a0051710032040015005604003333001a00517f0032ea00010051920033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8277 : Good s t8277 := shift hs t8277 36318277042176 0x130074e5000800037b0057d7000500028c0057fa001c00021b00583a000900024600585e001200128500323f0015001b7e003192000a0017cf003290000f00146a0031f40018000deb003202000d000e15003204001a0014a90032a90007000c8200321e0005000ca50032480002000dd20033330016000c870032ea000d000e0f0033b6000d0056840016ab0018004c6f0012d80017004c4200130d000f0056090017b800090051710013d1001300564e0017f6001300514c0017f4001b004c950013bb00130051a8001826001400560400235e000500517f001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8278 : Good s t8278 := shift hs t8278 36318277042176 0x53e00587b001000037b0057d7000a00028c0057fa001800021b00583a001700024600585e000a000f2300349f000700128500323f00120014c60031ac001d001fb50031a80003001b7e00319200120013c70031cd000900144a0031ba001200111b0031a60018000c770031a5000d000c640031db0019000c9e0031f900020017cf003290001e00146a0031f4000f000deb0032020016000e1500320400100014a90032a90003000c8200321e000d000ca50032480018000dd20033330008000c870032ea000d000e0f0033b6001d0056840016ab00060051c600127c00030051cb0012fc0006004c6f0012d80012004c4200130d001700512b001a5b0009004c6b0015e2001b005156001a8900020051710013d1000200564e0017f6000b00514c0017f40001004c950013bb00030051a8001826000b00560400235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8279 : Good s t8279 := shift hs t8279 36318277043200 0x28c0074e5000300146a0057d7000e000c8200583a0019000ca500585e00130051e80031a5001a00523f003202001a00523e003204001500514c003333001a004c950032ea00010051a80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8280 : Good s t8280 := shift hs t8280 36318277042176 0x130074e500020002330057e4001c00037b0057d7000400028c0057fa001b00021b00583a001600024600585e000d000f2300349f001500128500323f000a0014c60031ac000a001b7e003192001500111b0031a60018000c640031db0005000c9e0031f900020017cf003290001300146a0031f40009000deb0032020018000e1500320400110014a90032a90014000c8200321e0002000ca5003248000c000dd20033330006000c870032ea000b000e0f0033b6000b0056840016ab00070051e80016fc001800512b001a5b001b004c6b0015e20013005156001a89001400523f00139a001800523e00139700110056090017b8000e0051710013d1000b00564e0017f6000b00514c0017f4001c004c950013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8281 : Good s t8281 := Bundle.recover ready fiveMask_ok wiredM80R15S0 5 (by decide) t8281 q6339 (by decide +kernel) (by decide +kernel)
lemma q8282 : Good s t8282 := Bundle.recover ready fiveMask_ok wiredM80R24S0 45 (by decide) t8282 q6557 (by decide +kernel) (by decide +kernel)
lemma q8283 : Good s t8283 := Bundle.recover ready fiveMask_ok wiredM80R24S0 50 (by decide) t8283 q6559 (by decide +kernel) (by decide +kernel)
lemma q8284 : Good s t8284 := Bundle.recover ready fiveMask_ok wiredM80R24S0 55 (by decide) t8284 q6561 (by decide +kernel) (by decide +kernel)
lemma q8285 : Good s t8285 := shift hs t8285 36318277074944 0x37b0074e500030017cf0057d7000e000deb00583a0019000e1500585e00130052970031a5001a0056f8003202001a0057070032040015005609003333001a0051710032ea000100564e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8286 : Good s t8286 := Bundle.recover ready fiveMask_ok wiredM80R15S0 10 (by decide) t8286 q6342 (by decide +kernel) (by decide +kernel)
lemma q8287 : Good s t8287 := Bundle.recover ready fiveMask_ok wiredM80R15S0 15 (by decide) t8287 q6343 (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
