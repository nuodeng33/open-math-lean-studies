module
public import FirstSliceBulk019M00003
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
def rawCell584 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 180)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t496 : ℕ := Short.expand stream stride rawCell584
def rawCell585 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x4c0038360c981c06b2803407501c5083c0c9b7cb780e7680a56e23e5c0706800000000000000000,3), (0x570ad971bd982206f860002600008004000000000016005aa0202e000019000c00380000360c580e,4), (0x5de92de4271e3b90791571f87e3140991e08ea0e3c019c7980244590000000000038000000000002,5), (0x28000100095c00ea800003ab5801b033b779d835197e1a38bec842ba329d49c8c0cbde09c1,6), (0x2eec56e41a338f74f161cdb706c0000000000000000000000005c009800502c00e80110000000000,7), (0x6441a7cdec54d759894781eb5273c9cf75c810d53e326f769421048bd929c8d96ee77a0732067619,8), (0x8bddc000000,9)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v88 : ℕ := Short.expand stream stride rawCell585
def rawCell586 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 488)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t497 : ℕ := Short.expand stream stride rawCell586
def rawCell587 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 181)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t498 : ℕ := Short.expand stream stride rawCell587
def rawCell588 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x5418d00c0a6811025aa0741008245d83608e9a5b30e3a6ec98592f6440c04000000000000000000,3), (0xa0af24a4e9b03c02e7a0001600022004c00000000012004320a02000001300200018000014075814,4), (0xc9eba82d36ea79af3e8ead16bcb1b298c30568b56d4984d693dd51d0000000000400800000000012,5), (0x6c00024003b8c08740000369b8010bdb9a4278e572c007b982df1926bce25b1eb1b7276ad3,6), (0x5d16c80907ee2446c8f444c5d6a000000000000000000000000040030017058001000d0000000000,7), (0x81404f5919bd6744f6c233333aef2f2527b2060ad9f348d98f1bd8c511ae8f9bb4bcfb742ebdaf60,8), (0xba3600544000003,9)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v89 : ℕ := Short.expand stream stride rawCell588
def rawCell589 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 283)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t499 : ℕ := Short.expand stream stride rawCell589
def rawCell590 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 278)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t500 : ℕ := Short.expand stream stride rawCell590
def rawCell591 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 283)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t501 : ℕ := Short.expand stream stride rawCell591
def rawCell592 : ℕ := by
  run_tac
    let w := short (thin 10 0x3f0a1b1a94e2e4432dd454d4db5d19c6ba0ddd6aac9ae8e73509dbea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t502 : ℕ := Short.expand stream stride rawCell592
def rawCell593 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x76603c0c5034000000000000000000000000000000000000000000000000000000000,4), (0xd8000c001aefab4160fa02800,5), (0x640a0b01a000000000000000000000000c0000000000000000000000000000000000000000000000,6), (0xb259a773797cc000000090000024000010005400adfa9cc548,7), (0x2e0000000000000000000000000000000000000000000000000000000000000000000000000000,8), (0x18a1f00000000000000000,9)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v90 : ℕ := Short.expand stream stride rawCell593
def rawCell594 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 152)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t503 : ℕ := Short.expand stream stride rawCell594
def rawCell595 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x64c9cae54023a6909253ba5b70406868e83c2a8eb5c0000000000000000000000000000000000000,0), (0x801e,1), (0x97bdd00f3e89b0287bda3b71f3ad0281dd5ab7dcc00000000000000000001c000000,2), (0x1c11483609e414035f405415f03b190020ebd6a2e10af2f8ae12898381204400000000000000000,3), (0xe0333e46643934049cb206cc188140d4c00c5c00049a012f20776a0e83ba03200450101032050405,4), (0xf4033c88263358633fcc924a902826806c9f331b6f928b777d35479e9c1cc000057124ececd0024c,5), (0x41000010a0010001000025c0000257301b482a5a1d57a9cc353472a95334b37356c3ad864067239b,6), (0xe8cb94af4ba54671979295d00ef0147b8fb7af04ea7d3576aa13000b400a045008ac13892cd5c511,7), (0x3bf6e2ed6db40aff3e6b736cc0e92c9e164d013972d37cc98643796f25fd65b19c3a84b681c6b120,8), (0x44050000000000000000001b,9)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v91 : ℕ := Short.expand stream stride rawCell595
def rawCell596 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 595)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t504 : ℕ := Short.expand stream stride rawCell596
def rawCell597 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x1818001c0e0016002e00240e001e50002051e44396f2272126da460001c00000000000000000000,3), (0x1c0000a000000000000000000000000000000000000000000036098007,4), (0xa8ea1000000000000000000000000000000000000000000000000000000000000000000000000000,5), (0x1c0000c0020000e74000037b00009a0fc9a0e9c58889dd44ca1f80be9ca95e203ab6b7e905,6), (0x6b8d489620d6bb7ca4caf0902f68000000000000000000000000c002800304400880070000000000,7), (0x3ac17423557f5bcb6e4d2a15326880d301ae30c703bc2ded15903dcc4a0d7be5203c173c521c6439,8), (0x30000000010000800360000010,9)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v92 : ℕ := Short.expand stream stride rawCell597
def rawCell598 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 595)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t505 : ℕ := Short.expand stream stride rawCell598
def rawCell599 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x700b600608c401027450501df010340260b3479c2446e78eccb00c2680001000000000000000000,3), (0x83bbb2dc347840000000001400032004c00a80000018005020a814000015002a00640000380dac0e,4), (0x460d63c57b1f013461131c6731df7435aa90606a325b0e2f44000000440e0000000000000000024c,5), (0x40006c0020000408000003bd8012b620b4530134fbb857885c390136360b1e0f238809dfe,6), (0x9b24de5e5a4422b0638a06b5d4e40000000000000000000000078007801a06c00480030000000000,7), (0xc440ebedc3af90bce64c6ac75b5fc5559ee06c68d52fe16a254770c117ba89a61323a63b70ef2e47,8), (0x7a9b0000000011002e00314000008,9)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v93 : ℕ := Short.expand stream stride rawCell599
def rawCell600 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 595)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t506 : ℕ := Short.expand stream stride rawCell600
def rawCell601 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x5c13902208b40004b5902807e01ed202a0f61331ccba0725197988ec40005c00000000000000000,3), (0x2096e6a7a4d820000000002000002006400e00000020001420181e00001e0004005000002004080c,4), (0xef09dbaea0c4e65b9ede24e8528fd6e22af909880641a247b90000007007000000000000000002a6,5), (0x6000060001000085800001908000f4cfb095daca8026ce51274c7e42e027cb5545e1cd37aa,6), (0x4a44a6a16ebb5aaf5568dcd80f0400000000000000000000000740018001038007000a0000000000,7), (0x821270b552b1b33c96c323482a6bc920d6fb50c831eccc5abba70b47598493b861ba5b241d6d110f,8), (0x16d153a0000000012002c007b200000b,9)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v94 : ℕ := Short.expand stream stride rawCell601
def rawCell602 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 595)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t507 : ℕ := Short.expand stream stride rawCell602
def rawCell603 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xc1d202e04040104f8b04c0eb0336382805a2072010675541403cc3100003400000000000000000,3), (0x5561eecc5b681403900000140003c00380000000001e003440182e000011000c006800002a051001,4), (0x1c1e574923a88cf3c939d9268b7a31f29200f09e2a009d69e0618b90000000000000000000000009,5), (0x280071c005ac00002bc70015970e4d665dbe39e754cb3ea8c8a92805e6b317a693944,6), (0x6ab448e672309217b1dbc3f42b08000000000000000000000005c00b801d03800e00010000000000,7), (0xb44062954c90d009849b0bd6f8c8f371389b4441d6173f5ae601071b4891f5cf84c9cc050140e23e,8), (0x6c80483050000000001000e000e4000011,9)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v95 : ℕ := Short.expand stream stride rawCell603
def rawCell604 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 595)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t508 : ℕ := Short.expand stream stride rawCell604
def rawCell605 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 182)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t509 : ℕ := Short.expand stream stride rawCell605
def rawCell606 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x1011080e08281e03ce406414600e7c81804513a58a17795f17a6305640000000000000000000000,3), (0x1a56adc86ce00c0ed40000040003600140000000003c0014e0b0280000060014002000000c0de80d,4), (0xdd2291ab5dafbd5e0e3c92693b9d5e89d2e8694ff3c803df4dce4990000000000000000000000001,5), (0x300005c00ef820ee00000174480107e61a86cda28902f4b12dec71d3017cb37a02c358c914,6), (0x63bd25483a6d6903b907510c261c000000000000000000000000c001801902c002801d0000000000,7), (0x1d0174b99edce2b32b4aae8b32799c5e731127749c9b6465f3c62e6b1cb3ce4e8c1e51651962f21e,8), (0x28b602004820f0000000007001a0000000000f,9)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v96 : ℕ := Short.expand stream stride rawCell606
def rawCell607 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 151)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t510 : ℕ := Short.expand stream stride rawCell607
def rawCell608 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x4b3b1d0ca2c466a98d3d6b215ba504c3569afba6de80000000000000000000000000000000000000,0), (0xa800d,1), (0x2c541966c07ba27a405f10a2e899091a47ed248f591979ec7c80000000000000000000000068000,2), (0x680900160d1c010252004c18a80bb983801b2395ef5e661c1e98787dc0004800000000000000818,3), (0xbaaed88c2bb8020d1dae054d2902803ec0063c0002e80e6c205b5002039805520920164004016812,4), (0x9591341d8b3774d6212853ac51676945a615c509f826c570079af0d641148000d2e52687870004f,5), (0x1740000ca001800e000079000002c8e029a1ae9a60a4fe94064232d1a3662c7dc6879e9165170fa7,6), (0xb018fbd55355d62b5f524919c8e4030e32b95c409559bb0000794005b40207960c2011053d63489c,7), (0x5d80cc2f3d9f1d5a34fe9b0852df35315816025c4c56189fb18b6b57ce0513162c0f8a71c31ad67a,8), (0x90000002f50ceecb241500007003000452000000,9)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v97 : ℕ := Short.expand stream stride rawCell608
def rawCell609 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 608)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t511 : ℕ := Short.expand stream stride rawCell609
def rawCell610 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x641e003c04801d001c00641d003a500160a862e2a10000000000000000000000000000000000000,3), (0x200001000000000000000000000000000000000000000000002409801e,4), (0x524b8000000000000000000000000000000000000000000000000000000000000000000000000000,5), (0x480003400d80000d8000007200018550443a5cf7a1843f6266dd20089e505360622637dc69,6), (0xaed768c55a75b2a72c74d526e2b0000000000000000000000002000b001a00c00280110000000000,7), (0x86816b22c9f62b608a090b35e326d7a19458b2f8f4a6659d58e821d0119332d3a5875262cc604576,8), (0x2800140078040983800000000019002e007b2000011,9)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v98 : ℕ := Short.expand stream stride rawCell610
def rawCell611 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 608)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t512 : ℕ := Short.expand stream stride rawCell611
def rawCell612 : ℕ := by
  run_tac
    let w := short (thin 10 0x908a1b4194e7442b21ba84e8d90d55ba1a2c9d6a77bae8d5b50aa1ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t513 : ℕ := Short.expand stream stride rawCell612
def rawCell613 : ℕ := by
  run_tac
    let w := short (thin 10 0x235a5190214e7252b2e8854da7d0d55ca1aab742a6b3ae8ef7509ab6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t514 : ℕ := Short.expand stream stride rawCell613
def rawCell614 : ℕ := by
  run_tac
    let w := short (thin 10 0x2396518a694e7422b2e4a54da990d55521aab942a6d1ae8d67509deea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t515 : ℕ := Short.expand stream stride rawCell614
def rawCell615 : ℕ := by
  run_tac
    let w := short (thin 10 0x7c0a1a9f14e0d0432e8454e8050d157ebaaaa42aa8bae8da3509acea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t516 : ℕ := Short.expand stream stride rawCell615
def rawCell616 : ℕ := by
  run_tac
    let w := short (thin 28 0x98f950ed5295e725e0f81498e596554a5569ca552c194f0e32b0a7c534534ad2d614759928a2725083410b3a114d72529b3648628050bb5320f2afd5355484eae50996aebb012d67580851517529b46a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t517 : ℕ := Short.expand stream stride rawCell616
def rawCell617 : ℕ := by
  run_tac
    let w := short (thin 40 0x696960ed52a9e725c0f81578e595502329ea94a94fccbda0b9474e52c8f08a4d5d4b20142b0048535554ac8a91425832bc1c653d4f8ab0a69505ac286b325344e4ac06820874229ae4a5766c903536a0369e40d402849a990b944ea9a6243750080aaa90155ca0b2d5d42025a8eb0105aa2ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t518 : ℕ := Short.expand stream stride rawCell617
def rawCell618 : ℕ := by
  run_tac
    let w := short (thin 10 0x1f3e5187a94e1952b2bd654e9210d372a1aa8142b5808680f35096f6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t519 : ℕ := Short.expand stream stride rawCell618
def rawCell619 : ℕ := by
  run_tac
    let w := short (thin 10 0x11ce51bfccae1392b232a54dac10d36b21a6e542a025aeab010081e6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t520 : ℕ := Short.expand stream stride rawCell619
def rawCell620 : ℕ := by
  run_tac
    let w := short (thin 10 0x1e725187194e5992b227254e8510d534a1a6d642a5abae804b50d60201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t521 : ℕ := Short.expand stream stride rawCell620
def rawCell621 : ℕ := by
  run_tac
    let w := short (thin 28 0x4f79507a3295d825e3ce4a9473964a1a5568a25504394f0dc2b01c6535fe65d2f69475ac28a34c509664ab09c94d19529ab748628510bb5820fa69412dac84db9509965ebb00bd66003ad0b57528096a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t522 : ℕ := Short.expand stream stride rawCell621
def rawCell622 : ℕ := by
  run_tac
    let w := short (thin 40 0x30b9607a32a9d825c3ce4b74739547a529d434a9310cbd6469474512ca9ca54b5ecb268f9700d6534090acbc94a20872bc1b853c38cab3fccb05ed286b58534698ac2cc94813929a32a5756e9032de20322340d428849ac10bd00a096a6436d3e809b5901372a0b2cbd42017a8c0075596aea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t523 : ℕ := Short.expand stream stride rawCell622
def rawCell623 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d825186e14e5ac2b234c54e87d0d543a1a6ef42a597ae802f50800ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t524 : ℕ := Short.expand stream stride rawCell623
def rawCell624 : ℕ := by
  run_tac
    let w := short (thin 28 0x83e950df32942b8ae3b04a97b19649aa554fb8a52b314f56b2b01b853442cad00d2075ed28abd45096b0ab0d314d5ec29b3e886287d0bd39a0fa87412dde84eb150997c6bb03ad665f5ad0b2f52805ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t525 : ℕ := Short.expand stream stride rawCell624
def rawCell625 : ℕ := by
  run_tac
    let w := short (thin 40 0x668960df32a82b8ac3b04b77b195480929d354a950d4bda139467dc54a8a25480a9520322b0a465341acac85e1425662bcad653c370ab08595001a406bda5357a8ac2d61481a629abd85767d103325a0369d40d43e84a9cd0bd0a2096b0437490809bbd01562a0b2f8d42075a8cbeb55965ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t526 : ℕ := Short.expand stream stride rawCell625
def rawCell626 : ℕ := by
  run_tac
    let w := short (thin 10 0x2b8a1ab594e5ed2b2bd454ca935d0026ba030d6a5f1ae80eb5097d6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t527 : ℕ := Short.expand stream stride rawCell626
def rawCell627 : ℕ := by
  run_tac
    let w := short (thin 35 0x107d289abe5e37cca40ae2b6ec12d9ec656a024b54d52954352a8fb8aa81915806b28a178509598a9ab59490dc2b02165440690a2f69425ea298b58518698a5af614b9f440e549ae28510db58213a48428009ae00c358d43a0e6ef41758a82cbe35e01d6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t528 : ℕ := Short.expand stream stride rawCell627
def rawCell628 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 46)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t529 : ℕ := Short.expand stream stride rawCell628
def rawCell629 : ℕ := by
  run_tac
    let w := short (thin 10 0x1eaa51af494e2042b2d0654daed0d55ea1a2e4d6b57286aadd00964ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t530 : ℕ := Short.expand stream stride rawCell629
def rawCell630 : ℕ := by
  run_tac
    let w := short (thin 10 0x11b65189714e14d2b240854c88d0d52b21aabd42b55486aae500d5ba01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t531 : ℕ := Short.expand stream stride rawCell630
def rawCell631 : ℕ := by
  run_tac
    let w := short (thin 10 0x1daa51ac194e53e2b229a54d6f10d14cebaa5642a55faeaaa900d5ca01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t532 : ℕ := Short.expand stream stride rawCell631
def rawCell632 : ℕ := by
  run_tac
    let w := short (thin 28 0x4cd950ecb294f465e3b54a946d96497455591a552de94f0872b0b065344b8ad06e1470e328aff32894f8ab0a694d20429b37e8616f10b911a0f299d534ac84eaf509d34a1b6d6426dca850abf52d55201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t533 : ℕ := Short.expand stream stride rawCell632
def rawCell633 : ℕ := by
  run_tac
    let w := short (thin 40 0x321960ecb2a8f465c3b54b746d95479d29d2e8a930ccbda14946c8d2ca82e54b50cb20752b0d1f2b4050acbaaca25bd2bc10e53d60cab0971500dc2861c6535fe65c29f14814d29a4085766fd034f520367940cb7884888d0bd36a0969e436d1a80a9590155ea0ba69402dac80db9505957ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t534 : ℕ := Short.expand stream stride rawCell633
def rawCell634 : ℕ := by
  run_tac
    let w := short (thin 10 0x102e5189314e7f99721ea54da750d37321aa9442adac869b9500d40a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t535 : ℕ := Short.expand stream stride rawCell634
def rawCell635 : ℕ := by
  run_tac
    let w := short (thin 10 0xf465184394e0e32b2ff32cd92d0d52c21a6e642b4d2869b5900b72a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t536 : ℕ := Short.expand stream stride rawCell635
def rawCell636 : ℕ := by
  run_tac
    let w := short (thin 28 0x48c950e43295be65e1e8ca940b96423255684e5530714f5662b010e534498ad2b59470dc28a21650838cab3fccad0f529b3fa86192d0bb4ea0fa58412dcc84ea5109d43a1b6ef42758a8529a502b6b201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t537 : ℕ := Short.expand stream stride rawCell636
def rawCell637 : ℕ := by
  run_tac
    let w := short (thin 40 0x2ef960e432a9be65c1e8cb740b95430b29c464a92eb4bda5d9474272c991a54b4acb20212b0064535a3e5cb8a4a260e2bcacc53c21cab09315056b2861b853442cac0719487f995a1ea5767f503312a0368040cc96849a750bade209223436d76809b990154a20ba87402dde80eb1505d34a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t538 : ℕ := Short.expand stream stride rawCell637
def rawCell638 : ℕ := by
  run_tac
    let w := short (thin 10 0x1be651ab314e0dc2b221654e8fd0d54d21a005d6b50e869bbd00d62a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t539 : ℕ := Short.expand stream stride rawCell638
def rawCell639 : ℕ := by
  run_tac
    let w := short (thin 35 0x919288cea5e390ca46f99767a32d902e568c2cb5119294bad2aa84e5a81095868f94ae29289838a9ab31490872b024c5455acaa06e14210b2981c6519fe65587a94b9fd40f47e8616f10d911a136bb42953486001758d2c20e6e641752882ea1d0e377a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t540 : ℕ := Short.expand stream stride rawCell639
def rawCell640 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 58)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t541 : ℕ := Short.expand stream stride rawCell640
def rawCell641 : ℕ := by
  run_tac
    let w := short (thin 10 0x1e6e51ab914e12e2b2bd254da010d54ca1a2d2d6b4ac86aaf5009726a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t542 : ℕ := Short.expand stream stride rawCell641
def rawCell642 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d9651ade94e5832b225c54d8950d1586baa9942a533aea95900d5ea01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t543 : ℕ := Short.expand stream stride rawCell642
def rawCell643 : ℕ := by
  run_tac
    let w := short (thin 28 0x8249500fe515c865e3b2ca979b9649da5569765553714f60e2b0b7a5355c8ad2b314708728a24c50960cab09714d5e929a4b5ae18950bb4020f2b0d5353284cb4b59d2c21b6e6427528850a6752d2b201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t544 : ℕ := Short.expand stream stride rawCell643
def rawCell644 : ℕ := by
  run_tac
    let w := short (thin 40 0x6189600fe529c865c3b2cb779b9547df29d3b4a94f24bd4312874bb2ca85254d4d4b24d92b00425341d4ac855942a6e2bcc1c53d6f4ab2b915056628610e534498ac2c194812e29abd257496b53521a03a5f40cc4a849a010bcf520967943747680aa65011696aba58402dcc80ea510594cea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t545 : ℕ := Short.expand stream stride rawCell644
def rawCell645 : ℕ := by
  run_tac
    let w := short (thin 10 0x1c8651b0714e0872b224c54e9010d557a1aaa042b4b0869b9900d4a201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t546 : ℕ := Short.expand stream stride rawCell645
def rawCell646 : ℕ := by
  run_tac
    let w := short (thin 35 0x1049289a825e03f944721976ecb2d9e6e569f7cb54ed2953c92aa9765aa6c95807528a15650a9b8a9b071495bd2b0ae4545598aa043942126298b065184b8a5af494b25ad4f4808627a90db3ca13a3b42955e862a81089586aea994165a5aae9610e373201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t547 : ℕ := Short.expand stream stride rawCell646
def rawCell647 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 168)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t548 : ℕ := Short.expand stream stride rawCell647
def rawCell648 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 154)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t549 : ℕ := Short.expand stream stride rawCell648
def rawCell649 : ℕ := by
  run_tac
    let w := short (thin 10 0x1fca1d3714e5bd2b2ae454ea990d1766ba307d6a561aeaa65009696a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t550 : ℕ := Short.expand stream stride rawCell649
def rawCell650 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 150)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t551 : ℕ := Short.expand stream stride rawCell650
def rawCell651 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 151)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t552 : ℕ := Short.expand stream stride rawCell651
def rawCell652 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 152)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t553 : ℕ := Short.expand stream stride rawCell652
def rawCell653 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 153)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t554 : ℕ := Short.expand stream stride rawCell653
def rawCell654 : ℕ := by
  run_tac
    let w := short (thin 10 0x1cba5184014e1492b2a7254e8990d346a1a9ff42b50086aaad00951ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t555 : ℕ := Short.expand stream stride rawCell654
def rawCell655 : ℕ := by
  run_tac
    let w := short (thin 10 0x119e51baacae1522b229254d9e10d34f21a68d42b4c486aa0100d55a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t556 : ℕ := Short.expand stream stride rawCell655
def rawCell656 : ℕ := by
  run_tac
    let w := short (thin 10 0x1e1a5180a14e5552b22a454e6d50d536a1a69e42a513aea98900d40201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t557 : ℕ := Short.expand stream stride rawCell656
def rawCell657 : ℕ := by
  run_tac
    let w := short (thin 28 0x4df950729294f1a5e3c34a94679649665558865503a94f68f970028535d565d03594702428af25289554ab0a914d14929b3088626d50bb3c20fa6d412d3c84da3509d00a1b6a6426d3e850a2752d31201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t558 : ℕ := Short.expand stream stride rawCell657
def rawCell658 : ℕ := by
  run_tac
    let w := short (thin 40 0x3059607292a8f1a5c3c34b746795482d29d2cca94e2cbd619946c432ca7e654b404b202d2b00b85353c4ac8709420752bcd1f2bc050ab3aacb006b286048535e4a5c2aa94815229a292576611034d920367a40d36a8499e10b94b6a9a474374ca809a7901346a0ba01402d4c80da7d05944ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t559 : ℕ := Short.expand stream stride rawCell658
def rawCell659 : ℕ := by
  run_tac
    let w := short (thin 10 0x10e651b8a4ae7929720ec54e9910d111a1a6bb42ad4c869a7d00d1b201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t560 : ℕ := Short.expand stream stride rawCell659
def rawCell660 : ℕ := by
  run_tac
    let w := short (thin 10 0xf1a51b47cae0242b2f252ce8350d2de21a22342b402869a9900b4fa01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t561 : ℕ := Short.expand stream stride rawCell660
def rawCell661 : ℕ := by
  run_tac
    let w := short (thin 28 0x4ef950675295abe5e1e34a943996405c55686a5501094f0322b0d1f2b5c525d29194706b28a178508090ab3c94ad07629b3f88628350bd3220f5bc41244684daed09d0a21b6b042749085280502b53201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t562 : ℕ := Short.expand stream stride rawCell661
def rawCell662 : ℕ := by
  run_tac
    let w := short (thin 40 0x2c59606752a9abe5c1e34b74399542fb29c0b8a951bcbd5d69474352c988654b2acb2ab89709b0534170ac83c1420212bc06453da3e5b38a4b05232860d65342f0ac01214879295a0ec5767f1032dd20368540d41a84a9910bcdaa0967843744c80888d0135da0ba14402d6080e92105d00a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t563 : ℕ := Short.expand stream stride rawCell662
def rawCell663 : ℕ := by
  run_tac
    let w := short (thin 10 0x1abe5181914e06b2b217854c94f5d325a1a69d42b428869ac100d24201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t564 : ℕ := Short.expand stream stride rawCell663
def rawCell664 : ℕ := by
  run_tac
    let w := short (thin 35 0x9df289b925e19d4a46af97678d2d90e6568becb502e29546f2aa86a5ad5c4b805c28a0f0508084a981914968f970e292c548caa0359420bc298048519e4a5583b14b9fc40e4a7ae26d50db3c213a26428c96861a7508ade20e223416d7682e8510e358201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t565 : ℕ := Short.expand stream stride rawCell664
def rawCell665 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 166)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t566 : ℕ := Short.expand stream stride rawCell665
def rawCell666 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 167)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t567 : ℕ := Short.expand stream stride rawCell666
def rawCell667 : ℕ := by
  run_tac
    let w := short (thin 10 0xfce5185594e75597210054da150d33ca1aa3b42ad3c869a3500cffa01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t568 : ℕ := Short.expand stream stride rawCell667
def rawCell668 : ℕ := by
  run_tac
    let w := short (thin 10 0xe525183a94e0142b2eab2cd6e90d4f521a67942b4da869a7900b46a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t569 : ℕ := Short.expand stream stride rawCell668
def rawCell669 : ℕ := by
  run_tac
    let w := short (thin 28 0x46f950d41294cea5e1ca4a93f396403055575a5526c94f0212b00ea5342acad01914768f94ae29288050ab3aacad08029a4cdae16e90bb42a0f9ea412cf284e8ed09ade21b223426d768529b502b4f201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t570 : ℕ := Short.expand stream stride rawCell669
def rawCell670 : ℕ := by
  run_tac
    let w := short (thin 40 0x32b960d412a8cea5c1ca4b73f39542c929c060a94dc4bd9e4946bad2c986654b104b249d2b15712b40b4ac83f1424d92bc04253c1d4ab055950032286d1f2b5c525c00a14875595a10057499b534dfa03a1a40cb74849a150bcd920967a4373c88099e50151da0b5bc40244680daed05d36a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t571 : ℕ := Short.expand stream stride rawCell670
def rawCell671 : ℕ := by
  run_tac
    let w := short (thin 10 0xcea5181094e68f972e292ce7d10d312a1a68042ab7886888d00b5da01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t572 : ℕ := Short.expand stream stride rawCell671
def rawCell672 : ℕ := by
  run_tac
    let w := short (thin 35 0x8df289ab25e3504a433a9767292d8fce568b24b50182953712a975a5aa4e95802d28a0fc509364a98109490752b01565440c8aa347ca2714958028519d565584014b266d4f3e88626c90db3d2139e4428c4a861a0108cf520e67941747682d6f10e111a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t573 : ℕ := Short.expand stream stride rawCell672
def rawCell673 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 175)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t574 : ℕ := Short.expand stream stride rawCell673
def rawCell674 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 176)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t575 : ℕ := Short.expand stream stride rawCell674
def rawCell675 : ℕ := by
  run_tac
    let w := short (thin 10 0x1a8251a6c94e0752b215654e7f50d521a1aa5f42b3d48699e500d1da01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t576 : ℕ := Short.expand stream stride rawCell675
def rawCell676 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 179)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t577 : ℕ := Short.expand stream stride rawCell676
def rawCell677 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 180)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t578 : ℕ := Short.expand stream stride rawCell677
def rawCell678 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 181)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t579 : ℕ := Short.expand stream stride rawCell678
def rawCell679 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 182)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t580 : ℕ := Short.expand stream stride rawCell679
def rawCell680 : ℕ := by
  run_tac
    let w := short (thin 10 0x1e425183f14e0e12b2a2454e9a10d33d21a9e442b48e86a99500947ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t581 : ℕ := Short.expand stream stride rawCell680
def rawCell681 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d3a5181694e4f12b21c254e8150d4d921a67a42a52daea91d00d32a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t582 : ℕ := Short.expand stream stride rawCell681
def rawCell682 : ℕ := by
  run_tac
    let w := short (thin 28 0x83c950d59295b925e3a74a9790964aa05568de5524e94fab897005a5341f8ad26c14705c28a0f05093c4ab07094d51229a617ae28150bd3420f9b2412cf484e79109cdaa1b67842744c850a5b52d23a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t583 : ℕ := Short.expand stream stride rawCell682
def rawCell683 : ℕ := by
  run_tac
    let w := short (thin 40 0x605960d592a9b925c3a74b77909547e329d540a91ea15d9b894746f2ca71654d254b24d72b09b4535584acac794249d2bd5712bc0b4ab03f1504d82860b85341e0ac2789480e129aa24574c2f534c2203a6c40d40a84a9a10b936ea9a5c436507a899e9014f220b9b5402cf080e8990594b6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t584 : ℕ := Short.expand stream stride rawCell683
def rawCell684 : ℕ := by
  run_tac
    let w := short (thin 10 0x1b9251d5c4ae05c2b20f054c9f75d2dd21a68542b36a8699e100d13201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t585 : ℕ := Short.expand stream stride rawCell684
def rawCell685 : ℕ := by
  run_tac
    let w := short (thin 35 0x107928837cae3564a46e4976e9d2d9e42569f8cb55502947a852a8de5aa6b95856128ab1e509274a9d5c4a902d2b00fc545360aa02e1420782989e2518384a5a8914b30bd4e4fbae09b75dd2e213283d68b74861a1508cd920e67a4173c882e6d50e33c201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t586 : ℕ := Short.expand stream stride rawCell685
def rawCell686 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 190)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t587 : ℕ := Short.expand stream stride rawCell686
def rawCell687 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 192)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t588 : ℕ := Short.expand stream stride rawCell687
def rawCell688 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 194)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t589 : ℕ := Short.expand stream stride rawCell688
def rawCell689 : ℕ := by
  run_tac
    let w := short (thin 10 0x1ab251a4e94e02d2b20fc54e7f10d4dfa1aa1a42b3648699e900cf2201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t590 : ℕ := Short.expand stream stride rawCell689
def rawCell690 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 199)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t591 : ℕ := Short.expand stream stride rawCell690
def rawCell691 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t592 : ℕ := Short.expand stream stride rawCell691
def rawCell692 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 203)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t593 : ℕ := Short.expand stream stride rawCell692
def rawCell693 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 205)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t594 : ℕ := Short.expand stream stride rawCell693
def rawCell694 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x1416003c0900000037c058182822068000167202b2d4b8faa4eda2c1c0007000000000000000000,3), (0xd8003800000000000000000000000000000000000000000002807801a,4), (0xea73c077254516c6f5d92be8b85cd2ab0c100906861d6bcf95000000101000000000000000000020,5), (0x500003800700005f8000015c680101aadb7adc3ea507dc99edba984694418aad2bdf9a18e8,6), (0x1ccc3c381785a5eed243c0bd294000000000000000000000004000c8016044004000e0000000000,7), (0xdc01dd3d53f46054e5e424c057e5f1194c1ae35c9c346cf19793b1477104f34c32748e92d7846882,8), (0xcf4c396aa976a7bf6c9da396e9f26d33f1c3f0e002c0070380302ce000000000c001c00590000019,9), (0x39223af06a5f2e32d6d2b22b3c8dac203b382b96cb8b58436b8e57a6cc1bd4a38fbb,10)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v99 : ℕ := Short.expand stream stride rawCell694
def rawCell695 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 608)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t595 : ℕ := Short.expand stream stride rawCell695
def rawCell696 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 197)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t596 : ℕ := Short.expand stream stride rawCell696
def rawCell697 : ℕ := by
  run_tac
    let w := short (thin 10 0x1202a1b6beae711d72e81acd3be5d266cba51996b31f2e994650cf9ca1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t597 : ℕ := Short.expand stream stride rawCell697
def rawCell698 : ℕ := by
  run_tac
    let w := short (thin 10 0x1b6351a37cae4df9729ab2cdb925d1ca4ba3f396af0d2e919e50b974a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t598 : ℕ := Short.expand stream stride rawCell698
def rawCell699 : ℕ := by
  run_tac
    let w := short (thin 10 0x20f251b564ae74e972f212cd368ad01695a07e2aa9e2568384a0a89141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t599 : ℕ := Short.expand stream stride rawCell699
def rawCell700 : ℕ := by
  run_tac
    let w := short (thin 10 0x37ca1a6b94e5612b2b1e54cce75d4c221aa6c42a4dbaea97100941ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t600 : ℕ := Short.expand stream stride rawCell700
def rawCell701 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xc1c803208ec1a06aee040090019d28000a70e838ea30395b0daeeb840002000000000000000000,3), (0x140000e000000a000000000028000024000003002e003400000a068800,4), (0x82fc80f7d6a0a1209db20cd887c7b76f84e3a2935c4dda89310000000c0d00000000000000000020,5), (0x58000440030000b380000006a00106814d9570cdc8680e87c879182b220e1f46d9dbc8b4af,6), (0x66d0c8e927283c05b65b43b9bd4000000000000000000000000640038017044005800c0000000000,7), (0xb01b57ae90653758804c03b2ecfac0aca44e2786ba7ad1bb2c267330a0e4cb334cf91f614e61b35,8), (0x13e90a4f5a32c93cc596629549b4a95a2a7979a007800401409036c0000000009002e0004c000002,9), (0x17000035eb52b4facc3dc6563a916e0198e19d284a5783bc2610f29407b0377b2143b1fe567ce,10)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v100 : ℕ := Short.expand stream stride rawCell701
def rawCell702 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 608)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t601 : ℕ := Short.expand stream stride rawCell702
def rawCell703 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x3702407a40300f3200816d023330000b461118aa478b23120d9d480004400000000000000000,3), (0xc00018000000000006800007800002a00001a0032004000000c05240d,4), (0x6595b6f8aba55c93869a7833196c0a4a772f224dce2e96e206423a02c0400000000000000000200,5), (0x5c00048006c800bf00000122d80056ca0f36ac5495237f9deb4d836c2122d4141303cc044f,6), (0xc5c07738848dcf0814ab6bfc9104000000000000000000000000400d8017078006801d0000000000,7), (0x6dc0a898c983841da0d3b896d9cdf359dd8b89b23a2fd90fa8f2bd15e933ec72f403bb0831b02567,8), (0xe00cda574e028e20dfb12b44aa22db9bc136d02006800b80203806700000000140004001d6000004,9), (0x4a0b00017c9dcbd3f5b37a47363582671da0fad2f19536340c3e8df70d6c967d819c767277230c9,10)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v101 : ℕ := Short.expand stream stride rawCell703
def rawCell704 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 608)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t602 : ℕ := Short.expand stream stride rawCell704
def rawCell705 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xc05102405340e06ca403803281e548000d5db8532c0169b3d504fd200002000000000000000000,3), (0x600034000000000000000001f40881c0000040026000000000601e00e,4), (0xe587dafad4f2ef35f3470d18053c500d4cc07a80f1dee4eb0ec91db0000000000000000000000000,5), (0x680002c004a4607a0000022bb80177751738bd86675b53cc56ccba8550661ec1c35320d926,6), (0x6325d3e577364b783f6ac68d96e0000000000000000000000001c008800203c002000a0000000000,7), (0xd3c16055618eaf9e75dbe6d6a76f351518dedb651302543a134855052d36ba9ac1cabd2c62b1d08c,8), (0x76e9630394748c2aeba6c14f07a63650830008000000060380c81f2000000001c00020049e00001c,9), (0x780930001b054850f40de4d2d7059799a02ba89e95669c2832b1a178568fac73da57a0da8bad8caf,10), (0xe,11)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v102 : ℕ := Short.expand stream stride rawCell705
def rawCell706 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 283)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t603 : ℕ := Short.expand stream stride rawCell706
def rawCell707 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x7813d02002780f0089b0000ad00a2480003ed66cb63911ac341b0c6140001c00000000000000000,3), (0x6381e48258681403f53206ec00010005800000000022003520302200001c0010001000001607c01a,4), (0xc0bb0b59cdb2bb3ce5ca12404351aa3be149b3cec49386b6ddc35ec1b41a0800076814780c7044ba,5), (0x5b3a0cef800680064800634000001d98153161a1170c5f6faaf005a1542a1ab61373709d80e7a6ba,6), (0xb74521f6cd119a58eccecf4797a4001b93e082db500746b120704004701a00000b800da8bcaee6cf,7), (0xb541992b52ac6e1417cdf1f4af61aca3d5eb914fb538c585bd65c91741acdf26cdba7db608b92f63,8), (0x78a01ea3908460e05a33f65220a34ecf576dc24091400002faa9e570400500014000200222000016,9), (0x6020c00004883418f2307b0f4eccfd89b8636a09be44e74a63042c2422c00401eda556aa111c0c94,10), (0x35a0,11)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v103 : ℕ := Short.expand stream stride rawCell707
def rawCell708 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 283)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t604 : ℕ := Short.expand stream stride rawCell708
def rawCell709 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 153)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t605 : ℕ := Short.expand stream stride rawCell709
def rawCell710 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x11d01801e8150191c0301290336180005f16cac68aa26e67b8c48a00002400000000000000000,3), (0x9f8d9496c3801006f248031c0000000140000000001000642090160000040006006400001c09e401,4), (0x85eb63be98bcae524807503b23a2f6989344c1cbab6bd4b35cf659718809300005a34a4518a04bcb,5), (0xe34e0a966006800363408d4000039d4023a45ce9a54911b46b03208eb38402f0d4250b6e03945a51,6), (0xb271ac4abd6a814791e3b2c69940002b7b2a71f78930e21c70b4c00c54020694088414a8a9d32449,7), (0x7c4193ad9343deba8e062e36f67a3b4e5efa538e66c0bade036af8878770bb9c7ad282dc04e9896d,8), (0xcb4c53a6d579557b2114346f967b53b666795e607e000a020ab311600c0f0000300280059000000b,9), (0x402520001383dcf1344727af7f0e27209bd813d884967f701b14d9d92f3ce3130c9abc69a26a8136,10), (0x3e88040,11)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v104 : ℕ := Short.expand stream stride rawCell710
def rawCell711 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 278)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t606 : ℕ := Short.expand stream stride rawCell711
def rawCell712 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 275)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t607 : ℕ := Short.expand stream stride rawCell712
def rawCell713 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 150)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t608 : ℕ := Short.expand stream stride rawCell713
def rawCell714 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x60,2), (0x280c9fc603c000000000000000000000000000000000000000000000000000000000,4), (0x38000a001af2a86a779e03000,5), (0xf0da0180200000000000000000000000320000000000000000000000000000000000000000000000,6), (0x2d57ba5dc2af80000000c000001800001e007800a9110ef510,7), (0xd000000018004000107bd4400000000000000000,9), (0x1b17000000000,11)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v105 : ℕ := Short.expand stream stride rawCell714
def rawCell715 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 278)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t609 : ℕ := Short.expand stream stride rawCell715
def rawCell716 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 151)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t610 : ℕ := Short.expand stream stride rawCell716
def rawCell717 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 152)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t611 : ℕ := Short.expand stream stride rawCell717
def rawCell718 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x6c15883c069813032580540cb827970000a3927dda669a8d3058801b40001800000000000000000,3), (0x4b0f58db2f883207d47600840000c00640000000000e0029a058220000050030005800000e0da40e,4), (0x4fafdc8d5ab3969e509a219a1ce2bc364eb93e7b82efd2c8625ec8eb700748000e131a48d090377b,5), (0x2b00524a00140025c00a5c0000161c01dd4e179e28c306794a69f66ec558dd582d12655d459368f,6), (0x7432abee7e248790318b40a1045800385be10087702cc38b20b78009e01001400754031789b4fa61,7), (0x6a405d2d5aacef671efe90d8c9d618de9e248521a3716ea9e01a5019ab39d2c264dfc47b540c5a02,8), (0xd8257f71f029386c572af286bd9585a9282ed240bec00600439f9f40481b00018001000360000013,9), (0xd834c0000b3e404dd96016e88663a8d89e79b15b3a27d3d28456b41269998245021dc9f70a16ad71,10), (0x109b03c002000c0360,11)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v106 : ℕ := Short.expand stream stride rawCell718
def rawCell719 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 278)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t612 : ℕ := Short.expand stream stride rawCell719
def rawCell720 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 152)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t613 : ℕ := Short.expand stream stride rawCell720
def rawCell721 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 168)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t614 : ℕ := Short.expand stream stride rawCell721
def rawCell722 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x220,2), (0x30116034063c1e034bc0740ce82fbb000079911246f260f53d8bce8f00007400000000000000000,3), (0x2c0986dbae400e00bb9704f40001800380000000002e004ec0682e00000c001a00400000280e8819,4), (0x4fb107eeeee8b5c40f489f7ae57a10632400b866e41f1885ee700c12dc0888000e78afaa33b052a5,5), (0xccb206f7c00640094a403ac00002b8e031a00e023631326336c18f434d6bf680dd8cc97c8559bca4,6), (0x2dbab3802b006d2072d71c3a96ac0041892981cb5cca21e60e024000741005a4015012ed02f1d38e,7), (0x680044e2216d683d5cef4d689112f08022348f01037965709cd6c68f0da7021da955192a13e540a0,8), (0x7144a4457b8b39e140391378a65b8ff21097892072000c03090f7cb004070000300300017c000011,9), (0xa03550000753999d4fcac6fc84afa3bb0304644c19e9ba5a395c346652bbda698830ef056a5b58d8,10), (0x34aab000003600700050220,11)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v107 : ℕ := Short.expand stream stride rawCell722
def rawCell723 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 275)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t615 : ℕ := Short.expand stream stride rawCell723
def rawCell724 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 273)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t616 : ℕ := Short.expand stream stride rawCell724
def rawCell725 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 270)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t617 : ℕ := Short.expand stream stride rawCell725
def rawCell726 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 273)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t618 : ℕ := Short.expand stream stride rawCell726
def rawCell727 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 275)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t619 : ℕ := Short.expand stream stride rawCell727
def rawCell728 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 278)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t620 : ℕ := Short.expand stream stride rawCell728
def rawCell729 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 283)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t621 : ℕ := Short.expand stream stride rawCell729
def rawCell730 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 286)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t622 : ℕ := Short.expand stream stride rawCell730
def rawCell731 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 290)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t623 : ℕ := Short.expand stream stride rawCell731
def rawCell732 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 295)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t624 : ℕ := Short.expand stream stride rawCell732
def rawCell733 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 299)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t625 : ℕ := Short.expand stream stride rawCell733
def rawCell734 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 488)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t626 : ℕ := Short.expand stream stride rawCell734
def rawCell735 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 595)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t627 : ℕ := Short.expand stream stride rawCell735
def rawCell736 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 608)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t628 : ℕ := Short.expand stream stride rawCell736
def rawCell737 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x688cd28a00000000000000000000000000000000000000000000000000000000000000000000000,1), (0x100,2), (0x440e78280ee41e049a502812f018ab0000d1b8e26af519d409237e4640003800000000000000000,3), (0x4fbb16178b781809735a00e20001200440000000002c003560c8260000140006005000000e026405,4), (0xa980c9bdb14a17ddbbda32374408b8af48f99b6d22d31cd5492385b1c0138001042ae0a84f107715,5), (0x11340801e00000000000000000000e50140056d4dc330da12ac4dc346e1e7446e035f606bd9bdcb7,6), (0xe4e717214f63000000003800002c000012003000dbf6a993a5,7), (0xa02c0180000000203c150308760400000000000000000,9), (0xb800000000000000000000000000000000000000000000000000000000000000000000,10), (0xa2d8e32d1b02d528b8240003a0021e80000000000,11)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v108 : ℕ := Short.expand stream stride rawCell737
def rawCell738 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 270)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t629 : ℕ := Short.expand stream stride rawCell738
def rawCell739 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 154)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t630 : ℕ := Short.expand stream stride rawCell739
def rawCell740 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x1133b05600000000000000000000000000000000000000000000000000000000000000000000000,1), (0x160,2), (0x7403b81c053812054a001001402c9e0000a0e912552f9686075b6f0600006000000000000000000,3), (0x1a49072e6008280f3ab3003c0003c00580000000002e002ca0181e000000001c004400003608b00c,4), (0x358ef39a25884c6ef9b32779d12c5d6629b7664b099391ec80b3d696341c1801c1254b9cd4405d13,5), (0x967c0e0e6001000300002680000132481be925695400aad52252f03cb846454099c99b7e29651725,6), (0x7a574f5d9642b2a0fb2edd5c765c00315978d2186b40000000d00008181c0500071411662d722fda,7), (0x70405562ed0fa7c5e79373c0b6290cf5939c0fc17d4f5dd0b999272d36bc59bdd5ed94978a0ca648,8), (0x32a6a149ea786ba3c0bd05bb7b0589d11d4c5cc021c0008279e299800325804020016007b2000009,9), (0x800750000948161b9b77366dac005d6b8a104b7737391008db6e3b1aeb0975106306dcc8ad2e040f,10), (0x8ba30474ab4076743c40650e001a6004cad03800e0080,11)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v109 : ℕ := Short.expand stream stride rawCell740
def rawCell741 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 275)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t631 : ℕ := Short.expand stream stride rawCell741
def rawCell742 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 177)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t632 : ℕ := Short.expand stream stride rawCell742
def rawCell743 : ℕ := by
  run_tac
    let w := short (thin 10 0x26d251d5f4ae16c2b2d6c54cfc10d24921a82942b2aa86a5050093dea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t633 : ℕ := Short.expand stream stride rawCell743
def rawCell744 : ℕ := by
  run_tac
    let w := short (thin 10 0x149e51bb8cae18a2b22d854ea88ad24c21a49242b2d286a55500ca0a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t634 : ℕ := Short.expand stream stride rawCell744
def rawCell745 : ℕ := by
  run_tac
    let w := short (thin 10 0x158651b7bcae1af2b231454e9c0ad26ea1a49842b2be86a5a500caaa01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t635 : ℕ := Short.expand stream stride rawCell745
def rawCell746 : ℕ := by
  run_tac
    let w := short (thin 10 0x237e5180d94e5cb2b235e54ce8d0d40221a4dd42a35baea57d00cb4a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t636 : ℕ := Short.expand stream stride rawCell746
def rawCell747 : ℕ := by
  run_tac
    let w := short (thin 28 0x6589508612951325e46fca95619650232d560a55537caf686970036535bde5d00314702528adf528972cab0d794d18a29a724860e8d0bd3814f8044129ba84d26109c09a1b4b64269ca8506b752cafa01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t637 : ℕ := Short.expand stream stride rawCell747
def rawCell748 : ℕ := by
  run_tac
    let w := short (thin 40 0x3b09608612a91325c46fcb756195477a51e046592cb4bd5ab946b052ca6ae54b074b2661970ca92b6ae65cb914a2a6f97cd0d2bc06cab37bcb000628604a535bea5c2e59481af29a314574e49031e0a03a4a28c74684a9c0abbeda094634368688093750124c20b81340296c80d395058d6ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t638 : ℕ := Short.expand stream stride rawCell748
def rawCell749 : ℕ := by
  run_tac
    let w := short (thin 10 0x10d251b3acae73397201054cfc50d55d15a42e42a9ca86940500c11a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t639 : ℕ := Short.expand stream stride rawCell749
def wireM4R6S0 : ℕ × ℕ := by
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
    let x ← collect [180, 283, 595, 608, 278, 151, 152, 275, 154, 177]
    let y ← collect [584, 589, 600, 695, 711, 716, 717, 723, 739, 742]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM4R6S0 : Bundle.Follows s 1024 wireM4R6S0.1 wireM4R6S0.2 :=
  Bundle.follow readyGate6 (by decide +kernel) (by decide +kernel)

def wireM4R0S0 : ℕ × ℕ := by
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
    let x ← collect [488, 595, 608, 283, 278]
    let y ← collect [586, 604, 704, 708, 719]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM4R0S0 : Bundle.Follows s 1 wireM4R0S0.1 wireM4R0S0.2 :=
  Bundle.follow readyGate0 (by decide +kernel) (by decide +kernel)

def wireM4R3S0 : ℕ × ℕ := by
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
    let x ← collect [181, 595, 182, 608, 283, 153, 278, 152, 275]
    let y ← collect [587, 602, 605, 702, 706, 709, 715, 720, 741]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM4R3S0 : Bundle.Follows s 32 wireM4R3S0.1 wireM4R3S0.2 :=
  Bundle.follow readyGate3 (by decide +kernel) (by decide +kernel)

def wireM4R9S0 : ℕ × ℕ := by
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
    let x ← collect [278, 283, 152, 595, 151, 608, 275, 150, 168, 273, 270]
    let y ← collect [590, 591, 594, 598, 607, 611, 712, 713, 721, 724, 738]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM4R9S0 : Bundle.Follows s 32768 wireM4R9S0.1 wireM4R9S0.2 :=
  Bundle.follow readyGate9 (by decide +kernel) (by decide +kernel)

def wireM4R12S0 : ℕ × ℕ := by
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
    let x ← collect [595, 608]
    let y ← collect [596, 609]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM4R12S0 : Bundle.Follows s 1048576 wireM4R12S0.1 wireM4R12S0.2 :=
  Bundle.follow readyGate12 (by decide +kernel) (by decide +kernel)

def wireM4R21S0 : ℕ × ℕ := by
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
    let x ← collect [46, 58, 168, 154, 150, 151, 152, 153, 166, 167, 175, 176]
    let y ← collect [628, 640, 647, 648, 650, 651, 652, 653, 665, 666, 673, 674]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM4R21S0 : Bundle.Follows s 34359738368 wireM4R21S0.1 wireM4R21S0.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

def wireM4R21S1 : ℕ × ℕ := by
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
    let x ← collect [179, 180, 181, 182, 190, 192, 194, 199, 201, 203, 205, 197]
    let y ← collect [676, 677, 678, 679, 686, 687, 688, 690, 691, 692, 693, 696]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM4R21S1 : Bundle.Follows s 34359738368 wireM4R21S1.1 wireM4R21S1.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

def wireM4R15S0 : ℕ × ℕ := by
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
    let x ← collect [270, 273, 275, 278, 283, 286, 290, 295, 299, 488, 595, 608]
    let y ← collect [725, 726, 727, 728, 729, 730, 731, 732, 733, 734, 735, 736]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM4R15S0 : Bundle.Follows s 33554432 wireM4R15S0.1 wireM4R15S0.2 :=
  Bundle.follow readyGate15 (by decide +kernel) (by decide +kernel)

lemma q496 : Good s t496 := Bundle.recover ready fiveMask_ok wiredM4R6S0 0 (by decide) t496 q151 (by decide +kernel) (by decide +kernel)
lemma p88 : Good s v88 := Short.verify (d:=stride) hs stream_ok v88 [(0x4c0038360c981c06b2803407501c5083c0c9b7cb780e7680a56e23e5c0706800000000000000000,packedGroup3), (0x570ad971bd982206f860002600008004000000000016005aa0202e000019000c00380000360c580e,group4), (0x5de92de4271e3b90791571f87e3140991e08ea0e3c019c7980244590000000000038000000000002,group5), (0x28000100095c00ea800003ab5801b033b779d835197e1a38bec842ba329d49c8c0cbde09c1,group6), (0x2eec56e41a338f74f161cdb706c0000000000000000000000005c009800502c00e80110000000000,group7), (0x6441a7cdec54d759894781eb5273c9cf75c810d53e326f769421048bd929c8d96ee77a0732067619,group8)] (Packet.add 23 q495 (Packet.add 8 q496 (Packet.add 14 q494 (Packet.add 23 p87 (partial_zero s))))) (by decide +kernel)
lemma q497 : Good s t497 := Bundle.recover ready fiveMask_ok wiredM4R0S0 0 (by decide) t497 p84 (by decide +kernel) (by decide +kernel)
lemma q498 : Good s t498 := Bundle.recover ready fiveMask_ok wiredM4R3S0 0 (by decide) t498 q152 (by decide +kernel) (by decide +kernel)
lemma p89 : Good s v89 := Short.verify (d:=stride) hs stream_ok v89 [(0x5418d00c0a6811025aa0741008245d83608e9a5b30e3a6ec98592f6440c04000000000000000000,packedGroup3), (0xa0af24a4e9b03c02e7a0001600022004c00000000012004320a02000001300200018000014075814,group4), (0xc9eba82d36ea79af3e8ead16bcb1b298c30568b56d4984d693dd51d0000000000400800000000012,group5), (0x6c00024003b8c08740000369b8010bdb9a4278e572c007b982df1926bce25b1eb1b7276ad3,group6), (0x5d16c80907ee2446c8f444c5d6a000000000000000000000000040030017058001000d0000000000,group7), (0x81404f5919bd6744f6c233333aef2f2527b2060ad9f348d98f1bd8c511ae8f9bb4bcfb742ebdaf60,group8)] (Packet.add 8 q497 (Packet.add 23 q498 (Packet.add 2 q494 (Packet.add 3 p86 (Packet.add 21 p87 (Packet.add 27 p88 (partial_zero s))))))) (by decide +kernel)
lemma q499 : Good s t499 := Bundle.recover ready fiveMask_ok wiredM4R6S0 5 (by decide) t499 p59 (by decide +kernel) (by decide +kernel)
lemma q500 : Good s t500 := Bundle.recover ready fiveMask_ok wiredM4R9S0 0 (by decide) t500 p58 (by decide +kernel) (by decide +kernel)
lemma q501 : Good s t501 := Bundle.recover ready fiveMask_ok wiredM4R9S0 5 (by decide) t501 p59 (by decide +kernel) (by decide +kernel)
lemma q502 : Good s t502 := shift hs t502 1049664 0x16930074e50003001bcc0057d7000e00234600583a0019001c8100585e00130030640031a5001a002e66003202001a002c0b0032040015003092003333001a002eca0032ea0001002ee50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p90 : Good s v90 := Short.verify (d:=stride) hs stream_ok v90 [(0x76603c0c5034000000000000000000000000000000000000000000000000000000000,group4), (0xd8000c001aefab4160fa02800,group5), (0x640a0b01a000000000000000000000000c0000000000000000000000000000000000000000000000,group6), (0xb259a773797cc000000090000024000010005400adfa9cc548,group7), (0x2e0000000000000000000000000000000000000000000000000000000000000000000000000000,group8)] (Packet.add 24 q499 (Packet.add 7 q500 (Packet.add 20 q501 (Packet.add 24 q502 (partial_zero s))))) (by decide +kernel)
lemma q503 : Good s t503 := Bundle.recover ready fiveMask_ok wiredM4R9S0 10 (by decide) t503 q126 (by decide +kernel) (by decide +kernel)
lemma p91 : Good s v91 := Short.verify (d:=stride) hs stream_ok v91 [(0x64c9cae54023a6909253ba5b70406868e83c2a8eb5c0000000000000000000000000000000000000,packedGroup0), (0x801e,packedGroup1), (0x97bdd00f3e89b0287bda3b71f3ad0281dd5ab7dcc00000000000000000001c000000,packedGroup2), (0x1c11483609e414035f405415f03b190020ebd6a2e10af2f8ae12898381204400000000000000000,packedGroup3), (0xe0333e46643934049cb206cc188140d4c00c5c00049a012f20776a0e83ba03200450101032050405,group4), (0xf4033c88263358633fcc924a902826806c9f331b6f928b777d35479e9c1cc000057124ececd0024c,group5), (0x41000010a0010001000025c0000257301b482a5a1d57a9cc353472a95334b37356c3ad864067239b,group6), (0xe8cb94af4ba54671979295d00ef0147b8fb7af04ea7d3576aa13000b400a045008ac13892cd5c511,group7), (0x3bf6e2ed6db40aff3e6b736cc0e92c9e164d013972d37cc98643796f25fd65b19c3a84b681c6b120,group8)] (Packet.add 17 q503 (Packet.add 5 q502 (Packet.add 27 p86 (partial_zero s)))) (by decide +kernel)
lemma q504 : Good s t504 := Bundle.recover ready fiveMask_ok wiredM4R12S0 0 (by decide) t504 p91 (by decide +kernel) (by decide +kernel)
lemma p92 : Good s v92 := Short.verify (d:=stride) hs stream_ok v92 [(0x1818001c0e0016002e00240e001e50002051e44396f2272126da460001c00000000000000000000,packedGroup3), (0x1c0000a000000000000000000000000000000000000000000036098007,group4), (0xa8ea1000000000000000000000000000000000000000000000000000000000000000000000000000,group5), (0x1c0000c0020000e74000037b00009a0fc9a0e9c58889dd44ca1f80be9ca95e203ab6b7e905,group6), (0x6b8d489620d6bb7ca4caf0902f68000000000000000000000000c002800304400880070000000000,group7), (0x3ac17423557f5bcb6e4d2a15326880d301ae30c703bc2ded15903dcc4a0d7be5203c173c521c6439,group8)] (Packet.add 3 q504 (Packet.add 16 q494 (Packet.add 16 p86 (Packet.add 13 p87 (Packet.add 4 p88 (Packet.add 16 p89 (partial_zero s))))))) (by decide +kernel)
lemma q505 : Good s t505 := Bundle.recover ready fiveMask_ok wiredM4R9S0 15 (by decide) t505 p91 (by decide +kernel) (by decide +kernel)
lemma p93 : Good s v93 := Short.verify (d:=stride) hs stream_ok v93 [(0x700b600608c401027450501df010340260b3479c2446e78eccb00c2680001000000000000000000,packedGroup3), (0x83bbb2dc347840000000001400032004c00a80000018005020a814000015002a00640000380dac0e,group4), (0x460d63c57b1f013461131c6731df7435aa90606a325b0e2f44000000440e0000000000000000024c,group5), (0x40006c0020000408000003bd8012b620b4530134fbb857885c390136360b1e0f238809dfe,group6), (0x9b24de5e5a4422b0638a06b5d4e40000000000000000000000078007801a06c00480030000000000,group7), (0xc440ebedc3af90bce64c6ac75b5fc5559ee06c68d52fe16a254770c117ba89a61323a63b70ef2e47,group8)] (Packet.add 30 q505 (Packet.add 27 q504 (Packet.add 10 q494 (Packet.add 8 p86 (Packet.add 12 p87 (Packet.add 23 p88 (Packet.add 17 p89 (Packet.add 20 p92 (partial_zero s))))))))) (by decide +kernel)
lemma q506 : Good s t506 := Bundle.recover ready fiveMask_ok wiredM4R6S0 10 (by decide) t506 p91 (by decide +kernel) (by decide +kernel)
lemma p94 : Good s v94 := Short.verify (d:=stride) hs stream_ok v94 [(0x5c13902208b40004b5902807e01ed202a0f61331ccba0725197988ec40005c00000000000000000,packedGroup3), (0x2096e6a7a4d820000000002000002006400e00000020001420181e00001e0004005000002004080c,group4), (0xef09dbaea0c4e65b9ede24e8528fd6e22af909880641a247b90000007007000000000000000002a6,group5), (0x6000060001000085800001908000f4cfb095daca8026ce51274c7e42e027cb5545e1cd37aa,group6), (0x4a44a6a16ebb5aaf5568dcd80f0400000000000000000000000740018001038007000a0000000000,group7), (0x821270b552b1b33c96c323482a6bc920d6fb50c831eccc5abba70b47598493b861ba5b241d6d110f,group8)] (Packet.add 22 q506 (Packet.add 5 q505 (Packet.add 26 q504 (Packet.add 25 q494 (Packet.add 11 p86 (Packet.add 30 p87 (Packet.add 22 p88 (Packet.add 18 p89 (Packet.add 9 p92 (Packet.add 26 p93 (partial_zero s))))))))))) (by decide +kernel)
lemma q507 : Good s t507 := Bundle.recover ready fiveMask_ok wiredM4R3S0 5 (by decide) t507 p91 (by decide +kernel) (by decide +kernel)
lemma p95 : Good s v95 := Short.verify (d:=stride) hs stream_ok v95 [(0xc1d202e04040104f8b04c0eb0336382805a2072010675541403cc3100003400000000000000000,packedGroup3), (0x5561eecc5b681403900000140003c00380000000001e003440182e000011000c006800002a051001,group4), (0x1c1e574923a88cf3c939d9268b7a31f29200f09e2a009d69e0618b90000000000000000000000009,group5), (0x280071c005ac00002bc70015970e4d665dbe39e754cb3ea8c8a92805e6b317a693944,group6), (0x6ab448e672309217b1dbc3f42b08000000000000000000000005c00b801d03800e00010000000000,group7), (0xb44062954c90d009849b0bd6f8c8f371389b4441d6173f5ae601071b4891f5cf84c9cc050140e23e,group8)] (Packet.add 27 q507 (Packet.add 5 q504 (Packet.add 18 q494 (Packet.add 17 p86 (Packet.add 3 p87 (Packet.add 7 p88 (Packet.add 1 p89 (Packet.add 24 p92 (Packet.add 9 p93 (Packet.add 4 p94 (partial_zero s))))))))))) (by decide +kernel)
lemma q508 : Good s t508 := Bundle.recover ready fiveMask_ok wiredM4R0S0 5 (by decide) t508 p91 (by decide +kernel) (by decide +kernel)
lemma q509 : Good s t509 := Bundle.recover ready fiveMask_ok wiredM4R3S0 10 (by decide) t509 p29 (by decide +kernel) (by decide +kernel)
lemma p96 : Good s v96 := Short.verify (d:=stride) hs stream_ok v96 [(0x1011080e08281e03ce406414600e7c81804513a58a17795f17a6305640000000000000000000000,packedGroup3), (0x1a56adc86ce00c0ed40000040003600140000000003c0014e0b0280000060014002000000c0de80d,group4), (0xdd2291ab5dafbd5e0e3c92693b9d5e89d2e8694ff3c803df4dce4990000000000000000000000001,group5), (0x300005c00ef820ee00000174480107e61a86cda28902f4b12dec71d3017cb37a02c358c914,group6), (0x63bd25483a6d6903b907510c261c000000000000000000000000c001801902c002801d0000000000,group7), (0x1d0174b99edce2b32b4aae8b32799c5e731127749c9b6465f3c62e6b1cb3ce4e8c1e51651962f21e,group8)] (Packet.add 11 q508 (Packet.add 20 q509 (Packet.add 15 q504 (Packet.add 15 p86 (Packet.add 13 p88 (Packet.add 7 p89 (Packet.add 16 p92 (Packet.add 9 p93 (Packet.add 16 p94 (Packet.add 12 p95 (partial_zero s))))))))))) (by decide +kernel)
lemma q510 : Good s t510 := Bundle.recover ready fiveMask_ok wiredM4R9S0 20 (by decide) t510 q125 (by decide +kernel) (by decide +kernel)
lemma p97 : Good s v97 := Short.verify (d:=stride) hs stream_ok v97 [(0x4b3b1d0ca2c466a98d3d6b215ba504c3569afba6de80000000000000000000000000000000000000,packedGroup0), (0xa800d,packedGroup1), (0x2c541966c07ba27a405f10a2e899091a47ed248f591979ec7c80000000000000000000000068000,packedGroup2), (0x680900160d1c010252004c18a80bb983801b2395ef5e661c1e98787dc0004800000000000000818,packedGroup3), (0xbaaed88c2bb8020d1dae054d2902803ec0063c0002e80e6c205b5002039805520920164004016812,group4), (0x9591341d8b3774d6212853ac51676945a615c509f826c570079af0d641148000d2e52687870004f,group5), (0x1740000ca001800e000079000002c8e029a1ae9a60a4fe94064232d1a3662c7dc6879e9165170fa7,group6), (0xb018fbd55355d62b5f524919c8e4030e32b95c409559bb0000794005b40207960c2011053d63489c,group7), (0x5d80cc2f3d9f1d5a34fe9b0852df35315816025c4c56189fb18b6b57ce0513162c0f8a71c31ad67a,group8)] (Packet.add 18 q510 (Packet.add 9 q503 (Packet.add 21 q502 (Packet.add 21 q506 (Packet.add 19 q505 (Packet.add 12 q504 (Packet.add 9 q494 (Packet.add 17 p87 (Packet.add 24 p88 (Packet.add 7 p89 (Packet.add 23 p92 (Packet.add 1 p93 (Packet.add 23 p94 (Packet.add 22 p91 (partial_zero s))))))))))))))) (by decide +kernel)
lemma q511 : Good s t511 := Bundle.recover ready fiveMask_ok wiredM4R12S0 5 (by decide) t511 p97 (by decide +kernel) (by decide +kernel)
lemma p98 : Good s v98 := Short.verify (d:=stride) hs stream_ok v98 [(0x641e003c04801d001c00641d003a500160a862e2a10000000000000000000000000000000000000,packedGroup3), (0x200001000000000000000000000000000000000000000000002409801e,group4), (0x524b8000000000000000000000000000000000000000000000000000000000000000000000000000,group5), (0x480003400d80000d8000007200018550443a5cf7a1843f6266dd20089e505360622637dc69,group6), (0xaed768c55a75b2a72c74d526e2b0000000000000000000000002000b001a00c00280110000000000,group7), (0x86816b22c9f62b608a090b35e326d7a19458b2f8f4a6659d58e821d0119332d3a5875262cc604576,group8)] (Packet.add 20 q511 (Packet.add 25 q494 (Packet.add 17 p86 (Packet.add 30 p87 (Packet.add 23 p88 (Packet.add 25 p89 (Packet.add 28 p92 (Packet.add 19 p93 (Packet.add 2 p94 (Packet.add 15 p95 (Packet.add 5 p96 (partial_zero s)))))))))))) (by decide +kernel)
lemma q512 : Good s t512 := Bundle.recover ready fiveMask_ok wiredM4R9S0 25 (by decide) t512 p97 (by decide +kernel) (by decide +kernel)
lemma q513 : Good s t513 := shift hs t513 34359738371 0x17d90074e50003001c1a0057d7000e001cdb00583a001900213f00585e0013002a980031a5001a002b19003202001a002df70032040015002eeb003333001a002e840032ea00010030710033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q514 : Good s t514 := shift hs t514 34359738402 0x13a20074e5000300179b0057d7000e001cbc00583a0019001cdb00585e00130027010031a5001a002b1b003202001a002b190032040015002e87003333001a002eeb0032ea0001002e840033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q515 : Good s t515 := shift hs t515 34359738433 0x13b10074e500030016e40057d7000e001cd900583a0019001cbc00585e00130027080031a5001a002b0c003202001a002b1b0032040015002e96003333001a002e870032ea0001002eeb0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q516 : Good s t516 := shift hs t516 34359738464 0x17870074e50003001ad50057d7000e00213200583a0019001cd900585e0013002a630031a5001a002ddd003202001a002b0c0032040015003073003333001a002e960032ea0001002e870033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q517 : Good s t517 := shift hs t517 34359738432 0x145b0074e500080012360057d700050012680057fa001c00178700583a00090013b100585e001200203c00323f001500153e003192000a001b1a003290000f00167a0031f40018001ad5003202000d0016e4003204001a001b430032a90007001b3000321e00050016d000324800020021320033330016001cd90032ea000d001cbc0033b6000d002a140016ab0018002a630012d8001700270800130d000f002ddd0017b80009002b0c0013d10013002b1b0017f60013002e030017f4001b002b400013bb0013002b22001826001400307300235e0005002e96001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q518 : Good s t518 := shift hs t518 34359738432 0x116200587b00100012360057d7000a0012680057fa001800178700583a00170013b100585e000a0012dd00349f000700203c00323f00120014c50031ac001d0014d70031a8000300153e00319200120019590031cd00090015860031ba00120015ab0031a600180015bb0031a5000d001aec0031db00190016e90031f90002001b1a003290001e00167a0031f4000f001ad500320200160016e40032040010001b430032a90003001b3000321e000d0016d000324800180021320033330008001cd90032ea000d001cbc0033b6001d002a140016ab0006002acf00127c00030027000012fc0006002a630012d8001200270800130d0017002db7001a5b0009002ac40015e2001b002ae2001a890002002b0c0013d10002002b1b0017f6000b002e030017f40001002b400013bb0003002b22001826000b00307300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q519 : Good s t519 := shift hs t519 34359739394 0x129b0074e5000300168c0057d7000e00172c00583a0019001b8200585e0013002aaa0031a5001a002747003202001a002ae30032040015002b22003333001a002b6a0032ea0001002e0c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q520 : Good s t520 := shift hs t520 34359739425 0xf3f0074e500030012c50057d7000e0016d000583a001900172c00585e00130027120031a5001a002738003202001a0027470032040015002b40003333001a002b220032ea0001002b6a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q521 : Good s t521 := shift hs t521 34359739456 0x12680074e5000300167a0057d7000e001b3000583a00190016d000585e0013002a760031a5001a002acb003202001a0027380032040015002e03003333001a002b400032ea0001002b220033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q522 : Good s t522 := shift hs t522 34359739424 0xfc30074e50008000e9d0057d7000500122c0057fa001c00126800583a0009000f3f00585e0012001aa400323f00150014f4003192000a00161e003290000f0016730031f4001800167a003202000d0012c5003204001a001b840032a90007001b4300321e000500173d0032480002001b3000333300160016d00032ea000d00172c0033b6000d00261c0016ab0018002a760012d8001700271200130d000f002acb0017b800090027380013d100130027470017f60013002df90017f4001b002b390013bb0013002b2f0018260014002e0300235e0005002b40001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q523 : Good s t523 := shift hs t523 34359739424 0xdd700587b0010000e9d0057d7000a00122c0057fa001800126800583a0017000f3f00585e000a000e9e00349f0007001aa400323f00120010ed0031ac001d0011120031a800030014f4003192001200153e0031cd00090011890031ba001200115b0031a600180016020031a5000d0015bb0031db001900125e0031f9000200161e003290001e0016730031f4000f00167a00320200160012c50032040010001b840032a90003001b4300321e000d00173d0032480018001b3000333300080016d00032ea000d00172c0033b6001d00261c0016ab000600261e00127c00030022850012fc0006002a760012d8001200271200130d0017002a63001a5b00090027080015e2001b002701001a8900020027380013d100020027470017f6000b002df90017f40001002b390013bb0003002b2f001826000b002e0300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q524 : Good s t524 := shift hs t524 34359740448 0x122c0074e500030016730057d7000e001b4300583a001900173d00585e0013002a810031a5001a002ae9003202001a0027510032040015002df9003333001a002b390032ea0001002b2f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q525 : Good s t525 := shift hs t525 34359740416 0x130a0074e500080011c50057d700050016450057fa001c00122c00583a000900127d00585e0012001a6c00323f0015001985003192000a001afd003290000f001b020031f40018001673003202000d0016a2003204001a00207c0032a90007001b8400321e0005001b810032480002001b43003333001600173d0032ea000d001b830033b6000d002a560016ab0018002a810012d80017002ad500130d000f002ae90017b800090027510013d10013002b270017f60013002e260017f4001b002b680013bb0013002e280018260014002df900235e0005002b39001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q526 : Good s t526 := shift hs t526 34359740416 0x113400587b00100011c50057d7000a0016450057fa001800122c00583a001700127d00585e000a000ed000349f0007001a6c00323f00120014e60031ac001d0014df0031a8000300198500319200120014f40031cd00090015ac0031ba00120015c90031a60018001aba0031a5000d0016020031db00190016530031f90002001afd003290001e001b020031f4000f00167300320200160016a2003204001000207c0032a90003001b8400321e000d001b810032480018001b43003333000800173d0032ea000d001b830033b6001d002a560016ab00060026ad00127c00030026ff0012fc0006002a810012d80012002ad500130d0017002a76001a5b00090027120015e2001b002aaa001a8900020027510013d10002002b270017f6000b002e260017f40001002b680013bb0003002e28001826000b002df900235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q527 : Good s t527 := shift hs t527 34359741440 0x16450074e50003001b020057d7000e001b8400583a0019001b8100585e0013002dd20031a5001a002b32003202001a002b5e0032040015002e26003333001a002b680032ea0001002e280033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q528 : Good s t528 := shift hs t528 34359740416 0x130a0074e5000200117b0057e4001c0011c50057d700040016450057fa001b00122c00583a001600127d00585e000d000ed000349f0015001a6c00323f000a0014e60031ac000a00198500319200150015c90031a600180016020031db00050016530031f90002001afd0032900013001b020031f4000900167300320200180016a2003204001100207c0032a90014001b8400321e0002001b81003248000c001b43003333000600173d0032ea000b001b830033b6000b002a560016ab0007002dd20016fc0018002a76001a5b001b0027120015e20013002aaa001a890014002b3200139a0018002b5e0013970011002ae90017b8000e0027510013d1000b002b270017f6000b002e260017f4001c002b680013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q529 : Good s t529 := Bundle.recover ready fiveMask_ok wiredM4R21S0 0 (by decide) t529 q30 (by decide +kernel) (by decide +kernel)
lemma q530 : Good s t530 := shift hs t530 34359771138 0x12760074e50003001b800057d7000e00179b00583a0019001c1a00585e001300271d0031a5001a002b1f003202001a002e120032040015002b1b003333001a002b190032ea0001002df70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q531 : Good s t531 := shift hs t531 34359771169 0xf390074e500030016c50057d7000e0016e400583a001900179b00585e00130022850031a5001a002ab8003202001a002b1f0032040015002b0c003333001a002b1b0032ea0001002b190033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q532 : Good s t532 := shift hs t532 34359771200 0x12360074e50003001b1a0057d7000e001ad500583a00190016e400585e001300261e0031a5001a002dc7003202001a002ab80032040015002ddd003333001a002b0c0032ea0001002b1b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q533 : Good s t533 := shift hs t533 34359771168 0xf990074e500080012310057d70005000e9d0057fa001c00123600583a0009000f3900585e0012001a5100323f0015001112003192000a001b54003290000f00161e0031f40018001b1a003202000d0016c5003204001a0016730032a9000700167a00321e00050012c50032480002001ad500333300160016e40032ea000d00179b0033b6000d002a210016ab001800261e0012d8001700228500130d000f002dc70017b80009002ab80013d10013002b1f0017f60013002acb0017f4001b0027380013bb00130027470018260014002ddd00235e0005002b0c001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q534 : Good s t534 := shift hs t534 34359771168 0xded00587b00100012310057d7000a000e9d0057fa001800123600583a0017000f3900585e000a000e9a00349f0007001a5100323f00120010e50031ac001d0014e00031a8000300111200319200120014d70031cd000900116d0031ba001200160c0031a6001800115b0031a5000d0015ab0031db00190012210031f90002001b54003290001e00161e0031f4000f001b1a00320200160016c500320400100016730032a9000300167a00321e000d0012c50032480018001ad500333300080016e40032ea000d00179b0033b6001d002a210016ab0006002a4c00127c00030026db0012fc000600261e0012d8001200228500130d0017002acf001a5b00090027000015e2001b0026ef001a890002002ab80013d10002002b1f0017f6000b002acb0017f400010027380013bb0003002747001826000b002ddd00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q535 : Good s t535 := shift hs t535 34359772161 0xed70074e500030016bd0057d7000e0012c500583a001900168c00585e00130026ff0031a5001a002748003202001a002af60032040015002738003333001a0027470032ea0001002ae30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q536 : Good s t536 := shift hs t536 34359772192 0xe9d0074e5000300161e0057d7000e00167a00583a00190012c500585e00130026ad0031a5001a002aba003202001a0027480032040015002acb003333001a0027380032ea00010027470033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q537 : Good s t537 := shift hs t537 34359772160 0xf580074e500080011ed0057d700050011c50057fa001c000e9d00583a0009000ed700585e00120016b000323f00150014df003192000a001ba5003290000f001afd0031f4001800161e003202000d0016bd003204001a001b020032a9000700167300321e00050016a2003248000200167a00333300160012c50032ea000d00168c0033b6000d002a5f0016ab00180026ad0012d800170026ff00130d000f002aba0017b800090027480013d10013002af60017f60013002ae90017f4001b0027510013bb0013002b270018260014002acb00235e0005002738001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q538 : Good s t538 := shift hs t538 34359772160 0xdbb00587b00100011ed0057d7000a0011c50057fa0018000e9d00583a0017000ed700585e000a000c5100349f00070016b000323f00120010a20031ac001d0015290031a800030014df00319200120011120031cd00090011610031ba00120015b80031a600180015c90031a5000d00115b0031db00190011e00031f90002001ba5003290001e001afd0031f4000f00161e00320200160016bd0032040010001b020032a9000300167300321e000d0016a2003248001800167a00333300080012c50032ea000d00168c0033b6001d002a5f0016ab000600268700127c00030026e20012fc00060026ad0012d800120026ff00130d001700261e001a5b00090022850015e2001b00271d001a8900020027480013d10002002af60017f6000b002ae90017f400010027510013bb0003002b27001826000b002acb00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q539 : Good s t539 := shift hs t539 34359773184 0x11c50074e50003001afd0057d7000e00167300583a00190016a200585e0013002aa10031a5001a002afc003202001a002b330032040015002ae9003333001a0027510032ea0001002b270033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q540 : Good s t540 := shift hs t540 34359772160 0xf580074e50002000e060057e4001c0011ed0057d700040011c50057fa001b000e9d00583a0016000ed700585e000d000c5100349f00150016b000323f000a0010a20031ac000a0014df00319200150015b80031a6001800115b0031db00050011e00031f90002001ba50032900013001afd0031f4000900161e00320200180016bd0032040011001b020032a9001400167300321e00020016a2003248000c00167a00333300060012c50032ea000b00168c0033b6000b002a5f0016ab0007002aa10016fc001800261e001a5b001b0022850015e2001300271d001a890014002afc00139a0018002b330013970011002aba0017b8000e0027480013d1000b002af60017f6000b002ae90017f4001c0027510013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cells9 : List ℕ := [rawCell576, rawCell577, rawCell578, rawCell579, rawCell580, rawCell581, rawCell582, rawCell583, rawCell584, rawCell585, rawCell586, rawCell587, rawCell588, rawCell589, rawCell590, rawCell591, rawCell592, rawCell593, rawCell594, rawCell595, rawCell596, rawCell597, rawCell598, rawCell599, rawCell600, rawCell601, rawCell602, rawCell603, rawCell604, rawCell605, rawCell606, rawCell607, rawCell608, rawCell609, rawCell610, rawCell611, rawCell612, rawCell613, rawCell614, rawCell615, rawCell616, rawCell617, rawCell618, rawCell619, rawCell620, rawCell621, rawCell622, rawCell623, rawCell624, rawCell625, rawCell626, rawCell627, rawCell628, rawCell629, rawCell630, rawCell631, rawCell632, rawCell633, rawCell634, rawCell635, rawCell636, rawCell637, rawCell638, rawCell639]
def group9 : Short.Bucket s stream stride := ⟨cells9,by decide +kernel,directPush (x:=rawCell576) (by decide +kernel) p86 (directPush (x:=rawCell577) (by decide +kernel) q490 (directPush (x:=rawCell578) (by decide +kernel) q491 (directPush (x:=rawCell579) (by decide +kernel) q492 (directPush (x:=rawCell580) (by decide +kernel) q493 (directPush (x:=rawCell581) (by decide +kernel) q494 (directPush (x:=rawCell582) (by decide +kernel) p87 (directPush (x:=rawCell583) (by decide +kernel) q495 (directPush (x:=rawCell584) (by decide +kernel) q496 (directPush (x:=rawCell585) (by decide +kernel) p88 (directPush (x:=rawCell586) (by decide +kernel) q497 (directPush (x:=rawCell587) (by decide +kernel) q498 (directPush (x:=rawCell588) (by decide +kernel) p89 (directPush (x:=rawCell589) (by decide +kernel) q499 (directPush (x:=rawCell590) (by decide +kernel) q500 (directPush (x:=rawCell591) (by decide +kernel) q501 (directPush (x:=rawCell592) (by decide +kernel) q502 (directPush (x:=rawCell593) (by decide +kernel) p90 (directPush (x:=rawCell594) (by decide +kernel) q503 (directPush (x:=rawCell595) (by decide +kernel) p91 (directPush (x:=rawCell596) (by decide +kernel) q504 (directPush (x:=rawCell597) (by decide +kernel) p92 (directPush (x:=rawCell598) (by decide +kernel) q505 (directPush (x:=rawCell599) (by decide +kernel) p93 (directPush (x:=rawCell600) (by decide +kernel) q506 (directPush (x:=rawCell601) (by decide +kernel) p94 (directPush (x:=rawCell602) (by decide +kernel) q507 (directPush (x:=rawCell603) (by decide +kernel) p95 (directPush (x:=rawCell604) (by decide +kernel) q508 (directPush (x:=rawCell605) (by decide +kernel) q509 (directPush (x:=rawCell606) (by decide +kernel) p96 (directPush (x:=rawCell607) (by decide +kernel) q510 (directPush (x:=rawCell608) (by decide +kernel) p97 (directPush (x:=rawCell609) (by decide +kernel) q511 (directPush (x:=rawCell610) (by decide +kernel) p98 (directPush (x:=rawCell611) (by decide +kernel) q512 (directPush (x:=rawCell612) (by decide +kernel) q513 (directPush (x:=rawCell613) (by decide +kernel) q514 (directPush (x:=rawCell614) (by decide +kernel) q515 (directPush (x:=rawCell615) (by decide +kernel) q516 (directPush (x:=rawCell616) (by decide +kernel) q517 (directPush (x:=rawCell617) (by decide +kernel) q518 (directPush (x:=rawCell618) (by decide +kernel) q519 (directPush (x:=rawCell619) (by decide +kernel) q520 (directPush (x:=rawCell620) (by decide +kernel) q521 (directPush (x:=rawCell621) (by decide +kernel) q522 (directPush (x:=rawCell622) (by decide +kernel) q523 (directPush (x:=rawCell623) (by decide +kernel) q524 (directPush (x:=rawCell624) (by decide +kernel) q525 (directPush (x:=rawCell625) (by decide +kernel) q526 (directPush (x:=rawCell626) (by decide +kernel) q527 (directPush (x:=rawCell627) (by decide +kernel) q528 (directPush (x:=rawCell628) (by decide +kernel) q529 (directPush (x:=rawCell629) (by decide +kernel) q530 (directPush (x:=rawCell630) (by decide +kernel) q531 (directPush (x:=rawCell631) (by decide +kernel) q532 (directPush (x:=rawCell632) (by decide +kernel) q533 (directPush (x:=rawCell633) (by decide +kernel) q534 (directPush (x:=rawCell634) (by decide +kernel) q535 (directPush (x:=rawCell635) (by decide +kernel) q536 (directPush (x:=rawCell636) (by decide +kernel) q537 (directPush (x:=rawCell637) (by decide +kernel) q538 (directPush (x:=rawCell638) (by decide +kernel) q539 (directPush (x:=rawCell639) (by decide +kernel) q540 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q541 : Good s t541 := Bundle.recover ready fiveMask_ok wiredM4R21S0 5 (by decide) t541 q42 (by decide +kernel) (by decide +kernel)
lemma q542 : Good s t542 := shift hs t542 34359803905 0x12670074e50003001b090057d7000e0016c500583a0019001b8000585e00130026e20031a5001a002afb003202001a002e000032040015002ab8003333001a002b1f0032ea0001002e120033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q543 : Good s t543 := shift hs t543 34359803936 0x12310074e50003001b540057d7000e001b1a00583a00190016c500585e00130026870031a5001a002dde003202001a002afb0032040015002dc7003333001a002ab80032ea0001002b1f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q544 : Good s t544 := shift hs t544 34359803904 0x12f00074e500080016160057d700050011ed0057fa001c00123100583a000900126700585e0012001a8400323f0015001529003192000a002005003290000f001ba50031f40018001b54003202000d001b09003204001a001afd0032a9000700161e00321e00050016bd0032480002001b1a00333300160016c50032ea000d001b800033b6000d002d880016ab00180026870012d800170026e200130d000f002dde0017b80009002afb0013d10013002e000017f60013002aba0017f4001b0027480013bb0013002af60018260014002dc700235e0005002ab8001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q545 : Good s t545 := shift hs t545 34359803904 0x10e400587b00100016160057d7000a0011ed0057fa001800123100583a001700126700585e000a000ebb00349f0007001a8400323f00120014b00031ac001d0019c80031a8000300152900319200120014e00031cd00090015660031ba0012001a700031a600180015b80031a5000d00160c0031db00190016420031f90002002005003290001e001ba50031f4000f001b540032020016001b090032040010001afd0032a9000300161e00321e000d0016bd0032480018001b1a00333300080016c50032ea000d001b800033b6001d002d880016ab0006002aa500127c0003002ac10012fc00060026870012d800120026e200130d0017002a4c001a5b00090026db0015e2001b002a9d001a890002002afb0013d10002002e000017f6000b002aba0017f400010027480013bb0003002af6001826000b002dc700235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q546 : Good s t546 := shift hs t546 34359804928 0x11ed0074e50003001ba50057d7000e00161e00583a00190016bd00585e0013002aa20031a5001a002b11003202001a002b020032040015002aba003333001a0027480032ea0001002af60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q547 : Good s t547 := shift hs t547 34359803904 0x12f00074e5000200116c0057e4001c0016160057d700040011ed0057fa001b00123100583a001600126700585e000d000ebb00349f0015001a8400323f000a0014b00031ac000a0015290031920015001a700031a6001800160c0031db00050016420031f900020020050032900013001ba50031f40009001b540032020018001b090032040011001afd0032a9001400161e00321e00020016bd003248000c001b1a00333300060016c50032ea000b001b800033b6000b002d880016ab0007002aa20016fc0018002a4c001a5b001b0026db0015e20013002a9d001a890014002b1100139a0018002b020013970011002dde0017b8000e002afb0013d1000b002e000017f6000b002aba0017f4001c0027480013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q548 : Good s t548 := Bundle.recover ready fiveMask_ok wiredM4R21S0 10 (by decide) t548 q140 (by decide +kernel) (by decide +kernel)
lemma q549 : Good s t549 := Bundle.recover ready fiveMask_ok wiredM4R21S0 15 (by decide) t549 q127 (by decide +kernel) (by decide +kernel)
lemma q550 : Good s t550 := shift hs t550 34359836672 0x16160074e500030020050057d7000e001b5400583a0019001b0900585e0013002b080031a5001a002e1a003202001a002e350032040015002dde003333001a002afb0032ea0001002e000033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q551 : Good s t551 := Bundle.recover ready fiveMask_ok wiredM4R21S0 20 (by decide) t551 q124 (by decide +kernel) (by decide +kernel)
lemma q552 : Good s t552 := Bundle.recover ready fiveMask_ok wiredM4R21S0 25 (by decide) t552 q125 (by decide +kernel) (by decide +kernel)
lemma q553 : Good s t553 := Bundle.recover ready fiveMask_ok wiredM4R21S0 30 (by decide) t553 q126 (by decide +kernel) (by decide +kernel)
lemma q554 : Good s t554 := Bundle.recover ready fiveMask_ok wiredM4R21S0 35 (by decide) t554 p26 (by decide +kernel) (by decide +kernel)
lemma q555 : Good s t555 := shift hs t555 34360786946 0x11fa0074e500030016170057d7000e0016e000583a0019001ad000585e0013002a880031a5001a0026ef003202001a002a610032040015002ae2003333001a002b0d0032ea0001002dd10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q556 : Good s t556 := shift hs t556 34360786977 0xf330074e500030012210057d7000e0016e900583a00190016e000585e00130026da0031a5001a002700003202001a0026ef0032040015002ac4003333001a002ae20032ea0001002b0d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q557 : Good s t557 := shift hs t557 34360787008 0x12520074e500030015ab0057d7000e001aec00583a00190016e900585e0013002a170031a5001a002acf003202001a0027000032040015002db7003333001a002ac40032ea0001002ae20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q558 : Good s t558 := shift hs t558 34360786976 0xfab0074e50008000e600057d70005000e920057fa001c00125200583a0009000f3300585e0012001a4a00323f00150010ed003192000a00160c003290000f00115b0031f400180015ab003202000d001221003204001a0016020032a900070015bb00321e000500125e0032480002001aec00333300160016e90032ea000d0016e00033b6000d0029e60016ab0018002a170012d800170026da00130d000f002acf0017b800090027000013d100130026ef0017f60013002a630017f4001b0027080013bb00130027010018260014002db700235e0005002ac4001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q559 : Good s t559 := shift hs t559 34360786976 0xdd100587b0010000e600057d7000a000e920057fa001800125200583a0017000f3300585e000a000ee200349f0007001a4a00323f00120014910031ac001d0010e50031a800030010ed00319200120014c50031cd000900114c0031ba00120015c40031a600180015f30031a5000d001a880031db00190016780031f9000200160c003290001e00115b0031f4000f0015ab003202001600122100320400100016020032a900030015bb00321e000d00125e0032480018001aec00333300080016e90032ea000d0016e00033b6001d0029e60016ab0006002a1400127c00030026dc0012fc0006002a170012d800120026da00130d0017002dc4001a5b0009002aa90015e2001b002ac7001a8900020027000013d100020026ef0017f6000b002a630017f400010027080013bb0003002701001826000b002db700235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q560 : Good s t560 := shift hs t560 34360787969 0xf050074e500030011e00057d7000e00125e00583a001900160d00585e0013002ac60031a5001a002285003202001a00271d0032040015002708003333001a0027010032ea0001002a980033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q561 : Good s t561 := shift hs t561 34360788000 0xe920074e5000300115b0057d7000e0015bb00583a001900125e00585e0013002a6f0031a5001a00261e003202001a0022850032040015002a63003333001a0027080032ea00010027010033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q562 : Good s t562 := shift hs t562 34360787968 0xfbb0074e50008000e060057d7000500117b0057fa001c000e9200583a0009000f0500585e00120015c500323f00150014e6003192000a0015b8003290000f0015c90031f4001800115b003202000d0011e0003204001a001aba0032a9000700160200321e000500165300324800020015bb003333001600125e0032ea000d00160d0033b6000d002a5e0016ab0018002a6f0012d80017002ac600130d000f00261e0017b800090022850013d1001300271d0017f60013002a760017f4001b0027120013bb0013002aaa0018260014002a6300235e0005002708001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q563 : Good s t563 := shift hs t563 34360787968 0xd9100587b0010000e060057d7000a00117b0057fa0018000e9200583a0017000f0500585e000a000c4900349f00070015c500323f00120015030031ac001d0010a20031a800030014e600319200120010ed0031cd00090011210031ba00120015840031a60018001a6f0031a5000d0015f30031db001900160f0031f900020015b8003290001e0015c90031f4000f00115b00320200160011e00032040010001aba0032a9000300160200321e000d00165300324800180015bb003333000800125e0032ea000d00160d0033b6001d002a5e0016ab000600261c00127c00030026e70012fc0006002a6f0012d80012002ac600130d0017002a17001a5b00090026da0015e2001b002a88001a8900020022850013d1000200271d0017f6000b002a760017f400010027120013bb0003002aaa001826000b002a6300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q564 : Good s t564 := shift hs t564 34360788992 0x117b0074e500030015c90057d7000e00160200583a001900165300585e0013002d810031a5001a0026ad003202001a0026ff0032040015002a76003333001a0027120032ea0001002aaa0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q565 : Good s t565 := shift hs t565 34360787968 0xfbb0074e500020011b00057e4001c000e060057d7000400117b0057fa001b000e9200583a0016000f0500585e000d000c4900349f00150015c500323f000a0015030031ac000a0014e600319200150015840031a600180015f30031db000500160f0031f900020015b800329000130015c90031f4000900115b00320200180011e00032040011001aba0032a9001400160200321e0002001653003248000c0015bb003333000600125e0032ea000b00160d0033b6000b002a5e0016ab0007002d810016fc0018002a17001a5b001b0026da0015e20013002a88001a8900140026ad00139a00180026ff001397001100261e0017b8000e0022850013d1000b00271d0017f6000b002a760017f4001c0027120013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q566 : Good s t566 := Bundle.recover ready fiveMask_ok wiredM4R21S0 40 (by decide) t566 q139 (by decide +kernel) (by decide +kernel)
lemma q567 : Good s t567 := Bundle.recover ready fiveMask_ok wiredM4R21S0 45 (by decide) t567 p27 (by decide +kernel) (by decide +kernel)
lemma q568 : Good s t568 := shift hs t568 34360819713 0xebf0074e500030016420057d7000e00122100583a001900161700585e00130026e70031a5001a0026db003202001a002a9d0032040015002700003333001a0026ef0032ea0001002a610033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q569 : Good s t569 := shift hs t569 34360819744 0xe600074e5000300160c0057d7000e0015ab00583a001900122100585e001300261c0031a5001a002a4c003202001a0026db0032040015002acf003333001a0027000032ea00010026ef0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q570 : Good s t570 := shift hs t570 34360819712 0xf3b0074e5000800116c0057d70005000e060057fa001c000e6000583a0009000ebf00585e00120015af00323f00150010a2003192000a001a70003290000f0015b80031f4001800160c003202000d001642003204001a0015c90032a9000700115b00321e00050011e000324800020015ab00333300160012210032ea000d0016170033b6000d002d940016ab001800261c0012d800170026e700130d000f002a4c0017b800090026db0013d10013002a9d0017f6001300261e0017f4001b0022850013bb001300271d0018260014002acf00235e0005002700001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q571 : Good s t571 := shift hs t571 34360819712 0xdf700587b001000116c0057d7000a000e060057fa0018000e6000583a0017000ebf00585e000a000c3000349f00070015af00323f00120014840031ac001d0014b00031a800030010a200319200120010e50031cd00090010ec0031ba0012001a340031a600180015840031a5000d0015c40031db00190016150031f90002001a70003290001e0015b80031f4000f00160c003202001600164200320400100015c90032a9000300115b00321e000d0011e000324800180015ab00333300080012210032ea000d0016170033b6001d002d940016ab0006002a2100127c0003002a7c0012fc000600261c0012d800120026e700130d0017002a14001a5b00090026dc0015e2001b002a46001a8900020026db0013d10002002a9d0017f6000b00261e0017f400010022850013bb000300271d001826000b002acf00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q572 : Good s t572 := shift hs t572 34360820736 0xe060074e500030015b80057d7000e00115b00583a00190011e000585e0013002a560031a5001a002687003202001a0026e2003204001500261e003333001a0022850032ea000100271d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q573 : Good s t573 := shift hs t573 34360819712 0xf3b0074e500020011780057e4001c00116c0057d70004000e060057fa001b000e6000583a0016000ebf00585e000d000c3000349f00150015af00323f000a0014840031ac000a0010a20031920015001a340031a600180015c40031db00050016150031f90002001a7000329000130015b80031f4000900160c003202001800164200320400110015c90032a9001400115b00321e00020011e0003248000c0015ab00333300060012210032ea000b0016170033b6000b002d940016ab0007002a560016fc0018002a14001a5b001b0026dc0015e20013002a46001a89001400268700139a00180026e20013970011002a4c0017b8000e0026db0013d1000b002a9d0017f6000b00261e0017f4001c0022850013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q574 : Good s t574 := Bundle.recover ready fiveMask_ok wiredM4R21S0 50 (by decide) t574 q147 (by decide +kernel) (by decide +kernel)
lemma q575 : Good s t575 := Bundle.recover ready fiveMask_ok wiredM4R21S0 55 (by decide) t575 p28 (by decide +kernel) (by decide +kernel)
lemma q576 : Good s t576 := shift hs t576 34360852480 0x116c0074e50003001a700057d7000e00160c00583a001900164200585e0013002a5f0031a5001a002aa5003202001a002ac10032040015002a4c003333001a0026db0032ea0001002a9d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q577 : Good s t577 := Bundle.recover ready fiveMask_ok wiredM4R21S1 0 (by decide) t577 q150 (by decide +kernel) (by decide +kernel)
lemma q578 : Good s t578 := Bundle.recover ready fiveMask_ok wiredM4R21S1 5 (by decide) t578 q151 (by decide +kernel) (by decide +kernel)
lemma q579 : Good s t579 := Bundle.recover ready fiveMask_ok wiredM4R21S1 10 (by decide) t579 q152 (by decide +kernel) (by decide +kernel)
lemma q580 : Good s t580 := Bundle.recover ready fiveMask_ok wiredM4R21S1 15 (by decide) t580 p29 (by decide +kernel) (by decide +kernel)
lemma q581 : Good s t581 := shift hs t581 34361835521 0x125c0074e500030016150057d7000e00167800583a0019001aa900585e0013002aca0031a5001a0026dc003202001a002a460032040015002aa9003333001a002ac70032ea0001002dbd0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q582 : Good s t582 := shift hs t582 34361835552 0x121a0074e500030015c40057d7000e001a8800583a001900167800585e0013002a670031a5001a002a14003202001a0026dc0032040015002dc4003333001a002aa90032ea0001002ac70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q583 : Good s t583 := shift hs t583 34361835520 0x13080074e500080011780057d700050011b00057fa001c00121a00583a000900125c00585e0012001ae700323f0015001503003192000a001a34003290000f0015840031f400180015c4003202000d001615003204001a001a6f0032a900070015f300321e000500160f0032480002001a8800333300160016780032ea000d001aa90033b6000d002e390016ab0018002a670012d80017002aca00130d000f002a140017b800090026dc0013d10013002a460017f60013002a170017f4001b0026da0013bb0013002a880018260014002dc400235e0005002aa9001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q584 : Good s t584 := shift hs t584 34361835520 0x10d100587b00100011780057d7000a0011b00057fa001800121a00583a001700125c00585e000a000ebd00349f0007001ae700323f001200196b0031ac001d0014840031a8000300150300319200120014910031cd00090015160031ba0012001a6e0031a60018001a710031a5000d001af80031db0019001b260031f90002001a34003290001e0015840031f4000f0015c400320200160016150032040010001a6f0032a900030015f300321e000d00160f0032480018001a8800333300080016780032ea000d001aa90033b6001d002e390016ab00060029e600127c0003002ace0012fc0006002a670012d80012002aca00130d0017002d9b001a5b0009002abe0015e2001b002db1001a8900020026dc0013d10002002a460017f6000b002a170017f400010026da0013bb0003002a88001826000b002dc400235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q585 : Good s t585 := shift hs t585 34361836544 0x11b00074e500030015840057d7000e0015f300583a001900160f00585e0013002dab0031a5001a00261c003202001a0026e70032040015002a17003333001a0026da0032ea0001002a880033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q586 : Good s t586 := shift hs t586 34361835520 0x13080074e500020016760057e4001c0011780057d700040011b00057fa001b00121a00583a001600125c00585e000d000ebd00349f0015001ae700323f000a00196b0031ac000a0015030031920015001a6e0031a60018001af80031db0005001b260031f90002001a3400329000130015840031f400090015c400320200180016150032040011001a6f0032a900140015f300321e000200160f003248000c001a8800333300060016780032ea000b001aa90033b6000b002e390016ab0007002dab0016fc0018002d9b001a5b001b002abe0015e20013002db1001a89001400261c00139a00180026e70013970011002a140017b8000e0026dc0013d1000b002a460017f6000b002a170017f4001c0026da0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q587 : Good s t587 := Bundle.recover ready fiveMask_ok wiredM4R21S1 20 (by decide) t587 p30 (by decide +kernel) (by decide +kernel)
lemma q588 : Good s t588 := Bundle.recover ready fiveMask_ok wiredM4R21S1 25 (by decide) t588 p31 (by decide +kernel) (by decide +kernel)
lemma q589 : Good s t589 := Bundle.recover ready fiveMask_ok wiredM4R21S1 30 (by decide) t589 p32 (by decide +kernel) (by decide +kernel)
lemma q590 : Good s t590 := shift hs t590 34361868288 0x11780074e50003001a340057d7000e0015c400583a001900161500585e0013002a5e0031a5001a002a21003202001a002a7c0032040015002a14003333001a0026dc0032ea0001002a460033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q591 : Good s t591 := Bundle.recover ready fiveMask_ok wiredM4R21S1 35 (by decide) t591 p34 (by decide +kernel) (by decide +kernel)
lemma q592 : Good s t592 := Bundle.recover ready fiveMask_ok wiredM4R21S1 40 (by decide) t592 p35 (by decide +kernel) (by decide +kernel)
lemma q593 : Good s t593 := Bundle.recover ready fiveMask_ok wiredM4R21S1 45 (by decide) t593 p36 (by decide +kernel) (by decide +kernel)
lemma q594 : Good s t594 := Bundle.recover ready fiveMask_ok wiredM4R21S1 50 (by decide) t594 p37 (by decide +kernel) (by decide +kernel)
lemma p99 : Good s v99 := Short.verify (d:=stride) hs stream_ok v99 [(0x1416003c0900000037c058182822068000167202b2d4b8faa4eda2c1c0007000000000000000000,packedGroup3), (0xd8003800000000000000000000000000000000000000000002807801a,group4), (0xea73c077254516c6f5d92be8b85cd2ab0c100906861d6bcf95000000101000000000000000000020,group5), (0x500003800700005f8000015c680101aadb7adc3ea507dc99edba984694418aad2bdf9a18e8,group6), (0x1ccc3c381785a5eed243c0bd294000000000000000000000004000c8016044004000e0000000000,group7), (0xdc01dd3d53f46054e5e424c057e5f1194c1ae35c9c346cf19793b1477104f34c32748e92d7846882,group8), (0xcf4c396aa976a7bf6c9da396e9f26d33f1c3f0e002c0070380302ce000000000c001c00590000019,group9)] (Packet.join (Packet.join (Packet.add 27 q541 (Packet.add 29 q542 (Packet.add 3 q543 (Packet.add 7 q544 (Packet.add 10 q545 (Packet.add 10 q546 (Packet.add 15 q547 (Packet.add 3 q548 (Packet.add 12 q549 (Packet.add 22 q550 (Packet.add 9 q551 (Packet.add 15 q552 (Packet.add 5 q553 (Packet.add 7 q554 (Packet.add 14 q555 (Packet.add 13 q556 (partial_zero s))))))))))))))))) (Packet.add 3 q557 (Packet.add 2 q558 (Packet.add 22 q559 (Packet.add 22 q560 (Packet.add 24 q561 (Packet.add 5 q562 (Packet.add 27 q563 (Packet.add 18 q564 (Packet.add 11 q565 (Packet.add 1 q566 (Packet.add 14 q567 (Packet.add 22 q568 (Packet.add 3 q569 (Packet.add 16 q570 (Packet.add 16 q571 (Packet.add 21 q572 (partial_zero s)))))))))))))))))) (Packet.join (Packet.add 13 q573 (Packet.add 4 q574 (Packet.add 15 q575 (Packet.add 22 q576 (Packet.add 2 q577 (Packet.add 25 q578 (Packet.add 10 q579 (Packet.add 26 q580 (Packet.add 22 q581 (Packet.add 22 q582 (Packet.add 12 q583 (Packet.add 28 q584 (Packet.add 18 q585 (Packet.add 15 q586 (Packet.add 9 q587 (Packet.add 13 q588 (partial_zero s))))))))))))))))) (Packet.add 16 q589 (Packet.add 23 q590 (Packet.add 14 q591 (Packet.add 4 q592 (Packet.add 18 q593 (Packet.add 28 q594 (partial_zero s))))))))) (by decide +kernel)
lemma q595 : Good s t595 := Bundle.recover ready fiveMask_ok wiredM4R6S0 15 (by decide) t595 p97 (by decide +kernel) (by decide +kernel)
lemma q596 : Good s t596 := Bundle.recover ready fiveMask_ok wiredM4R21S1 55 (by decide) t596 p33 (by decide +kernel) (by decide +kernel)
lemma q597 : Good s t597 := shift hs t597 34359738368 0x5adb0074e500030032050057d7000e00323f00583a001900326e00585e0013000fbb0031a5001a000f99003202001a000fe5003204001500145b003333001a00111d0032ea00010014bf0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q598 : Good s t598 := shift hs t598 34360786944 0x32060074e50003000f3b0057d7000e000fab00583a0019000fa100585e00130011b00031a5001a000e60003202001a000ebf0032040015001252003333001a000f330032ea00010011fa0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q599 : Good s t599 := shift hs t599 34361835520 0x13080074e500030011780057d7000e00121a00583a001900125c00585e0013001a710031a5001a0015c4003202001a0016150032040015001a88003333001a0016780032ea0001001aa90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q600 : Good s t600 := shift hs t600 34362884096 0x16760074e50003001a6e0057d7000e001af800583a0019001b2600585e0013002e670031a5001a0029e6003202001a002ace0032040015002d9b003333001a002abe0032ea0001002db10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p100 : Good s v100 := Short.verify (d:=stride) hs stream_ok v100 [(0xc1c803208ec1a06aee040090019d28000a70e838ea30395b0daeeb840002000000000000000000,packedGroup3), (0x140000e000000a000000000028000024000003002e003400000a068800,group4), (0x82fc80f7d6a0a1209db20cd887c7b76f84e3a2935c4dda89310000000c0d00000000000000000020,group5), (0x58000440030000b380000006a00106814d9570cdc8680e87c879182b220e1f46d9dbc8b4af,group6), (0x66d0c8e927283c05b65b43b9bd4000000000000000000000000640038017044005800c0000000000,group7), (0xb01b57ae90653758804c03b2ecfac0aca44e2786ba7ad1bb2c267330a0e4cb334cf91f614e61b35,group8), (0x13e90a4f5a32c93cc596629549b4a95a2a7979a007800401409036c0000000009002e0004c000002,group9)] (Packet.join (Packet.join (Packet.add 11 q595 (Packet.add 14 q541 (Packet.add 30 q542 (Packet.add 25 q543 (Packet.add 10 q544 (Packet.add 30 q545 (Packet.add 15 q546 (Packet.add 12 q547 (Packet.add 7 q548 (Packet.add 20 q549 (Packet.add 16 q550 (Packet.add 12 q551 (Packet.add 15 q552 (Packet.add 23 q553 (Packet.add 1 q554 (Packet.add 12 q555 (partial_zero s))))))))))))))))) (Packet.add 15 q556 (Packet.add 10 q558 (Packet.add 10 q559 (Packet.add 30 q560 (Packet.add 16 q561 (Packet.add 16 q562 (Packet.add 9 q563 (Packet.add 24 q564 (Packet.add 27 q565 (Packet.add 1 q566 (Packet.add 30 q567 (Packet.add 10 q568 (Packet.add 10 q569 (Packet.add 2 q570 (Packet.add 10 q571 (Packet.add 26 q572 (partial_zero s)))))))))))))))))) (Packet.join (Packet.add 25 q573 (Packet.add 16 q574 (Packet.add 3 q575 (Packet.add 19 q576 (Packet.add 1 q577 (Packet.add 16 q578 (Packet.add 27 q579 (Packet.add 2 q580 (Packet.add 9 q581 (Packet.add 29 q582 (Packet.add 24 q583 (Packet.add 10 q584 (Packet.add 6 q585 (Packet.add 14 q586 (Packet.add 15 q587 (Packet.add 24 q588 (partial_zero s))))))))))))))))) (Packet.add 12 q589 (Packet.add 29 q590 (Packet.add 3 q596 (Packet.add 19 q591 (Packet.add 22 q592 (Packet.add 18 q593 (Packet.add 26 q594 (Packet.add 26 p99 (Packet.add 23 q600 (partial_zero s)))))))))))) (by decide +kernel)
lemma q601 : Good s t601 := Bundle.recover ready fiveMask_ok wiredM4R3S0 15 (by decide) t601 p97 (by decide +kernel) (by decide +kernel)
lemma p101 : Good s v101 := Short.verify (d:=stride) hs stream_ok v101 [(0x3702407a40300f3200816d023330000b461118aa478b23120d9d480004400000000000000000,packedGroup3), (0xc00018000000000006800007800002a00001a0032004000000c05240d,group4), (0x6595b6f8aba55c93869a7833196c0a4a772f224dce2e96e206423a02c0400000000000000000200,group5), (0x5c00048006c800bf00000122d80056ca0f36ac5495237f9deb4d836c2122d4141303cc044f,group6), (0xc5c07738848dcf0814ab6bfc9104000000000000000000000000400d8017078006801d0000000000,group7), (0x6dc0a898c983841da0d3b896d9cdf359dd8b89b23a2fd90fa8f2bd15e933ec72f403bb0831b02567,group8), (0xe00cda574e028e20dfb12b44aa22db9bc136d02006800b80203806700000000140004001d6000004,group9)] (Packet.join (Packet.join (Packet.add 18 q601 (Packet.add 25 q595 (Packet.add 9 q541 (Packet.add 6 q542 (Packet.add 12 q543 (Packet.add 4 q544 (Packet.add 23 q545 (Packet.add 19 q546 (Packet.add 28 q547 (Packet.add 12 q548 (Packet.add 7 q549 (Packet.add 14 q550 (Packet.add 6 q551 (Packet.add 16 q552 (Packet.add 29 q553 (Packet.add 19 q554 (partial_zero s))))))))))))))))) (Packet.add 5 q555 (Packet.add 25 q556 (Packet.add 22 q557 (Packet.add 6 q558 (Packet.add 28 q559 (Packet.add 30 q560 (Packet.add 13 q561 (Packet.add 20 q562 (Packet.add 15 q563 (Packet.add 24 q564 (Packet.add 26 q566 (Packet.add 24 q567 (Packet.add 6 q568 (Packet.add 21 q569 (Packet.add 12 q570 (Packet.add 28 q571 (partial_zero s)))))))))))))))))) (Packet.join (Packet.add 5 q572 (Packet.add 13 q573 (Packet.add 29 q574 (Packet.add 3 q575 (Packet.add 20 q576 (Packet.add 29 q577 (Packet.add 24 q578 (Packet.add 25 q579 (Packet.add 4 q580 (Packet.add 24 q581 (Packet.add 26 q582 (Packet.add 24 q583 (Packet.add 6 q584 (Packet.add 7 q585 (Packet.add 18 q586 (Packet.add 30 q587 (partial_zero s))))))))))))))))) (Packet.add 6 q588 (Packet.add 27 q589 (Packet.add 26 q590 (Packet.add 23 q596 (Packet.add 15 q591 (Packet.add 26 q592 (Packet.add 11 q593 (Packet.add 14 q594 (Packet.add 7 p99 (Packet.add 11 q600 (Packet.add 16 p100 (partial_zero s)))))))))))))) (by decide +kernel)
def cells10 : List ℕ := [rawCell640, rawCell641, rawCell642, rawCell643, rawCell644, rawCell645, rawCell646, rawCell647, rawCell648, rawCell649, rawCell650, rawCell651, rawCell652, rawCell653, rawCell654, rawCell655, rawCell656, rawCell657, rawCell658, rawCell659, rawCell660, rawCell661, rawCell662, rawCell663, rawCell664, rawCell665, rawCell666, rawCell667, rawCell668, rawCell669, rawCell670, rawCell671, rawCell672, rawCell673, rawCell674, rawCell675, rawCell676, rawCell677, rawCell678, rawCell679, rawCell680, rawCell681, rawCell682, rawCell683, rawCell684, rawCell685, rawCell686, rawCell687, rawCell688, rawCell689, rawCell690, rawCell691, rawCell692, rawCell693, rawCell694, rawCell695, rawCell696, rawCell697, rawCell698, rawCell699, rawCell700, rawCell701, rawCell702, rawCell703]
def group10 : Short.Bucket s stream stride := ⟨cells10,by decide +kernel,directPush (x:=rawCell640) (by decide +kernel) q541 (directPush (x:=rawCell641) (by decide +kernel) q542 (directPush (x:=rawCell642) (by decide +kernel) q543 (directPush (x:=rawCell643) (by decide +kernel) q544 (directPush (x:=rawCell644) (by decide +kernel) q545 (directPush (x:=rawCell645) (by decide +kernel) q546 (directPush (x:=rawCell646) (by decide +kernel) q547 (directPush (x:=rawCell647) (by decide +kernel) q548 (directPush (x:=rawCell648) (by decide +kernel) q549 (directPush (x:=rawCell649) (by decide +kernel) q550 (directPush (x:=rawCell650) (by decide +kernel) q551 (directPush (x:=rawCell651) (by decide +kernel) q552 (directPush (x:=rawCell652) (by decide +kernel) q553 (directPush (x:=rawCell653) (by decide +kernel) q554 (directPush (x:=rawCell654) (by decide +kernel) q555 (directPush (x:=rawCell655) (by decide +kernel) q556 (directPush (x:=rawCell656) (by decide +kernel) q557 (directPush (x:=rawCell657) (by decide +kernel) q558 (directPush (x:=rawCell658) (by decide +kernel) q559 (directPush (x:=rawCell659) (by decide +kernel) q560 (directPush (x:=rawCell660) (by decide +kernel) q561 (directPush (x:=rawCell661) (by decide +kernel) q562 (directPush (x:=rawCell662) (by decide +kernel) q563 (directPush (x:=rawCell663) (by decide +kernel) q564 (directPush (x:=rawCell664) (by decide +kernel) q565 (directPush (x:=rawCell665) (by decide +kernel) q566 (directPush (x:=rawCell666) (by decide +kernel) q567 (directPush (x:=rawCell667) (by decide +kernel) q568 (directPush (x:=rawCell668) (by decide +kernel) q569 (directPush (x:=rawCell669) (by decide +kernel) q570 (directPush (x:=rawCell670) (by decide +kernel) q571 (directPush (x:=rawCell671) (by decide +kernel) q572 (directPush (x:=rawCell672) (by decide +kernel) q573 (directPush (x:=rawCell673) (by decide +kernel) q574 (directPush (x:=rawCell674) (by decide +kernel) q575 (directPush (x:=rawCell675) (by decide +kernel) q576 (directPush (x:=rawCell676) (by decide +kernel) q577 (directPush (x:=rawCell677) (by decide +kernel) q578 (directPush (x:=rawCell678) (by decide +kernel) q579 (directPush (x:=rawCell679) (by decide +kernel) q580 (directPush (x:=rawCell680) (by decide +kernel) q581 (directPush (x:=rawCell681) (by decide +kernel) q582 (directPush (x:=rawCell682) (by decide +kernel) q583 (directPush (x:=rawCell683) (by decide +kernel) q584 (directPush (x:=rawCell684) (by decide +kernel) q585 (directPush (x:=rawCell685) (by decide +kernel) q586 (directPush (x:=rawCell686) (by decide +kernel) q587 (directPush (x:=rawCell687) (by decide +kernel) q588 (directPush (x:=rawCell688) (by decide +kernel) q589 (directPush (x:=rawCell689) (by decide +kernel) q590 (directPush (x:=rawCell690) (by decide +kernel) q591 (directPush (x:=rawCell691) (by decide +kernel) q592 (directPush (x:=rawCell692) (by decide +kernel) q593 (directPush (x:=rawCell693) (by decide +kernel) q594 (directPush (x:=rawCell694) (by decide +kernel) p99 (directPush (x:=rawCell695) (by decide +kernel) q595 (directPush (x:=rawCell696) (by decide +kernel) q596 (directPush (x:=rawCell697) (by decide +kernel) q597 (directPush (x:=rawCell698) (by decide +kernel) q598 (directPush (x:=rawCell699) (by decide +kernel) q599 (directPush (x:=rawCell700) (by decide +kernel) q600 (directPush (x:=rawCell701) (by decide +kernel) p100 (directPush (x:=rawCell702) (by decide +kernel) q601 (directPush (x:=rawCell703) (by decide +kernel) p101 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q602 : Good s t602 := Bundle.recover ready fiveMask_ok wiredM4R0S0 10 (by decide) t602 p97 (by decide +kernel) (by decide +kernel)
lemma p102 : Good s v102 := Short.verify (d:=stride) hs stream_ok v102 [(0xc05102405340e06ca403803281e548000d5db8532c0169b3d504fd200002000000000000000000,packedGroup3), (0x600034000000000000000001f40881c0000040026000000000601e00e,group4), (0xe587dafad4f2ef35f3470d18053c500d4cc07a80f1dee4eb0ec91db0000000000000000000000000,group5), (0x680002c004a4607a0000022bb80177751738bd86675b53cc56ccba8550661ec1c35320d926,group6), (0x6325d3e577364b783f6ac68d96e0000000000000000000000001c008800203c002000a0000000000,group7), (0xd3c16055618eaf9e75dbe6d6a76f351518dedb651302543a134855052d36ba9ac1cabd2c62b1d08c,group8), (0x76e9630394748c2aeba6c14f07a63650830008000000060380c81f2000000001c00020049e00001c,group9), (0x780930001b054850f40de4d2d7059799a02ba89e95669c2832b1a178568fac73da57a0da8bad8caf,group10)] (Packet.add 14 q602 (partial_zero s)) (by decide +kernel)
lemma q603 : Good s t603 := Bundle.recover ready fiveMask_ok wiredM4R3S0 20 (by decide) t603 p59 (by decide +kernel) (by decide +kernel)
lemma p103 : Good s v103 := Short.verify (d:=stride) hs stream_ok v103 [(0x7813d02002780f0089b0000ad00a2480003ed66cb63911ac341b0c6140001c00000000000000000,packedGroup3), (0x6381e48258681403f53206ec00010005800000000022003520302200001c0010001000001607c01a,group4), (0xc0bb0b59cdb2bb3ce5ca12404351aa3be149b3cec49386b6ddc35ec1b41a0800076814780c7044ba,group5), (0x5b3a0cef800680064800634000001d98153161a1170c5f6faaf005a1542a1ab61373709d80e7a6ba,group6), (0xb74521f6cd119a58eccecf4797a4001b93e082db500746b120704004701a00000b800da8bcaee6cf,group7), (0xb541992b52ac6e1417cdf1f4af61aca3d5eb914fb538c585bd65c91741acdf26cdba7db608b92f63,group8), (0x78a01ea3908460e05a33f65220a34ecf576dc24091400002faa9e570400500014000200222000016,group9), (0x6020c00004883418f2307b0f4eccfd89b8636a09be44e74a63042c2422c00401eda556aa111c0c94,group10)] (Packet.add 13 q603 (Packet.add 13 p102 (partial_zero s))) (by decide +kernel)
lemma q604 : Good s t604 := Bundle.recover ready fiveMask_ok wiredM4R0S0 15 (by decide) t604 p59 (by decide +kernel) (by decide +kernel)
lemma q605 : Good s t605 := Bundle.recover ready fiveMask_ok wiredM4R3S0 25 (by decide) t605 p26 (by decide +kernel) (by decide +kernel)
lemma p104 : Good s v104 := Short.verify (d:=stride) hs stream_ok v104 [(0x11d01801e8150191c0301290336180005f16cac68aa26e67b8c48a00002400000000000000000,packedGroup3), (0x9f8d9496c3801006f248031c0000000140000000001000642090160000040006006400001c09e401,group4), (0x85eb63be98bcae524807503b23a2f6989344c1cbab6bd4b35cf659718809300005a34a4518a04bcb,group5), (0xe34e0a966006800363408d4000039d4023a45ce9a54911b46b03208eb38402f0d4250b6e03945a51,group6), (0xb271ac4abd6a814791e3b2c69940002b7b2a71f78930e21c70b4c00c54020694088414a8a9d32449,group7), (0x7c4193ad9343deba8e062e36f67a3b4e5efa538e66c0bade036af8878770bb9c7ad282dc04e9896d,group8), (0xcb4c53a6d579557b2114346f967b53b666795e607e000a020ab311600c0f0000300280059000000b,group9), (0x402520001383dcf1344727af7f0e27209bd813d884967f701b14d9d92f3ce3130c9abc69a26a8136,group10)] (Packet.add 30 q604 (Packet.add 1 q605 (Packet.add 2 p102 (Packet.add 17 p103 (partial_zero s))))) (by decide +kernel)
lemma q606 : Good s t606 := Bundle.recover ready fiveMask_ok wiredM4R6S0 20 (by decide) t606 p58 (by decide +kernel) (by decide +kernel)
lemma q607 : Good s t607 := Bundle.recover ready fiveMask_ok wiredM4R9S0 30 (by decide) t607 p57 (by decide +kernel) (by decide +kernel)
lemma q608 : Good s t608 := Bundle.recover ready fiveMask_ok wiredM4R9S0 35 (by decide) t608 q124 (by decide +kernel) (by decide +kernel)
lemma p105 : Good s v105 := Short.verify (d:=stride) hs stream_ok v105 [(0x60,packedGroup2), (0x280c9fc603c000000000000000000000000000000000000000000000000000000000,group4), (0x38000a001af2a86a779e03000,group5), (0xf0da0180200000000000000000000000320000000000000000000000000000000000000000000000,group6), (0x2d57ba5dc2af80000000c000001800001e007800a9110ef510,group7), (0xd000000018004000107bd4400000000000000000,group9)] (Packet.add 14 q606 (Packet.add 17 q607 (Packet.add 13 q608 (partial_zero s)))) (by decide +kernel)
lemma q609 : Good s t609 := Bundle.recover ready fiveMask_ok wiredM4R3S0 30 (by decide) t609 p58 (by decide +kernel) (by decide +kernel)
lemma q610 : Good s t610 := Bundle.recover ready fiveMask_ok wiredM4R6S0 25 (by decide) t610 q125 (by decide +kernel) (by decide +kernel)
lemma q611 : Good s t611 := Bundle.recover ready fiveMask_ok wiredM4R6S0 30 (by decide) t611 q126 (by decide +kernel) (by decide +kernel)
lemma p106 : Good s v106 := Short.verify (d:=stride) hs stream_ok v106 [(0x6c15883c069813032580540cb827970000a3927dda669a8d3058801b40001800000000000000000,packedGroup3), (0x4b0f58db2f883207d47600840000c00640000000000e0029a058220000050030005800000e0da40e,group4), (0x4fafdc8d5ab3969e509a219a1ce2bc364eb93e7b82efd2c8625ec8eb700748000e131a48d090377b,group5), (0x2b00524a00140025c00a5c0000161c01dd4e179e28c306794a69f66ec558dd582d12655d459368f,group6), (0x7432abee7e248790318b40a1045800385be10087702cc38b20b78009e01001400754031789b4fa61,group7), (0x6a405d2d5aacef671efe90d8c9d618de9e248521a3716ea9e01a5019ab39d2c264dfc47b540c5a02,group8), (0xd8257f71f029386c572af286bd9585a9282ed240bec00600439f9f40481b00018001000360000013,group9), (0xd834c0000b3e404dd96016e88663a8d89e79b15b3a27d3d28456b41269998245021dc9f70a16ad71,group10)] (Packet.add 22 q609 (Packet.add 9 q610 (Packet.add 8 q611 (Packet.add 30 q608 (Packet.add 27 p102 (Packet.add 24 p103 (Packet.add 8 p104 (partial_zero s)))))))) (by decide +kernel)
lemma q612 : Good s t612 := Bundle.recover ready fiveMask_ok wiredM4R0S0 20 (by decide) t612 p58 (by decide +kernel) (by decide +kernel)
lemma q613 : Good s t613 := Bundle.recover ready fiveMask_ok wiredM4R3S0 35 (by decide) t613 q126 (by decide +kernel) (by decide +kernel)
lemma q614 : Good s t614 := Bundle.recover ready fiveMask_ok wiredM4R9S0 40 (by decide) t614 q140 (by decide +kernel) (by decide +kernel)
lemma p107 : Good s v107 := Short.verify (d:=stride) hs stream_ok v107 [(0x220,packedGroup2), (0x30116034063c1e034bc0740ce82fbb000079911246f260f53d8bce8f00007400000000000000000,packedGroup3), (0x2c0986dbae400e00bb9704f40001800380000000002e004ec0682e00000c001a00400000280e8819,group4), (0x4fb107eeeee8b5c40f489f7ae57a10632400b866e41f1885ee700c12dc0888000e78afaa33b052a5,group5), (0xccb206f7c00640094a403ac00002b8e031a00e023631326336c18f434d6bf680dd8cc97c8559bca4,group6), (0x2dbab3802b006d2072d71c3a96ac0041892981cb5cca21e60e024000741005a4015012ed02f1d38e,group7), (0x680044e2216d683d5cef4d689112f08022348f01037965709cd6c68f0da7021da955192a13e540a0,group8), (0x7144a4457b8b39e140391378a65b8ff21097892072000c03090f7cb004070000300300017c000011,group9), (0xa03550000753999d4fcac6fc84afa3bb0304644c19e9ba5a395c346652bbda698830ef056a5b58d8,group10)] (Packet.add 21 q612 (Packet.add 10 q613 (Packet.add 26 q614 (Packet.add 27 q608 (Packet.add 17 p102 (Packet.add 10 p103 (Packet.add 28 p104 (Packet.add 12 p106 (partial_zero s))))))))) (by decide +kernel)
lemma q615 : Good s t615 := Bundle.recover ready fiveMask_ok wiredM4R6S0 35 (by decide) t615 p57 (by decide +kernel) (by decide +kernel)
lemma q616 : Good s t616 := Bundle.recover ready fiveMask_ok wiredM4R9S0 45 (by decide) t616 p56 (by decide +kernel) (by decide +kernel)
lemma q617 : Good s t617 := Bundle.recover ready fiveMask_ok wiredM4R15S0 0 (by decide) t617 p55 (by decide +kernel) (by decide +kernel)
lemma q618 : Good s t618 := Bundle.recover ready fiveMask_ok wiredM4R15S0 5 (by decide) t618 p56 (by decide +kernel) (by decide +kernel)
lemma q619 : Good s t619 := Bundle.recover ready fiveMask_ok wiredM4R15S0 10 (by decide) t619 p57 (by decide +kernel) (by decide +kernel)
lemma q620 : Good s t620 := Bundle.recover ready fiveMask_ok wiredM4R15S0 15 (by decide) t620 p58 (by decide +kernel) (by decide +kernel)
lemma q621 : Good s t621 := Bundle.recover ready fiveMask_ok wiredM4R15S0 20 (by decide) t621 p59 (by decide +kernel) (by decide +kernel)
lemma q622 : Good s t622 := Bundle.recover ready fiveMask_ok wiredM4R15S0 25 (by decide) t622 p60 (by decide +kernel) (by decide +kernel)
lemma q623 : Good s t623 := Bundle.recover ready fiveMask_ok wiredM4R15S0 30 (by decide) t623 p62 (by decide +kernel) (by decide +kernel)
lemma q624 : Good s t624 := Bundle.recover ready fiveMask_ok wiredM4R15S0 35 (by decide) t624 p64 (by decide +kernel) (by decide +kernel)
lemma q625 : Good s t625 := Bundle.recover ready fiveMask_ok wiredM4R15S0 40 (by decide) t625 p66 (by decide +kernel) (by decide +kernel)
lemma q626 : Good s t626 := Bundle.recover ready fiveMask_ok wiredM4R15S0 45 (by decide) t626 p84 (by decide +kernel) (by decide +kernel)
lemma q627 : Good s t627 := Bundle.recover ready fiveMask_ok wiredM4R15S0 50 (by decide) t627 p91 (by decide +kernel) (by decide +kernel)
lemma q628 : Good s t628 := Bundle.recover ready fiveMask_ok wiredM4R15S0 55 (by decide) t628 p97 (by decide +kernel) (by decide +kernel)
lemma p108 : Good s v108 := Short.verify (d:=stride) hs stream_ok v108 [(0x688cd28a00000000000000000000000000000000000000000000000000000000000000000000000,packedGroup1), (0x100,packedGroup2), (0x440e78280ee41e049a502812f018ab0000d1b8e26af519d409237e4640003800000000000000000,packedGroup3), (0x4fbb16178b781809735a00e20001200440000000002c003560c8260000140006005000000e026405,group4), (0xa980c9bdb14a17ddbbda32374408b8af48f99b6d22d31cd5492385b1c0138001042ae0a84f107715,group5), (0x11340801e00000000000000000000e50140056d4dc330da12ac4dc346e1e7446e035f606bd9bdcb7,group6), (0xe4e717214f63000000003800002c000012003000dbf6a993a5,group7), (0xa02c0180000000203c150308760400000000000000000,group9), (0xb800000000000000000000000000000000000000000000000000000000000000000000,group10)] (Packet.join (Packet.add 23 q615 (Packet.add 8 q616 (Packet.add 18 q614 (Packet.add 29 q611 (Packet.add 8 q607 (Packet.add 15 q608 (Packet.add 8 p105 (Packet.add 9 q617 (Packet.add 21 q618 (Packet.add 5 q619 (Packet.add 16 q620 (Packet.add 13 q621 (Packet.add 20 q622 (Packet.add 5 q623 (Packet.add 3 q624 (Packet.add 7 q625 (partial_zero s))))))))))))))))) (Packet.add 22 q626 (Packet.add 5 q627 (Packet.add 10 q628 (partial_zero s))))) (by decide +kernel)
lemma q629 : Good s t629 := Bundle.recover ready fiveMask_ok wiredM4R9S0 50 (by decide) t629 p55 (by decide +kernel) (by decide +kernel)
lemma q630 : Good s t630 := Bundle.recover ready fiveMask_ok wiredM4R6S0 40 (by decide) t630 q127 (by decide +kernel) (by decide +kernel)
lemma p109 : Good s v109 := Short.verify (d:=stride) hs stream_ok v109 [(0x1133b05600000000000000000000000000000000000000000000000000000000000000000000000,packedGroup1), (0x160,packedGroup2), (0x7403b81c053812054a001001402c9e0000a0e912552f9686075b6f0600006000000000000000000,packedGroup3), (0x1a49072e6008280f3ab3003c0003c00580000000002e002ca0181e000000001c004400003608b00c,group4), (0x358ef39a25884c6ef9b32779d12c5d6629b7664b099391ec80b3d696341c1801c1254b9cd4405d13,group5), (0x967c0e0e6001000300002680000132481be925695400aad52252f03cb846454099c99b7e29651725,group6), (0x7a574f5d9642b2a0fb2edd5c765c00315978d2186b40000000d00008181c0500071411662d722fda,group7), (0x70405562ed0fa7c5e79373c0b6290cf5939c0fc17d4f5dd0b999272d36bc59bdd5ed94978a0ca648,group8), (0x32a6a149ea786ba3c0bd05bb7b0589d11d4c5cc021c0008279e299800325804020016007b2000009,group9), (0x800750000948161b9b77366dac005d6b8a104b7737391008db6e3b1aeb0975106306dcc8ad2e040f,group10)] (Packet.join (Packet.add 14 q629 (Packet.add 17 q630 (Packet.add 12 q615 (Packet.add 7 q614 (Packet.add 19 q611 (Packet.add 13 q607 (Packet.add 5 q608 (Packet.add 19 p105 (Packet.add 2 q617 (Packet.add 15 q618 (Packet.add 8 q619 (Packet.add 7 q620 (Packet.add 27 q621 (Packet.add 1 q622 (Packet.add 8 q623 (Packet.add 11 q624 (partial_zero s))))))))))))))))) (Packet.add 5 q625 (Packet.add 29 q626 (Packet.add 8 q627 (Packet.add 16 q628 (Packet.add 17 p108 (Packet.add 4 p102 (Packet.add 28 p103 (Packet.add 14 p104 (Packet.add 6 p106 (Packet.add 20 p107 (partial_zero s)))))))))))) (by decide +kernel)
lemma q631 : Good s t631 := Bundle.recover ready fiveMask_ok wiredM4R3S0 40 (by decide) t631 p57 (by decide +kernel) (by decide +kernel)
lemma q632 : Good s t632 := Bundle.recover ready fiveMask_ok wiredM4R6S0 45 (by decide) t632 q148 (by decide +kernel) (by decide +kernel)
lemma q633 : Good s t633 := shift hs t633 1099511627779 0x14800074e5000300158a0057d7000e00170300583a0019001c4d00585e00130024520031a5001a0024f4003202001a00288b00320400150029b7003333001a0029a30032ea0001002da90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q634 : Good s t634 := shift hs t634 1099511627810 0xff30074e5000300123d0057d7000e00172100583a001900170300585e00130020390031a5001a0024fa003202001a0024f400320400150029cb003333001a0029b70032ea00010029a30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q635 : Good s t635 := shift hs t635 1099511627841 0x102d0074e500030011c30057d7000e00174600583a001900172100585e00130020070031a5001a00253f003202001a0024fa00320400150029c1003333001a0029cb0032ea00010029b70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q636 : Good s t636 := shift hs t636 1099511627872 0x13ab0074e500030015b20057d7000e001b6200583a001900174600585e00130024050031a5001a002866003202001a00253f0032040015002cdb003333001a0029c10032ea00010029cb0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q637 : Good s t637 := shift hs t637 1099511627840 0x11240074e50008000efc0057d70005000f180057fa001c0013ab00583a000900102d00585e00120012dd00323f001500104e003192000a00153b003290000f0011520031f400180015b2003202000d0011c3003204001a00159d0032a900070015bc00321e00050011c60032480002001b6200333300160017460032ea000d0017210033b6000d0023f40016ab00180024050012d8001700200700130d000f0028660017b8000900253f0013d100130024fa0017f600130028750017f4001b0025180013bb00130025470018260014002cdb00235e00050029c1001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q638 : Good s t638 := shift hs t638 1099511627840 0xe7c00587b0010000efc0057d7000a000f180057fa00180013ab00583a001700102d00585e000a00195400349f00070012dd00323f00120010620031ac001d0010770031a8000300104e00319200120014770031cd00090010da0031ba001200112d0031a600180011200031a5000d0015850031db00190011ee0031f9000200153b003290001e0011520031f4000f0015b200320200160011c3003204001000159d0032a900030015bc00321e000d0011c60032480018001b6200333300080017460032ea000d0017210033b6001d0023f40016ab000600242300127c0003001fe10012fc00060024050012d8001200200700130d001700283d001a5b00090024c50015e2001b002496001a89000200253f0013d100020024fa0017f6000b0028750017f400010025180013bb0003002547001826000b002cdb00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q639 : Good s t639 := shift hs t639 1099511628802 0xf000074e500030011410057d7000e0011ff00583a001900159f00585e00130024530031a5001a002051003202001a0024900032040015002547003333001a0025630032ea00010028850033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
