module
public import FirstSliceBulk019M00025
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
noncomputable def rawCell3861 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 978)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3537 : ℕ := Short.expand stream stride rawCell3861
noncomputable def rawCell3862 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 964)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3538 : ℕ := Short.expand stream stride rawCell3862
noncomputable def rawCell3863 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 969)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3539 : ℕ := Short.expand stream stride rawCell3863
noncomputable def rawCell3864 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 973)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3540 : ℕ := Short.expand stream stride rawCell3864
noncomputable def rawCell3865 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 978)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3541 : ℕ := Short.expand stream stride rawCell3865
noncomputable def rawCell3866 : ℕ := by
  run_tac
    let w := short (thin 10 0x24ca51a36a0e486432fd484df41ad1f235a7e96ab0a0d6a101a0923401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3542 : ℕ := Short.expand stream stride rawCell3866
noncomputable def rawCell3867 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2404)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3543 : ℕ := Short.expand stream stride rawCell3867
noncomputable def rawCell3868 : ℕ := by
  run_tac
    let w := short (thin 10 0x24ae51bf4a0e4264328da84de45ad42a35a8196aafa2d68f91a0bf4b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3544 : ℕ := Short.expand stream stride rawCell3868
noncomputable def rawCell3869 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xb000000000000000000000000000000000000000000000,22), (0x181d000800013854480b800010000220000000101800e00000000e29401,24), (0x1e7d07f6b28668d9d02b90a5013721f00130000000000c000e00173ed53202000503200001400000,25), (0xc5af62ea802d300000a2270ae6d6c000000000000000000ec2bd30742f182d0362b2c8f6741bd880,26), (0xa4649eed723b4c8d23574784d932c5a202f0,27), (0x500015000180020007000000000023c00160005cf0001be80000000000000,28), (0x98ee711b888c32500000000000000000000000000000000000000000000000000000000000000000,29), (0xae64cdc5b83ecfc926b45f56f24e563cfaa6380cabf184a50ae2f44a86ef9b9bd8be8f135e401f84,30), (0x7814ff20af43a07921cbb5f8e7c8fd,31), (0x800030340098000000000000c0000000000000000000000000000000024000000000000000000000,32), (0x1a09800200000000050024273fc0a8000d8280068000600b001a0300190000000000001e002400,33), (0x5400a82a0008000004a0000e03800e8000303400000e00400b8000a8360068007000ea0000900eb,34), (0x724002000000000f0011de4d4082a0003a0b80150300074c1d0000038000600000040300020c0010,35), (0x25ec056a0a001b156ebb7cf20d00fc703a050020,36), (0x1b4eacd2ad9eadacaeac2d520845802000000000000710000d46d2d0800000000000e0003a42941a,37), (0x732d8cd86b04d120000c6b40ff649e57ae7833cabb9299d9a88f16be10ddd9168a7838d39bba8c08,38), (0x207805f19819713b1c2b0989af17d6f51b1f001eda38c702bc2eab4bda250081ded620cc8aa6813c,39), (0xe4e37961b05c1fa7f458a6db15d3d1d10d51ae8cbcf5a586f6ddeb75f68817bcb51f16a1eb421f52,40), (0xdb94a0cb58d4087860e67d252cc45e35cb004fcf13ee8c661e2a3c1ea9e087234b0aae25976c53c4,41), (0x1c25208129d89aec001d28015a0b9bb220d714f863e6ff3216b378fd11fd51a4ddd63522b4eb911e,42), (0xabbc30bf9225b37a2fb1a83beca4f28db718f9dd00000001c0b5ce805f8c2af72ae007c021d465e4,43), (0x1df0eafc9d9ac03a0f30afd19e9b19e542ec6dad264f9608b17dba9e10d6d86c2a6,44), (0x1800000000000000000000000000000000000000000000000000000000000000000,57), (0xc00e002a20daa67a67ab7d8585003c00159000c097ba0c5eb10adf2a0000000000000000000,58), (0x5c940b323640000001786a376b03db847cf7056b5e35e89e72424fa2ecc040000000000000000000,59), (0x12f6c77aea099e7a25c002031404f41608026,60)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v324 : ℕ := Short.expand stream stride rawCell3869
noncomputable def rawCell3870 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2249)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3545 : ℕ := Short.expand stream stride rawCell3870
noncomputable def rawCell3871 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1421)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3546 : ℕ := Short.expand stream stride rawCell3871
noncomputable def rawCell3872 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 978)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3547 : ℕ := Short.expand stream stride rawCell3872
noncomputable def rawCell3873 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1345)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3548 : ℕ := Short.expand stream stride rawCell3873
noncomputable def rawCell3874 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1348)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3549 : ℕ := Short.expand stream stride rawCell3874
noncomputable def rawCell3875 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1209)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3550 : ℕ := Short.expand stream stride rawCell3875
noncomputable def rawCell3876 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1212)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3551 : ℕ := Short.expand stream stride rawCell3876
noncomputable def rawCell3877 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1363)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3552 : ℕ := Short.expand stream stride rawCell3877
noncomputable def rawCell3878 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1365)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3553 : ℕ := Short.expand stream stride rawCell3878
noncomputable def rawCell3879 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1370)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3554 : ℕ := Short.expand stream stride rawCell3879
noncomputable def rawCell3880 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1375)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3555 : ℕ := Short.expand stream stride rawCell3880
noncomputable def rawCell3881 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1389)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3556 : ℕ := Short.expand stream stride rawCell3881
noncomputable def rawCell3882 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1392)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3557 : ℕ := Short.expand stream stride rawCell3882
noncomputable def rawCell3883 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1402)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3558 : ℕ := Short.expand stream stride rawCell3883
noncomputable def rawCell3884 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1407)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3559 : ℕ := Short.expand stream stride rawCell3884
noncomputable def rawCell3885 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1434)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3560 : ℕ := Short.expand stream stride rawCell3885
noncomputable def rawCell3886 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x2000000000000000000000000000000000000000000000,22), (0xc0100380002a8394e038000100008a8000001403c00d0000000067d01d,24), (0x371b3d524b881b7214416425a3551200020000000000b001200178b91b105800080600000501000,25), (0xb0234a1599de9400009edf60c5c54000000000000000006760cbd4ea28d83ac100349a50d4d10c62,26), (0x14bb4d6a2ead9eb030c63d15d180b432cef75,27), (0x1a0024a0001a0004002c0000000000d3003a00010a00004e80000000000000,28), (0xd2f77c7879a1b3600000000000000000000000000000000000000000000000000000000000000000,29), (0xaad8f25ba1838753f76fd60968964323eaf24f7e029ab50545c1c1c7f4164f06a5ee1ccab02bcf56,30), (0x20342ba6b52cb26279a6784a5e5b0f,31), (0x9000703c00e8000000000000d000000000000000000000000000000001e000000000000000000000,32), (0x1601801600000000010017a0eea058000501c0054000201500060a80060000000000002e004c00,33), (0x4c00c8380048000005a0000c0400078000500800001e05400980008004001000e000be000010185,34), (0xb900098000000004800b649a2e014000280b800002000f4c160000038000d80000101500100d0005,35), (0xe199214573000e1159990c2601024519b4048020,36), (0x3cdf1de87b90820c9f1699360e86207800000000001a700018663a76000000000002e000214a300b,37), (0x85ebae9de2045dd0001c52d14d28c44b6a2800cbde2a579c3376f6812ad11a5cd8aaa899c4ce250c,38), (0x26440ee04eb31ae9b54f1a0ee73144c90c2c000c31a65d878c556e3a8752960016ab52e207338314,39), (0x277ad9fda49ca8df182d1ca7592ccb5d033e85ec0ee48326eab8e2278172c9fcda63c4ee16e10ba,40), (0xa90bbcc9a758e8e1a8c47ea5e508152b1cc75c51294e839ebb117c831ec362d19358097b12a05974,41), (0x7ed157000f1e1ca8000a03da16719ee03bd77af55b842cd7619e48e829e7b6219b3a378c73d1a61a,42), (0x8dde87ee770d89cd701041ca19ddd3d7257a13c60000000120b0fb30224f48b850b41ae013718c01,43), (0xb8a78380ef5a834082cf0c6e17f21f9bb247e6a45cc6971e20585d7ce8a9327573,44), (0x1600000000000000000000000000000000000000000000000000000000000000000,57), (0x583a005f40da920150d430333683840036f000e0b1f00ade0ea036740000000000000000000,58), (0x29280c1875b0000002692646fa006b435109863d5aed836e1bb229e0e340e8000000000000000000,59), (0x2188308db33d59a25bd92cf433af5a60033ce01700001340e281300255,60)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v325 : ℕ := Short.expand stream stride rawCell3886
noncomputable def rawCell3887 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2244)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3561 : ℕ := Short.expand stream stride rawCell3887
noncomputable def rawCell3888 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1418)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3562 : ℕ := Short.expand stream stride rawCell3888
noncomputable def rawCell3889 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x1a000000000000000000000000000000000000000000000,22), (0x1413003600014ebce008000020000354000000e00000c8000000061500e,24), (0x90b6c9fd9d48d82ce26b91cde2433d801c0000000000300090028b8709400000180400001d01000,25), (0x2c627cb04b5b40000149e8a12437400000000000000000618eeb2132c0201cfb39b8fc3201810428,26), (0x1145c20bc463792807aaf309cfd5e108f07d0,27), (0x9002c00001d002e00740000000002e800380060750001a480000000000000,28), (0x4a6de60aa6e40cd00000000000000000000000000000000000000000000000000000000000000000,29), (0x70ae7ad8117ac22ab6fef7af728738aac3c114b68ce7aef9a0949cc634fa1c16e27b8c8034fb27bc,30), (0xb011d0c125715390d0783567eee487,31), (0xb801202400a0000000000000d0000000000000000000000000000000012000000000000000000000,32), (0x1a060000000000000c001c50bee0d8000782e00600004411003a0d800e0000000000002e007400,33), (0xa838003800001b6000000300008000601c000018044007800078380074005801408000803c1,34), (0xa140048000000006800fb0bae5014000340e000b05c003c81300000000006000006017001c00001c,35), (0xeb64b0eaa1002758d6af944c08007bcdec0082e0,36), (0xc4ce21173befafb2dfb42bc6013fa0980000000000385000033679ad800000000001a00024405807,37), (0xf51e5a14fc00aa000013c3f8add2a5ae9027a99cca262414e4269154601a24f093e8bb31ce71ce66,38), (0x21c0ac753b85e745b7cf5279f21c820dc71001e499261e0e60f920882f1ca0163a03a5ee3d60130,39), (0x2f4f24c9f4a9845401478a5318bf141704ee9b42c78674404918d1a98430c24ce253b9e92d68a938,40), (0x6c586d2d9203614a4470958318b2351fae16f9377cad4c052344163a421056bb08c9d42f47b21b1a,41), (0x7ee7d381fd2a7c9de00e0dcdb6e444c847ed818a4ad91891bbd0aecbf7116a757ec6b455c865286d,42), (0xcb038d6cf9ec5e0e2a1be67c4430878d04fc1aad0000000060a7bda03a8190e2d098163015101171,43), (0xa283a10463280060c60779121e377303104cee5cdacd94cd4845ea334a6d67ccb9,44), (0x700000000000000000000000000000000000000000000000000000000000000000,57), (0xe006001800132991c62c235de783db003a5000207daa011b2eba24898000000000000000000,58), (0x8b9000587520000002699b2290823179930c3b0a2f5b79ed8db68745c0e068000000000000000000,59), (0xba325b976838f74c1278b8802ad207eb37228db203801a00640d9c10283ab,60)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v326 : ℕ := Short.expand stream stride rawCell3889
noncomputable def rawCell3890 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2239)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3563 : ℕ := Short.expand stream stride rawCell3890
noncomputable def rawCell3891 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1415)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3564 : ℕ := Short.expand stream stride rawCell3891
noncomputable def rawCell3892 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x1d000000000000000000000000000000000000000000000,22), (0x2c19000a0001f73b820e8000b8000610000000e0340050000000020ec0a,24), (0xedee8bfa517604da8dcc76c5a1f22b8801300000000008000f0029dae9a400000900200000c02c00,25), (0x488c3bd792d06c000076d5655b5220000000000000000025a6738f88c355bafcfcca5e96c099a51d,26), (0xb7fac94c531e36ae3a75759e0950aa54cb36,27), (0x1e002a400008003c00600000000000a700320008e700019b00000000000000,28), (0x71bcc4ec184631500000000000000000000000000000000000000000000000000000000000000000,29), (0xcb767de36f2d9c12ada19f2e5760c7d997f1d171b37261af804a32eb0cd3abb1c20e10070be5d97,30), (0x9006299927967d26f742d30948ac60,31), (0x80018070009000000000000120000000000000000000000000000000002000000000000000000000,32), (0x6070015000000000b0006a21400d0000783000300006010003007801a0000000000000c005400,33), (0x64004010005c00000a90000205c00d8000c80800001502000d8000b01c00000000017f0000a0144,34), (0x7ac00a8000000000800453e0c682c000040380090240011c0000000d80006000005c14000c0f0016,35), (0xda548195af001f96d07c7df20d81999ee40a80e0,36), (0xa8c678265d8955684c483454085b403800000000001480000635cbda800000000001a00005cf500c,37), (0x4b16684f6004a320001ecb6e7558fd8b24635fa150922ef1aabddbcc813dd5d949b65d1e1e601964,38), (0xf73a0ac9ccba8bc2a1c84cacb899d69beb56000e833b0defc613161bcd7093414be196c6724d034d,39), (0x407c4dd7428d5026e4294a50b45dd6d9f625c2b4af1d579025566ba54f22f132e54c312586b1fa1c,40), (0xaa163b1a321843216fa3b07a3a89c9d49dd86476a5e637f12242864e797d0e4d2e69f5265ab35cfd,41), (0x7d1d3003928dee78501366587a074ac1c532bfa07e89139aac9e6f5320ef1fb1ada5b83eb9bb6dfa,42), (0x6a3144d2d8803a71531261074759a31f462664e700000001807d4db02d87d95d5744142809577417,43), (0x2442a79be4f503804bb9c7c56dd7912739b6529067b31de00585605e3a96a3f537,44), (0xe00000000000000000000000000000000000000000000000000000000000000000,57), (0x981e0050e07dd6493a423b89e9018d000b0003607c9203628b6923eb0000000000000000000,58), (0x8f0035cf440000002fb9f9de781b5d53633081e27bbd796cf8ad9268b80e0000000000000000000,59), (0x6c80a0714f55e4c35d714166db00c71b71a88699264002841700bc00b014a8171,60)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v327 : ℕ := Short.expand stream stride rawCell3892
noncomputable def rawCell3893 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2234)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3565 : ℕ := Short.expand stream stride rawCell3893
noncomputable def rawCell3894 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1412)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3566 : ℕ := Short.expand stream stride rawCell3894
noncomputable def rawCell3895 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x1b000000000000000000000000000000000000000000000,22), (0x7014003c00037d46e20e8000c0000668000001b0680070000000194081a,24), (0xd1064a29a1727d331052dd668106443000200000000005001c0028f6c1d507800b80000001600400,25), (0xa91f772846b44c00020b25d74200a00000000000000000357e04bcd1c99c261fcd10b1a488cd36d1,26), (0x124ce3aaa7b835fa91aeb02b6412f29026324,27), (0x12000d800008002400700000000000790028000d6f00001380000000000000,28), (0x940f43f43952f9e00000000000000000000000000000000000000000000000000000000000000000,29), (0x1db662354a12b2f2b1c376bb63c79b12b0881556551b8f0bde2936a84d2ad22a55c4ad0e861f55b0,30), (0x401b61df19e316ddba6df375839907,31), (0xb001d01c0080000000000000e000000000000000000000000000000000c000000000000000000000,32), (0x200a000f0000000002000b38e40078000d03600300002401000206000300000000000036007400,33), (0x2000c002006c00003bb000160280070000903400000302400180008004001400d801390000c8097,34), (0xee800580000000028008a7838d0360000405001906c00690030000060000d800005c16003205001a,35), (0x32fbdab551002f6ab82e537208036d50720e81c0,36), (0xd9240a6b22915dee9d2c363408ca00100000000000329000111707c4000000000000800000ca9c10,37), (0xeb842a4f330710d0001df6254f685ced8b2568c4a42d82506e69f9bf743b02168a7838d231ec2ac1,38), (0x57a60c283b81eac65cc90a2f9742e7e232f5800ec06f9860a4c34621dd3c0f00c8fa12a7391d0042,39), (0x28d0611d223fa0a23c109e0515c0a035601cb820230f481e9594f7c0007b1c7d9a55b56af628aa31,40), (0x376ce7acb4f586eb336511b187a625c986f64f188dd2623f72cf833ea8755493b98608b0328d02ab,41), (0xab11718126c2d49648178eb6c78f4158f32362a8aee1d5db2bf0d3c7121660157b75b53a8a10e1ba,42), (0xad839d9b976cf85e158d497d1cd6cf8b8d0522810000000280b9d1b02307cbb589481d2833080129,43), (0x9beedb22ed748340443bd379e653988ef7ce5cd4d4dc68e437d96c404f341be8bd,44), (0x1700000000000000000000000000000000000000000000000000000000000000000,57), (0x6002080622f69e486edb56901cc001bd00000a75c0d37be6878f90000000000000000000,58), (0x670c02adbc08000001a4f3f0690121115e85801e2aa05c22cfc000000000e0000000000000000000,59), (0x41e1e029a030c9352218526458fceb0196da017a989adcb20ef41b04a60614067824a,60)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v328 : ℕ := Short.expand stream stride rawCell3895
noncomputable def rawCell3896 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2229)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3567 : ℕ := Short.expand stream stride rawCell3896
noncomputable def rawCell3897 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1410)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3568 : ℕ := Short.expand stream stride rawCell3897
noncomputable def rawCell3898 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x1c000000000000000000000000000000000000000000000,22), (0x2c0900340002bd2420038000e80008f4000000b07800080000001b0541e,24), (0x443764c26e6acd60e692e6549f0fa07000f0000000000a800f001ebb293c03400d00a00000804c00,25), (0x71de6de5fa6c040000eed99d51748000000000000000000edb2887a3a51211e9841ce471323a3653,26), (0xd6407403e959639ad4ebe5ac9b292a4567d6,27), (0x15002c70000f002000440000000000b2001e003af900007f00000000000000,28), (0x3f14633040a04f300000000000000000000000000000000000000000000000000000000000000000,29), (0x6edd97039b5b08e50bd8e30ee414ed58cc5784b90812c6c6447790672c49adb82a588cb72fc21537,30), (0x9a6e692a8e51a1d0abf6535b22b,31), (0x68018070006800000000000070000000000000000000000000000000012000000000000000000000,32), (0x360c8006000000000300358cf200a0000181e00400006c08000e0a00100000000000001c004000,33), (0x2800482e002800002850000002400b8000501400000106800280009832002400780176000080078,34), (0xadc005800000000c8008a7838d0140000e0f00020380001c1b00000500007000005c05001a08000f,35), (0x337505a9420017a60123bd8603010b0dc0078160,36), (0x1f74c62f768ed29c2192507801c240a0000000000004c0000cbab11b000000000002600010975c08,37), (0x7ab64e1b640788a00015595fa29db4da3c009a4189e7db25c6123a5a298b260cacd93e8f80a9cd5a,38), (0xad1c0166717971d5e5db5d74e125c8662dea000d68677ecfd0a733a183b31c414b140b5ba34e816c,39), (0xb774bb8b09b4acd9bad52ecf6c1ae82762a02c475b0ce2f9032f4785b396ea3cdeea057c09ab9306,40), (0x5c15e1ce64d8e9cec3dd70d6bf58384296b86c0375616306c53e31225e69dfa8a2cd0539095e380f,41), (0x63ddd000de5ae791d004469706a1b9df3627aa9729f1dd44f508a2beba7ee286decd93da0dd52a3d,42), (0xf13b70d1dd96e2e7b334ce14e90d2129ed27aef200000002a0002e4008c7d72485200c80088860ed,43), (0x6c4b1e4f3a2903c063df290c2d133534af5806c352ef790f6131160d51743a47c2,44), (0xc00000000000000000000000000000000000000000000000000000000000000000,57), (0x3022004a40082f1f0f8a8b948d01970013a002202e220f5c608896660000000000000000000,58), (0x88b600397870000002c461681e83137a4e99b9ed56fa91360f9ab364fa2088000000000000000000,59), (0x1d1df80e583a9062b0aa1b3ca28ebe992780977d917acb5c431c0e0c06065c083c1028335,60)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v329 : ℕ := Short.expand stream stride rawCell3898
noncomputable def rawCell3899 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2223)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3569 : ℕ := Short.expand stream stride rawCell3899
noncomputable def rawCell3900 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1434)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3570 : ℕ := Short.expand stream stride rawCell3900
noncomputable def rawCell3901 : ℕ := by
  run_tac
    let w := short (thin 10 0x1b34a182deae06cd7213bace61e0d284c1a50a82b4a90696c600d35401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3571 : ℕ := Short.expand stream stride rawCell3901
noncomputable def rawCell3902 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x3660700000000000000000000000000000000000000000000000000000000000000000000000000,58), (0xf0000000000000000000000000000000000000000000007a612a140e1c811eae412732cf4e2,59), (0x104d818002c00c801400000000000000000000800000000000000001a001800030009801d002a0,60)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v330 : ℕ := Short.expand stream stride rawCell3902
noncomputable def rawCell3903 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2219)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3572 : ℕ := Short.expand stream stride rawCell3903
noncomputable def rawCell3904 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1430)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3573 : ℕ := Short.expand stream stride rawCell3904
noncomputable def rawCell3905 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xdef3351dae65ac57db8373f20a000000000000000000000000000000000000000000000000000000,37), (0x7bbbaa816305c000000700000000000000000000000000000000000000000010a3dc6e52e068d64d,38), (0x936c0028377c4aecf2ca49f767baeeee88c2001c9c1311dca0254dadeb0f12c00783be2df2b30080,39), (0x661,40), (0xc10ee78000008719e400000000000000000000000000000000000000000000000000000000000000,42), (0x3c00060d0000950a44bc000d00042af6e,43), (0xe000000000000000000000000000000000000000000000000000,44), (0xe00000000000000000000000000000000000000000000000000000000000000000,57), (0xd69403808003b00076d349d5a2078bd801e002a20010002de0035253918d30000000000000000000,58), (0x40520981be5bb4510848545b59af072b057bbf2c30aa7c62b846475f2b60dc54f5debe2a4663d218,59), (0xf3c0060280014000800600000000000000000000700000000000000000c003800068008000e00000,60), (0x1,61)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v331 : ℕ := Short.expand stream stride rawCell3905
noncomputable def rawCell3906 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2214)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3574 : ℕ := Short.expand stream stride rawCell3906
noncomputable def rawCell3907 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1404)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3575 : ℕ := Short.expand stream stride rawCell3907
noncomputable def rawCell3908 : ℕ := by
  run_tac
    let w := short (thin 10 0x14ee51c95cae9589732652cde7d0d21321a46d42afa886921900bf5201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3576 : ℕ := Short.expand stream stride rawCell3908
noncomputable def rawCell3909 : ℕ := by
  run_tac
    let w := short (thin 10 0xb2ca1bb220e7da432fc284c61a0d3dc35a7c36aa4a706a089a08dfc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3577 : ℕ := Short.expand stream stride rawCell3909
noncomputable def rawCell3910 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x5000000000000000000000000000000000000000000000,22), (0x601800160002d89a460900006000090400000140240030000000084a010,24), (0x20d8631e2a54b5555f2bb2a64874e4400050000000000e000f002b289dee00c00e82200001600000,25), (0x9622fb09dc71060001bbd267e4bf0000000000000000006df6c2aa38fa6b01efb361f25c5688ec72,26), (0xdd6e5c390f6e428261cfa11f4926c7b4d575,27), (0x30008c0000e003c00580000000002d20024005a350001db00000000000000,28), (0x7482c8472cc472100000000000000000000000000000000000000000000000000000000000000000,29), (0x3c34c4001bba4fddd449b53026bce1422e7390c073e7ca4ad3e973e54fa27f66b5a345c2540bc83d,30), (0xb80c48e8907dc6c619698448c5f045,31), (0x4000306800d800000000000190000000000000000000000000000000034000000000000000000000,32), (0xc090018000000001e001d7ea82000000080e00200006419000a0e80110000000000000c001400,33), (0x800180600700000031000050740000000880600000307000c80001834006c00c801970000601e1,34), (0x3ec00580000000010008a7838d0360002809800707000d200800000a80002000004000000a008009,35), (0xdcee29d819000e54b8666bba03027462b00382e0,36), (0x15bb0525c3c12be427ce4dc00b35a060000000000027800002b3c0c98000000000028000285c940a,37), (0xc4e8704b7607a40000167ac0bcf7862691e5ca41190118f0c17c597279232d4f6c1744ca3a270cf5,38), (0x40760209822e8f02028c520abbfba0249fea801e757d63f2c1bc87b6c56fa18070c61781271c811c,39), (0x396a7a37a1b97d8889487acc29276348b2ba0ae395f19db98e692a5f5603f77cb0995d4eb56d5101,40), (0x7a32c521617b5f50a839006adccbb267b0bd954ae1c513e374cb5a0f74017606ac8c3cdce965d576,41), (0xbd277701f6c558c368123540d88a4e1528c7509b9e12b74209a89d5d217830f29dda536033a2bb3e,42), (0x80a5c28e15bc21093630acdb57044ff487764c8100000002600f729045cd56ad1ab805c81a36877e,43), (0x1210e22005a37814090e09bb3dc2b4f8c6e7a5b2011f19413927b727e7c7cbad48c,44), (0x400000000000000000000000000000000000000000000000000000000000000000,57), (0x381a005ea029ba21d97d35f4880093002f9001e0eea4005d4b0d54478000000000000000000,58), (0x404601ad3ba80000026b2547cd008359169728d738c0a2c0961db05d132048000000000000000000,59), (0x20260530e02d800a00d004ac2b06ae38659f2e2a102cae6ac57192e928e0b8c0d052a07bc18d0171,60), (0x80ba000,61)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v332 : ℕ := Short.expand stream stride rawCell3910
noncomputable def rawCell3911 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2210)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3578 : ℕ := Short.expand stream stride rawCell3911
noncomputable def rawCell3912 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1399)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3579 : ℕ := Short.expand stream stride rawCell3912
noncomputable def rawCell3913 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x12000000000000000000000000000000000000000000000,22), (0x280a002600008a72b0030000500007d4000000905c00280000000aaf018,24), (0x5b415162a8b56af5eeedd8b7ae3da0200040000000000980080027aeaacd00c00302e00000e00c00,25), (0x153c222788dda0000002c9fb6c170000000000000000005e0c351fe9a55e9f8c247b728a098e05c8,26), (0x1b151ee98dc820056ee8f9d74a800578aaed0,27), (0x1b001b40001900320028000000000324001c0018a100003e00000000000000,28), (0x3568e9933d1d67700000000000000000000000000000000000000000000000000000000000000000,29), (0x2d0de418b7997ba20cbeebb4ad342827200780ee9cb519598e654b73c258c85b11061565da0c2e5d,30), (0x701b97af7b4d06c08bdbec1560c5ee,31), (0x7001d02c0058000000000000e0000000000000000000000000000000038000000000000000000000,32), (0x2e0900080000000009001a7c116098000e80200600004404002807800b0000000000002c000000,33), (0x2c00f008002400002f40000c02800c0000d80a00001502000b00007836001000b00051800088299,34), (0x36800580000000088008a7838d0000002e09000900c009d00400000e8000e0000000110014040004,35), (0x7bab3d75c30011ead70ee4360c0178612a088160,36), (0x4f877a2eb96016c868c220ba01f5003000000000003cb000120146f48000000000016000127d0811,37), (0xe31feef95e05ed600012ae2e1e8235b042d88e278ee614bb25ead3ce79d8beb9a1d1703d2e776c54,38), (0xd35c0b486debd5e7c265e159c559bc548e14801dbb2f871431b702de437c3bc0318b49d771498168,39), (0x2d97287379070f3de5d8c82ca5681e685394f2bd04cca0e34029db92c96d9da809855d577d78732a,40), (0x9e79ba5b62d548ef10ee75ea24c1e39ba160d2485fb14434edc69e812239498061d6d83f0f23d103,41), (0x29a5ec82056138d13406aa3371b929777369d44610a1b702a2b8f2b31a70c3a0665829b9f937f514,42), (0xe32f2e710ff4b4fa77bec9105ec290ca3cb3331500000001c08e542000d8b904d4e815d01b8d4096,43), (0xf01981a6900a810040da2e9fda05477a9f903bd1e3419cf0d67729006bb0c0b768,44), (0xe00000000000000000000000000000000000000000000000000000000000000000,57), (0x103a0074402c71ed2110dc1e6e807a00355001803f00067a976834d70000000000000000000,58), (0xded208e431900000035ee3097382fc885e601c5d74bb0f682f1e3bc1aa00b8000000000000000000,59), (0x4038094f80dd810f0243060741ab1042b22ac5e75004789ae70998733620b000d01e008d008480c7,60), (0x1a2ade098000,61)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v333 : ℕ := Short.expand stream stride rawCell3913
noncomputable def rawCell3914 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2207)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3580 : ℕ := Short.expand stream stride rawCell3914
noncomputable def rawCell3915 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1407)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3581 : ℕ := Short.expand stream stride rawCell3915
noncomputable def rawCell3916 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xd6da26abd452f0f1634768f406000000000000000000000000000000000000000000000000000000,37), (0x8d6bdbc8b703c000001a000000000000000000000000000000000000000000354d1c04e72f45e49e,38), (0x36ce0049b886d465efd396d17bca1d05c1d08018f62be3b0d96ab9b48c7802c0063e94dc28c001a0,39), (0x28bd,40), (0x3c3db80000661ad2400000000000000000000000000000000000000000000000000000000000000,42), (0x220011900000d8875176000b80121ed48,43), (0x3a000000000000000000000000000000000000000000000000000,44), (0x1000000000000000000000000000000000000000000000000000000000000000000,57), (0xeb76010160017200193c0086418e8068017001980022000ca0017beacf8aa8000000000000000000,58), (0x959c03828a5a199f62c0ba47ef3c6c7b2717958c81ba865d60d468a679802a63b1e92a1bf4eaa880,59), (0xa5e0f0260050004001700000000000000000000c80000000000000002c005c0000c006800100000,60), (0xd900a0000018300,61)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v334 : ℕ := Short.expand stream stride rawCell3916
noncomputable def rawCell3917 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2203)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3582 : ℕ := Short.expand stream stride rawCell3917
noncomputable def rawCell3918 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1394)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3583 : ℕ := Short.expand stream stride rawCell3918
noncomputable def rawCell3919 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xd000000000000000000000000000000000000000000000,22), (0x3018000c00003a43e60b0000f00007dc000000a05c00180000001309009,24), (0x8242091ca53812618f225f2107e2e76001300000000003801b00396616a600c00700800001305800,25), (0x50942196c983440000ed2702ec138000000000000000000335ca1eccf4c046db180dce4dd677e420,26), (0x187a4c42c5b99cea676e5d4349b1c01795755,27), (0x14000120001b0014000800000000034a00160060cb00000b80000000000000,28), (0xb194c60d492f4ed00000000000000000000000000000000000000000000000000000000000000000,29), (0x4870bb837d304535697bd40c270d2191aee01a43655129736321b317e0b79459764e4149fca39ca7,30), (0xa0213ba242d982297b4df51f5e9444,31), (0x900070640078000000000001c000000000000000000000000000000002e000000000000000000000,32), (0x1e0b0000000000001d0008ea7aa090000603a0068000741a00340c800d0000000000000e002800,33), (0x280048100060000018d0001b0680038000101000001501400d8000103a0058007001b00000d01fd,34), (0xe8c00c800000000c0015326c1702600018060008070006a40900000a00006800005c13002a058006,35), (0xdc99baf26a0025c1b2a00e8c0b807c9854058080,36), (0xcf2c52ddcb3d15754aa403ea0038e020000000000014a00012f61c9e000000000001a0000bc7a40c,37), (0x8e0590302002dc90000c16b6acb5ea55df646d73ccae18c6b76f8b3caca54766b649a2e0144be773,38), (0xa63c0ea1ab2a1dd8e2e992b5b1e13b1aebac00109e67006dc54af175b9b1f04187577ac487d983cd,39), (0xab126daa0fc3f9b0f29a615fe928b7d1a8877b0abafb7678fa8cd7d93aca1b7118533a3ee0d31dac,40), (0x39047a8b0304badc7a11d88882853b315f6bc30211c5c76e474ca879f5fcaa84cdcc771a91e595c0,41), (0x53161681ab5697ac0419b4caf7de55a8fa8cac2b165b9c922601c35a2a581ae104a1889f3ab32bb4,42), (0x86a8e968ceec6e65c54aef9a4196d330b96b626e00000001e0031c402b2b93d28c140d9011a07881,43), (0x19904dd6750fc00e08a06b01dba38c11a95298e6171dc90bab3c5a57e23e920c407,44), (0x1e00000000000000000000000000000000000000000000000000000000000000000,57), (0xa818001220d2e4e40f535e4e078216000f00004092f4025713f3a6020000000000000000000,58), (0x80f40078c808000001dc0d443f018cccaf99b74c441f1a95078114f831a080000000000000000000,59), (0xc0020d19805241c0028504379df3d4571121f56178281ce5670cf08c27a02600601d600e410781b4,60), (0x26c0066910268018000,61)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v335 : ℕ := Short.expand stream stride rawCell3919
noncomputable def rawCell3920 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2198)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3584 : ℕ := Short.expand stream stride rawCell3920
noncomputable def rawCell3921 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1383)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3585 : ℕ := Short.expand stream stride rawCell3921
noncomputable def rawCell3922 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xd000000000000000000000000000000000000000000000,22), (0x40000000208c1080680005000098c000000c04c00400000000f82810,24), (0x6af59142cb3412046017a81fed4a21a00090000000000d8000000d75195006000703a00000600400,25), (0x54db3a1b2031a2000374d99d7bec2000000000000000003dfef26c47e4c7cb902d4a944111485f8c,26), (0xf0a8e519a68ae8f6899d4bc93c6b19c542b4,27), (0x3001b30000a003a004c000000000163002200098600006b80000000000000,28), (0xe20f3c488c4eb1a00000000000000000000000000000000000000000000000000000000000000000,29), (0xa73ad961a3d99000f531a50e9f559070483c40301bb140c26da6eb7bd8b8904924e81b5d51768f51,30), (0xa0052957312c387d38bbbd2e3cb37c,31), (0xb001d0400000000000000000e0000000000000000000000000000000024000000000000000000000,32), (0x36000010000000000900001f36c080000a80e00480001816003c0c800c00000000000000002000,33), (0x7000602400100000354000100500080000403400000005800980009012004000e80008800018211,34), (0x5b000400000000078003bcd891026000280b001d070000180c0000078000b800006c0d000a000012,35), (0xb774692c67001672e699cce00083db931c0b0380,36), (0xf0de816d03340c97265b5f340ce5e09000000000000230001ebbe1ba000000000000c0001c4a380e,37), (0x4e5183a2d506d91000180832f7f2e0946e6538efbaba5ae984e6b1bb0944d89f9860eddab66214ce,38), (0x475a0c467526d1e69c0b995083ddec485d05001eeee50dbd73d0cc14f13d4100b4ead1be95dd8126,39), (0x6df97a231acbaf9e8f989f752ad8dc19078d7625ea52f915ce7f2181885e3a061cbad7d44cf3e023,40), (0x1296ddf36618433e42d0be8b7a916c3ce20237cd7e0f89839b470d096035145af4a73d30670ac70c,41), (0x1d0a2582b5448473b80732f7e3464c3c4da80dbd840fd21f336bdb055cdeda080ba719ce199c8178,42), (0xf422c471bc5cf467aa2de406d158965d49b6d8bb00000002408b6f203f0cf339d02014001b9de6da,43), (0x13c72538c4eaa0260331a7a0223e5770e5bcc402be85345246c69b3696e34c865e1,44), (0x1d00000000000000000000000000000000000000000000000000000000000000000,57), (0x58020070406ade46cd1ec0f3a701680000c0006020380976711558360000000000000000000,58), (0x80e609e51430000001438ee026803944f77557b1183855d5f47229e0e34038000000000000000000,59), (0xb00a06a7a00301cc808803a6d9db9df5b174e443301a103105741f577780d141c0046096c0d403cc,60), (0x9b05000008170072070000,61)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v336 : ℕ := Short.expand stream stride rawCell3922
noncomputable def rawCell3923 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2194)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3586 : ℕ := Short.expand stream stride rawCell3923
noncomputable def rawCell3924 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1380)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3587 : ℕ := Short.expand stream stride rawCell3924
noncomputable def rawCell3925 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x1c000000000000000000000000000000000000000000000,22), (0x41e002e000067ea180d800020000a640000019064002000000016ee819,24), (0x19a210248d386602db0a9ee24ab327400060000000000c8011003c31f50504000583200001207000,25), (0xa1bdc49ef4974800005dac00fd44600000000000000000330951721f49789b05284922b00a7df60c,26), (0xf6b9ec980461885233d2322c8d61b8830076,27), (0x600163000040004007400000000015200060025a400015780000000000000,28), (0xeb5fd43b6dd0ca300000000000000000000000000000000000000000000000000000000000000000,29), (0x6a4bb50d1dabc33b8071964b59bcdc14af5954d3516d2ae74683bb9ed70833cd9320996cef7b45d7,30), (0x601dd05d2ea176b3d56bca4f64cc5c,31), (0x3001e05800b0000000000001c0000000000000000000000000000000010000000000000000000000,32), (0x200f0004000000000e0004f1b880e8000501e00600001409000203001600000000000012003800,33), (0x20000828003800001320000b01c0030000b03200001800c00500007032007400e8013d8000c02cb,34), (0x59c007000000000a000d8aaa898100000007000302800c700900000c80001000003410003a008019,35), (0xef488950a20009c8142644ae0e01ac761a010000,36), (0xee96e42df800f0c0cf566df405f860c80000000000037000084a0f03800000000001000014f9ac0f,37), (0x5ee4bd559a029140000a498bcc6212139c36913a9d4ca143ab4179b5327280d949b65d182fc86985,38), (0xaa3004e88159032be23abcea4abc24dd5baf0017207c4b75e2364ee6ab768b00f123515965bd0303,39), (0xb8ce6f3f087f744290abee4497eb77700a22a47a6cdd43581165cb252b857b5e5dbb67d4f7873d11,40), (0x8a9339c42e0e6c3c3de1e844fa8790c296e3ed2cd6f27863b8bcef389fa9ad4fbd2d13638b1da178,41), (0xbe9f4e8167b349686019db30997725c5f0de8bb3a0d2fca973e95360e942229f866467e61a12f67c,42), (0xdaa1458ec853f1662f0848563248692f4434c32300000003202978e061165eab78cc03c00a624db2,43), (0xd29108b8ece0020058b83d0c64e79d3b847e402538c2e104fcb550843c7879eb66,44), (0x100000000000000000000000000000000000000000000000000000000000000000,57), (0x90160064a0d3376dca9802684783ab001cb00360eca20086c32d0c508000000000000000000,58), (0xe7a8045122e0000003836d40bb015c3c3cb7d408ba0770b4f0e79a4df280d0000000000000000000,59), (0xc0260f71007f4108812901ec2b06ae38659f2e2a00015400ee103d451a80df814038800140cc8152,60), (0x7c4fa0bf80002dba00400b8000,61)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v337 : ℕ := Short.expand stream stride rawCell3925
noncomputable def rawCell3926 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2189)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3588 : ℕ := Short.expand stream stride rawCell3926
noncomputable def rawCell3927 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1378)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3589 : ℕ := Short.expand stream stride rawCell3927
noncomputable def rawCell3928 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x1a000000000000000000000000000000000000000000000,22), (0x6c09003a0000ea0f8a020000c8000e6c000000b024001000000005be01e,24), (0xd7351e160421496f12ac613557d373b800a00000000005801e00175a5a5101400e01e00000f01800,25), (0x10656f2b09e82400035c2ed058e74000000000000000006ab1299cd3cbd1826ef795f4471dac866f,26), (0x90cd09216751d504c133ead36525476b6738,27), (0x7000e4000000000005400000000022a000e00378800003200000000000000,28), (0xcee86895c4b546800000000000000000000000000000000000000000000000000000000000000000,29), (0x5b24caabd749c54b623aacf5cd45e1cd33e255a985b8c8de8c0cc06b54b55144a5346639a2715c85,30), (0x81195de657f1a56f444e448c3f40e,31), (0xb0012044000800000000000050000000000000000000000000000000010000000000000000000000,32), (0x260b000b0000000001000bb011c020000e0200004000201700340a80080000000000001c007400,33), (0x3800700a000c000005e0001505000a8000c80c0000140700088000d820006c004800ca80007039a,34), (0x65c00b000000000600104f451a8040000209000c02c0039c0c00000c8000180000041a002608001e,35), (0x697b60b63c0039eecd71ecda0b034493c6028080,36), (0xee5d3105e2aeaabf0fbd9bda023060d0000000000002d00012346a0200000000000020001ee1900a,37), (0x3a61d55ae0156f0001236d24d584876cf2ef5d56a9dbcc0de3212f183426dd949b65d186f17318d,38), (0x38940de8adf14469756f6dfbaf78e4527d22000460b7949ae82c57181d6c7481c2049b4f4d71802e,39), (0xd17ce0f3587dd051f2daa8cc299028726597fb66629a07ac5e22db7e8f9c14b8eec320a5cefc2764,40), (0x3f8ae3045eec9ccc358c60ebe2ca5253010589317b2fcc16788ec202cf1130a95083cff1948ec157,41), (0xd6c5db03cdc7167b200d3208e109cde9f948e947aa63371062a11adc0d60018da6deb31a88b06405,42), (0xdd5d3ec23dc95687784ac8fbe2d9a61aa270d13700000001e0075bb05745d04d1ae0018001782dfc,43), (0x9daa730dfba0000c30062deef522614ca474bdabca5c541eb83b86026c1643f87,44), (0x1000000000000000000000000000000000000000000000000000000000000000000,57), (0xa82a001a808151b8276c033da5814a00171001c09ea6099a574950670000000000000000000,58), (0xe60e088bc2980000011a13a43380088237226c24ec8b600ae16114f831a070000000000000000000,59), (0x880006e7a01480c183c8067cef1ee591c54c3f48b80b2369a857412d51a0b9419046e0a081d703dc,60), (0x7c31002ce0c9c00006a302a8090000,61)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v338 : ℕ := Short.expand stream stride rawCell3928
noncomputable def rawCell3929 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2182)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3590 : ℕ := Short.expand stream stride rawCell3929
noncomputable def rawCell3930 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1402)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3591 : ℕ := Short.expand stream stride rawCell3930
noncomputable def rawCell3931 : ℕ := by
  run_tac
    let w := short (thin 10 0x910a1823eae7bc432f6884d3360d2bf41a51682aabf0684e600ab7401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3592 : ℕ := Short.expand stream stride rawCell3931
noncomputable def rawCell3932 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1397)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3593 : ℕ := Short.expand stream stride rawCell3932
noncomputable def rawCell3933 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1430)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3594 : ℕ := Short.expand stream stride rawCell3933
noncomputable def rawCell3934 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x1b000000000000000000000000000000000000000000000,22), (0x1415003200032a65560a0000c8000ed8000000206800a000000000d9412,24), (0x8df79aa00794864011eb3102d60945e800b0000000000d0016001456c22301800e02c00001e00000,25), (0x872a45e74f9db60000d45a762be66000000000000000000ee0b636d02c7ae0ad36d842bacb4b80e9,26), (0xc4eed036b15b9de26ad2f3e38e865d88dbb9,27), (0x10036500000000400000000000003500026007b8600000b80000000000000,28), (0x7011e593183401000000000000000000000000000000000000000000000000000000000000000000,29), (0x1a75758aa3becd9af33453db643bc8b8876d829d1936c3a8e6b31eb8e90983dc8dd860f5b8c95f2c,30), (0x1011cb50ac932159485b9bcce9057b,31), (0xd001403400d8000000000000c000000000000000000000000000000002a000000000000000000000,32), (0x32078014000000000f00246f3d20e0000a0300060000441b003403801300000000000034003400,33), (0x44009006005400000300001303c0040000601a00001306400500000034004000d8002f000078009,34), (0xd000000000a801a556c5682a000260c0001034002a41d0000060000880000681800200e0005,35), (0x15d0cb8c16000000000000000000000000000000,36), (0x59c50ac3bee44538cbb3e0c4028000d800000000001c500000000000000000000001c00000000000,37), (0x1dfb97f36201b3e0000a2d7762c4e6515eee4a425694a06530c42c60f85dc30947284a5b6d3444f0,38), (0xcc2c0189953f6f4e191cb2084ba530dc97748007454e53a837156388a31138813bd3d8938efe8137,39), (0xec238b36959a93b2a0ea823aab87890d82bbe31921a70a2b3566c5203bd735e8f1332b014a35d81e,40), (0x29c2ec930f116ee4f49a1d8ed3a2f810ccb730db3bf272f795a0bc4ddb5b6c3548f396ec5c851f74,41), (0xb78150009a621f0950172d294517680b351bb8883ea5449927b9db455c3e056078592916e6b3b54d,42), (0x5c97b0b0c33da502b767a0595b8badda526b0090000000080654fc00b9b52add4600cc833b8902d,43), (0x18968be07897a0360c443e36f2c4ea01da49d44b6f59705099f0a3dd9c0ca503dc1,44), (0x1b00000000000000000000000000000000000000000000000000000000000000000,57), (0x1a6c018160075c06727b10f666794e10267003a9001601b200b19fcc425350000000000000000000,58), (0x8334061c2bcf8cab1f3cd99e978c1cc62e58dfa1397620b6a3e3b50060a061d16c5809e238fb6c3d,59), (0x68c0f02e00500058000001c8dc5cea21b748fce28000001b469c10f138061c09015003441678351,60), (0x29ad68a0e000d000000180c014150000030080,61)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v339 : ℕ := Short.expand stream stride rawCell3934
noncomputable def rawCell3935 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2178)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3595 : ℕ := Short.expand stream stride rawCell3935
noncomputable def rawCell3936 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1372)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3596 : ℕ := Short.expand stream stride rawCell3936
noncomputable def rawCell3937 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x7000000000000000000000000000000000000000000000,22), (0x740900340003d2bf5a018000d80005bc000001b03800880000001a67014,24), (0x312725620f44645f40be85dde1c5d6a80030000000000c00000012c99cb803c00981800000f00c00,25), (0xee674585d413d0000293cc3161c8c000000000000000003f55ada4c98e27a23bd755aae86e631426,26), (0x11c268a11620954c6055e8504d83eb1aead00,27), (0x15001940001c002a0068000000000313001c00787500013280000000000000,28), (0x19b1dc4451c901a00000000000000000000000000000000000000000000000000000000000000000,29), (0x1a5487e83e29af82f2aa4a429e664ce4840e80ed697573679c9bad78a216d25aea6dce8ba2805065,30), (0x4838ac978f7b0a23b7891317ae3824,31), (0x9800900400880000000000016000000000000000000000000000000003a000000000000000000000,32), (0x1401800a000000001a0029baf98088000983a00180007805003a01000200000000000028005400,33), (0x580068020058000032b0001b0480060000380a00001400c00e0000180c0038000800d90000381f8,34), (0x64c001000000000a8018ef06a800e000160780180500052c1400000c8000a800004c09002c088015,35), (0xed7bbf180e002f4b9b4ca4b80d024d662c010280,36), (0x90faa25c8db2615a2aa8c4f40869e088000000000030f000061959c9800000000000e00002de941b,37), (0xa03412d0f3071f100010482b8ead850bf56a8cbc1e65c705e3471d9e6dc03d103bcd891679dcc258,38), (0xc5a0a220ac3c974329845032a78a03b42d2000bc4448e5fc932d07dcfc2da8086409bb0687a015d,39), (0xbf02385f87d66ba61d59aecb1aca61def7ad3b3c29401b3b77963395bbb78d0c9cec53ef34640f18,40), (0x48d963d13b33c14154dd617c7aa3b7ef80b1279434640a48b94892a0b622ebc37c45b9a5355ddb76,41), (0xb4de28279bbd99e6c0d5bf076ed0f4c54b328f9c07ca088e2be279e232348875a9e6c33e584566b,42), (0xa18bd63b4185f532b339033c30b811e5a5cef25200000001a0d41a203e7d7fb4d85c094827e15e0e,43), (0xf6da35599c420120b3419de4f1993336def5bd6583977574dcac2ec946f38ce5bc,44), (0x500000000000000000000000000000000000000000000000000000000000000000,57), (0x401c0078606de3acde221f3d2b80c20011700100e1160c0d8d53c7628000000000000000000,58), (0xecd605b60e580000002b0ce25003b01651b69c70436c5f5cb0e8ef362440a0000000000000000000,59), (0x883a082d60260016001401ef3be7a9a660536ec2a83ae2bbb0a43c27c480ba419031602580ee80bd,60), (0x107800038255e0006029e01580002d59026e0a8000,61)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v340 : ℕ := Short.expand stream stride rawCell3937
noncomputable def rawCell3938 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2172)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3597 : ℕ := Short.expand stream stride rawCell3938
noncomputable def rawCell3939 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1367)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3598 : ℕ := Short.expand stream stride rawCell3939
noncomputable def rawCell3940 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x1a000000000000000000000000000000000000000000000,22), (0x240a002e00013a2794020000e0000c14000001106400280000000ed701b,24), (0x844104c09c5475910421748986a8f6000110000000000e80090039e42e3001400602a00001506400,25), (0x361e8b3782e3c80001939ed147d2400000000000000000172bb5eaa587083aa9e97389864e626014,26), (0x1812925ad9310ec664c2010bdc210d594b97e,27), (0x1a003510001e0004003000000000015c00160074ec0000bb80000000000000,28), (0x1142fcdd8e3fa2800000000000000000000000000000000000000000000000000000000000000000,29), (0xcb5f8d3539a2178a28ed42a3112a4d5c89dae48959bb8e5267647b6751a6e8bb92b5bd51392b358a,30), (0x9002d8567d4d40f0c8725d83999393,31), (0xd8019008004800000000000080000000000000000000000000000000000000000000000000000000,32), (0x2e00801400000000050035c4f72000000e014002c000040600340780020000000000003c005000,33), (0x400c02c001c0000375000090080058000502000001a0580040000a818003c00780170000048396,34), (0x54c00100000000040018ef06a80220003603800606c008100a00000800009000000c03000c0b0017,35), (0x8d31ea01e4002e3cdfafa9580d02ccb7a60e0380,36), (0x5a3d6f65456bbbc8d684390c01f840c8000000000019300005c47da4000000000000600022843004,37), (0x470e2c811003b7b00015a32d25f83a9d7509366eae6ac02156894aae4a0ec336e21b2bf299b09fdd,38), (0xb1a806644920cfd2c489e2416bee77aa736c8009869f4594a7b206820f2113c09e503df639e780b7,39), (0x71066b86914f9c4ab5c114fafcf0a4b3d634e8433086e9c3259a12f6dcd3086c67cf86954ab54f32,40), (0x9bc5ccbbdbd1193492f943cb4761632d0019d2cc0dc13c43880b71a0f99bbf3a9b282c3e2c2b674c,41), (0xa3b93783b212c46c4c193bf1be0b9ad6ceb519e176368d1c806b00475db4ea21030af75f4b068176,42), (0x18b179edbd64ecf30e8d3b1b1e057c7632d2d30800000002a0a6ae707460a4de616013881d8a7598,43), (0x1242c818cdee601001eea119c6468795dc653869c18dd644efd09291df5d78c4918,44), (0x1700000000000000000000000000000000000000000000000000000000000000000,57), (0x181a00630015404876a7943b6302c70013900020e3160304af4f0e298000000000000000000,58), (0xe53409b656a800000131bec8858118e9e91cfa83c9a438559c1178ba3f0008000000000000000000,59), (0x90300075e0c2412b81280069ea3cb863ec3828fac827276071ebf62551406701001f4031006a8274,60), (0xaa8880000060383800d303520ee0000458806c4000000,61)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v341 : ℕ := Short.expand stream stride rawCell3940
noncomputable def rawCell3941 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2167)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3599 : ℕ := Short.expand stream stride rawCell3941
noncomputable def rawCell3942 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1360)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3600 : ℕ := Short.expand stream stride rawCell3942
noncomputable def rawCell3943 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xc000000000000000000000000000000000000000000000,22), (0x6409002e0002f485d60b0000300005c8000001c04c00e800000003c240d,24), (0x31539113cf2a433309c503f1d956c0000150000000000800070036d30f5302400481800000c05000,25), (0xa39a062b53724400008879fa6ba1a000000000000000000b43f0552e57512a91aac4fcd4d02d5737,26), (0x1e24aa45337ed17d3b55a26010378caac9a7a,27), (0x500391000090036002c000000000247002e0029800000df00000000000000,28), (0x5c78e3bdf87867c00000000000000000000000000000000000000000000000000000000000000000,29), (0x3b61172ba121b4392c50bea400b49598a604e3d12494803faec96136a741c423bc0a6655aedd9fc8,30), (0x783baef58756f2250ef40d6121dbd4,31), (0x9800d04000d0000000000000a0000000000000000000000000000000036000000000000000000000,32), (0x30070005000000001d000f7661a070000c00600100007412002003801e00000000000034000800,33), (0x4400802c003000002520000505c0028000500600001900c00b8000d8140020006800be8000082ca,34), (0xd24004000000000e8003bcd891034000100f000307400adc0000000c00003800002010002e018003,35), (0x368d778e73002407934cf7bc04830562c4038280,36), (0x4970a542d33bd6573885a1f001e7404800000000000f500001019b80000000000002400007ac4c16,37), (0x25b3e9ca57041130001ce3f43390ed14d0928475df611480090a2c9d8e5d1b568a7838d38ea79f5e,38), (0x6b0e00d608002aa51e6cc568008d40885170001e096e1bbda49fb422247070016ec2c70bd43b00a5,39), (0x148c97fb90165305a2ad9ae77c84d3adc69b46034191765844f3fc51f8b19adcd599309c4debe36a,40), (0x112bc1052e84b2e5a467565a96a99e1c1ab8526b3b38dabb4e2fb717ed3830495d8266cdd4629944,41), (0x3ce520028914f3823c0d792c3ce064295de455c7568baee852c5518f306a9248fc78ec6a8b890d62,42), (0x2f223479fa305712774fbb6fc9ae350bd9e628a00000000200602c9000086858bb1c1290043bc51a,43), (0xf7c0522f686681e0cb61759eb696c11b990da87434b96faadb74e83e469f8009d1,44), (0x1400000000000000000000000000000000000000000000000000000000000000000,57), (0x1022001d80a5c20227d39708518316001b300200e87203b3b2c368108000000000000000000,58), (0xe3b40051c8180000021e45a99d02612265e245ea455987edadf63bc1aa0020000000000000000000,59), (0xf02206a4e02b408b01a0011615c3479c13c7d705e00f70a4a3db62f9ab60f301d01dc08a816483dd,60), (0x783b880b200000002c36820e0130051400021990584038000,61)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v342 : ℕ := Short.expand stream stride rawCell3943
noncomputable def rawCell3944 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 2298)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3601 : ℕ := Short.expand stream stride rawCell3944
noncomputable def rawCell3945 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x68000000000000000000,59), (0x88200d81800340038003000000000000000000001800000000000000024006c0002c00a000400200,60), (0x11001c09000900000f03a0b00020002005c0004c050000040000,61)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v343 : ℕ := Short.expand stream stride rawCell3945
noncomputable def rawCell3946 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2150)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3602 : ℕ := Short.expand stream stride rawCell3946
noncomputable def rawCell3947 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1397)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3603 : ℕ := Short.expand stream stride rawCell3947
noncomputable def rawCell3948 : ℕ := by
  run_tac
    let w := short (thin 10 0x9b8a1bda20e7ef4320fdacd40e0d09cc1a56e82abad06984a00d3dc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3604 : ℕ := Short.expand stream stride rawCell3948
noncomputable def rawCell3949 : ℕ := by
  run_tac
    let w := short (thin 10 0x9a4a1bde20e0add72fde84d38e0d2afc1a13982b55906975a00b09401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3605 : ℕ := Short.expand stream stride rawCell3949
noncomputable def rawCell3950 : ℕ := by
  run_tac
    let w := short (thin 28 0x8859504885148a8ae13494926e2a4ba28546e755023eaf798430f78835ed10d0136a77c040af068082b75b3f7a0d07ed5b38706138e0ba81c0f55f81227304d5ba09ab6c1b149826b23052ab202aeb401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3606 : ℕ := Short.expand stream stride rawCell3950
noncomputable def rawCell3951 : ℕ := by
  run_tac
    let w := short (thin 40 0x8f62a04885288a8ac13495726e29537a51d7450920b6bd1f8d46373ac889b54916eb205bd70059ab41b35c84eea2047d7cf3083def10b3da210026d46f80835e0d0c056ea87ef41a0fdaf670e03284c0350a80c9c704940e0bd2a4095b18374d50084e6012b740b56d80229300d64605d56401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3607 : ℕ := Short.expand stream stride rawCell3951
noncomputable def rawCell3952 : ℕ := by
  run_tac
    let w := short (thin 10 0x8a8a1bcc20e7c0432f0684e7920d045c1a0d682aadb06852600ac8c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3608 : ℕ := Short.expand stream stride rawCell3952
noncomputable def rawCell3953 : ℕ := by
  run_tac
    let w := short (thin 35 0x110b289b34ae12214422a2b64d25589b8a6cde9555d141482daa86e75a82deb806cd4a13ba8811f59bcc2097bc430f6884409b5a3e020278341815ba99fbd0583f6ab9c380f3c90629520dad8c13a6a82811706035a08aafc0e139816add02d5b60e0a4c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3609 : ℕ := Short.expand stream stride rawCell3953
noncomputable def rawCell3954 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xa000000000000000000000000000000000000000000000,22), (0x580c00080001f9831a0b8000d0000bf4000000007400e80000001b0c016,24), (0xd2257a900c2eed21f4c31b6d20f900680050000000000b801b0029c443d200400803600001006400,25), (0xea57b8a6902cca00015585dac015a000000000000000003f17228ed82159158402246df40a546121,26), (0x105b81c7dc45e679992ab7a89f25b210df8b0,27), (0x90000700007002400040000000000850036005e8900003800000000000000,28), (0xbc644b1c994857900000000000000000000000000000000000000000000000000000000000000000,29), (0x9ac6cec84d38e2d079e5a0944a5f72b758795328c4d2d93246bd2f70eadb6ab1a0890c993c931492,30), (0x1c4588baae32ebc931ca140e9a89,31), (0x3000d06000c000000000000120000000000000000000000000000000028000000000000000000000,32), (0x2002000300000000180011dbda604800060080050000240900160d801100000000000022000400,33), (0x60001022007400003d20000603800d0000b03c00001100c0000000d82a000000d801e38000781e8,34), (0xc000000000a800bbedaa700e000240b000f04c00b701100000e8000c800005c0000040c8000,35), (0x418f03a3b9000000000000000000000000000000,36), (0xd90586873a85d3331afa41200a0000a800000000002c600000000000000000000001600000000000,37), (0x2d8dd7bb08036c20000ba443b170c364016821566f55b9cf1ae73de01282f1997d1f509b110acd34,38), (0x62a209bfb07c8065575da02205e493d60ef70019269326edac92173e08bb39414890e9898da30063,39), (0xed44d1df3869926494b6449069342f4f585f32168e8f54e18659d5db2d25deef22b19442667c0a2a,40), (0x89c267c209ba366f73493f9711a45589422d5e7429e9b01f40d80195dc70cf8410c86e3a1a1a2d27,41), (0xd249c0800649e2da2403bccad3dc6a1d6d26b19c9207dc12ac7f76342db36a139ca480db46d3798b,42), (0x33d9491e56ab5c5e6c2293641983d21a934d9e7c00000000a00666704bba9d6d847803a00565e352,43), (0x3296965b616f03605cab1dd035967cee5863812f12cf3d4deb23dd0e90339a7141,44), (0xc00000000000000000000000000000000000000000000000000000000000000000,57), (0x7ea00003a00532055e44465ed790911017a002850036073f40160beb4bb5a0000000000000000000,58), (0xeb12035a8eb54957bc4a0851b9f1237d76970f227ec812bbba3b2940c4809aa7cb3f13309f73dab6,59), (0x28da0f024000400e000a0035604fb1c1de6a644310000002c191ed709c604b813002606a816b038c,60), (0x12298d0aaa80003800d001e02269d83c000013003400241b0581e0000070080,61)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v344 : ℕ := Short.expand stream stride rawCell3954
noncomputable def rawCell3955 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2146)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3610 : ℕ := Short.expand stream stride rawCell3955
noncomputable def rawCell3956 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1392)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3611 : ℕ := Short.expand stream stride rawCell3956
noncomputable def rawCell3957 : ℕ := by
  run_tac
    let w := short (thin 10 0x5e4a18716ae683432d8684d571ad4bf35a9886ab22cd69619a0c89b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3612 : ℕ := Short.expand stream stride rawCell3957
noncomputable def rawCell3958 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x14000000000000000000000000000000000000000000000,22), (0x7410002c0002e3392a0c800088000b9c000000207400b80000000432814,24), (0xd32ba201425adaf2a1af4663dcd323400050000000000a0005001368cf1702000500600000204c00,25), (0xb120d64cb41c54000086e53266f18000000000000000000a6147540f5c08078088f2aab038f1765b,26), (0x5181dae76800200a8ded3ec254d12ca3e5cd,27), (0x1c003ab00012000a0054000000000133002c00672d00005300000000000000,28), (0x1adebb0e88df75000000000000000000000000000000000000000000000000000000000000000000,29), (0x351878dc0bda5b046f61969103a11adaec7455ba3d89c2570b8c82f53de928fcc0a299933d1a0270,30), (0xa0017435ec0741e6f8c93163b3e4a1,31), (0xc801e00800400000000000015000000000000000000000000000000002c000000000000000000000,32), (0x1c08001e000000000300181164a098000e0060078000400c000e0b00020000000000000e000400,33), (0x5c00e826000c00001540001c00400a8000903800001d01c0010000f00e0030009000f28000a80c8,34), (0x38000000002001c05702402a0000c08000f05c001300a0000068000000000181800200b8013,35), (0x2496b51959000000000000000000000000000000,36), (0x62f51d98bd05a52c4e470ec80180005000000000001d600000000000000000000002e00000000000,37), (0xa6b3e92aba0438c00000a3885531851c9e472c74e64e498b08e4620be0c9ce4406799a10d5608410,38), (0x37760db1632b06580822797738a68ef585d780165ab605c2d5a32b7d31875981c3c65dccc78d024f,39), (0x38796ae13a4a27b9889ce55095e8c2287a989006353cca0ac8ec4ed7369860935b0cf7bfb140dcc8,40), (0x1d8c648e3b456c604a51670e6d32f49d09e1e08113b5e2c1e58990b92f139e2dd6b9de19e22b4b74,41), (0x40230c8059e6b719140494c08aec977a3ce10731eecf0a41984c7717512ae1d9945cb1193388790f,42), (0x72daf92ea1e311c0d23beeade33fda469a6ec6330000000220e573901828ba1e9a4c0ab82419de34,43), (0x8627acf5daa000004275f0dd104ba1e09f8b8ec5e836f28af44c33482c18899dc,44), (0x1d00000000000000000000000000000000000000000000000000000000000000000,57), (0x625c0401e004740f10998ef272546f180dc000ad0008060560017300817060000000000000000000,58), (0x6c540ee7ae0047418b41a61c37e5f0199d1073b92c1ac756d04850dabee08318b51020d469c6f171,59), (0xe8aa0680c0078009801a0008262a99986205d1d598000002a0a2d207da20adc1904c2057411981a3,60), (0x1583bbc2340cd01800060006001b0773648380a001800100044070200c00000c83c0,61)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v345 : ℕ := Short.expand stream stride rawCell3958
noncomputable def rawCell3959 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3613 : ℕ := Short.expand stream stride rawCell3959
noncomputable def rawCell3960 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1389)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3614 : ℕ := Short.expand stream stride rawCell3960
noncomputable def rawCell3961 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x15000000000000000000000000000000000000000000000,22), (0x4814000e00012fb91205800088000ab8000000304000180000000b92812,24), (0xbc94a1f52820e4035339940423a8178000500000000007801b000334a59801000b02000001303c00,25), (0x75257c99d7aa320002b12bebccd2c00000000000000000198d0f7756c6c4f05a8d025ac5270ae2e6,26), (0xc088e781c8bab6561c30b02c2535ece2af76,27), (0x190031800001003a0048000000000100000c00519b0001e900000000000000,28), (0x21afe006797bb2a00000000000000000000000000000000000000000000000000000000000000000,29), (0xca4d9a814b088a23c51525614bf73386ac9decbf333dc6641610fa801bde6ea8c000ff26a84ab9d,30), (0xc82c1bae7acda8cbb87ee678722769,31), (0xb801902c0080000000000000b000000000000000000000000000000002e000000000000000000000,32), (0x3a058004000000000c001d8ab9a018000082a0078000381a003202801a0000000000002a000400,33), (0x4800882c000c000033a000040680030000283600001805000e8000c81c00000050003f0000d031b,34), (0x900000000058005430ef48380001e090015040005141800000d8000b000004813002006801d,35), (0x7b0f1da22d000000000000000000000000000000,36), (0xe93d55b9ef9e94d20db753a20d000028000000000013600000000000000000000002400000000000,37), (0x98707743b1023470000a1081567bd62fa9ac671c1cf240ed97ec725b9e96d65282e580a632918501,38), (0x58200d2dad7f9cb407459201e491c6bdd9a3000dc13319e5631699e7250dc241e29192f4301c0026,39), (0x607024206de5239a901448fd665947a9bd58db7ea20c0928c8e22700870def0670f715de5636c800,40), (0xe00ab33ab866204b27275472b90a794685324920d9091803700d3a4a3a7db5124399637e2e8b96a1,41), (0x925d6a025e8602f4a017318f7d65075b52e3b5ccb4dae64aae8e618730531de671766603b2e987ae,42), (0xc6839d537914d9b4de871b6c69baec12db7cf30900000002c062aa603d34edfa2ed41df00e65d3b6,43), (0x1a9ab1ad4f0fd0040265f4983006a0d8abaf5be7b4c31356295bdd4ce14e58210be,44), (0xe00000000000000000000000000000000000000000000000000000000000000000,57), (0x65a20c02a002700951d57bb38cd439f03a90013600320a7ba02dcb80c1d738000000000000000000,58), (0x65620c5b057277d1bf68ba3c123d2d08318290db3c21500566232fb008e0b5f10dc6c9824757307c,59), (0x8a2405000002400c0018001cc42dd4e8e084000040000002f3853ba8e2005141d017203f8091018f,60), (0x3e582058a4bb711e06c000240048004039f34014068003002400440e04c130000010020,61)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v346 : ℕ := Short.expand stream stride rawCell3961
noncomputable def rawCell3962 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2137)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3615 : ℕ := Short.expand stream stride rawCell3962
noncomputable def rawCell3963 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1330)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3616 : ℕ := Short.expand stream stride rawCell3963
noncomputable def rawCell3964 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x6000000000000000000000000000000000000000000000,22), (0x7817003a00024314560b0000d8000910000000202400780000001353c04,24), (0x46ceb92f07d23673bb32ac831a8a3da80120000000000380150039b6184005000001600001706400,25), (0xc8cc01d744960600014f0de272d5c000000000000000006c0c7093b0ea85af25cd8ed269490380e8,26), (0xe10b31557daeefcb6ba029fb6d22d08c969e,27), (0x190006a00019003600000000000001310010002dfe00007280000000000000,28), (0x981682a994c4c4500000000000000000000000000000000000000000000000000000000000000000,29), (0x30ca6d9dc49c967854c2564d8ca08e8f753611f2e72f2ac87272584258f0af129eadd6acb68b6eaa,30), (0x81fad32fd943d4d59a66290466543,31), (0xa800e04c002800000000000100000000000000000000000000000000010000000000000000000000,32), (0x220c8009000000000c002c86f980a8000e00a00480000007002605800c00000000000030005800,33), (0x4000f010002400002400000300c0010000582200001902800b800050080070002800088000102d9,34), (0xdc80008000000007000cf3a2540200002a04800c008001c81000000a80006000007009001c07800b,35), (0x3da5969056003d4d52a2bd640681a2de1c0903c0,36), (0xc125736e84af06090bd28de004cd60c8000000000038b0001841297b800000000003800003779008,37), (0xbf473baea203aea00014eec4622448d55f41576bb01d601141af6d0de432b37093e8bb3491dd3e2b,38), (0xcc4407979327b19c89e431eba00082d8c872000ee8838802d32cf03e97139481ce21e5af846482fa,39), (0x30f12cd912f10e040156eddfc4125956e100a8a10c071b2b273c5ce2f4d15bf07240dabf4c11a4d1,40), (0x34a8050aa7809ab7b3828f2156be3bcdd31a1c3dcab9b1f210557bb94198bed78d21f09f605861a0,41), (0x270d8182ef264c6b0810364c66bc8123f8c8177c680f052cf32b293acb3d6e3734fbb0e78f348e9b,42), (0xeaf52af6340539e9557e806b2328fa091a2c620d00000003a04c9c00346652a3a7b40998159b419b,43), (0xd47b72d627d032076eb3c6c087a45362c05c2521d689d7b0eac3ab35053babcd9,44), (0x1600000000000000000000000000000000000000000000000000000000000000000,57), (0xd802002520c3f78f013a49cec3838a0006e00160b3300e7b864edc598000000000000000000,58), (0xa2900d24e350000000fd79af75812075ddc5f7c0a41854848a6b886cafc098000000000000000000,59), (0x68200b6340c981b602320408620c2ba8eede0a9e582daeece70b6892d62005806002c07d00f200d1,60), (0xa2c00e8000003325578706c0025418680be00000300852013a072a01480006fb805e2070000,61)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v347 : ℕ := Short.expand stream stride rawCell3964
noncomputable def rawCell3965 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2132)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3617 : ℕ := Short.expand stream stride rawCell3965
noncomputable def rawCell3966 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1375)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3618 : ℕ := Short.expand stream stride rawCell3966
noncomputable def rawCell3967 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xf000000000000000000000000000000000000000000000,22), (0x540b000600035559da010000a00001f4000001b010006000000013ed414,24), (0x37128aa7687ce80739bc0a82165c63c801c0000000000a800600292f4ef204800981e00000105400,25), (0xf1fa9e811769120001b7ec346c6ee000000000000000006c9d33e78d148ee2ed778f4370399f780d,26), (0x3583dece02df687c45bdce01f11748b17a2d,27), (0xa001c30001d0028000c000000000230002600251b0001db80000000000000,28), (0x7f84838a0ea5a3600000000000000000000000000000000000000000000000000000000000000000,29), (0x891b6b76d563b0c29e4272f8dd0124805c99ce1c9bf65cc5fb7964aacf1c0f141429c9c8097e5c22,30), (0x302daecc7eb9647b9b699c8e7f32b0,31), (0x8000703400a8000000000000e000000000000000000000000000000001c000000000000000000000,32), (0x36058001000000001d001ea052204800060000008000480800320b001800000000000030002400,33), (0x2c00502a001c000005e0001201800d8000400a00000a02c00c0000d01c001400e000a8000058256,34), (0x5800000000d000cdb2c3400a000000c0015040001740900000d8000400000001200320a000d,35), (0x805900402b000000000000000000000000000000,36), (0xa26f8309f1b82e781812e28e08800030000000000021a00000000000000000000003400000000000,37), (0x95ae73d8ce0258800005741c720b8e4c01493131db20261efd3df14df15ee70fe6000768716dc49e,38), (0x89580f0b38e2444000c00e06954a3021c4898014e3cd81e423edcbc92debbf41a1162a154260821d,39), (0xdc170686b4492d09c25ec3a29c708918a33253a15910e426b2f4a8fee3d9804ae2a31e0a2d942633,40), (0x26d0fe11d271bc340293a3424525c41f4000a4970b8c1719e23e580708852e54730a8352557b5d20,41), (0x4a637a000b1dec7c101262d93dc00aaa811e4d7e29778010da1c90f104f0a3b256b1bb3436a8ce6a,42), (0x24b1993dd278daf2f67344d7ef0ec91137db24850000000280e9bc10646c9b44f0ac05603318632a,43), (0x4939a3c5e58500002298a836f4beda4d44679875d561adbeda62c31757728af1b0,44), (0xb00000000000000000000000000000000000000000000000000000000000000000,57), (0xa2520101a004580e8628b10750afb68034e002a70020059ca04b8f52fa5640000000000000000000,58), (0xca80f4302a835ce8476dbcd3d4b80dd2e4b8631d6573714eca753282bc0ba93686496e09cb4a366,59), (0x6b620f012003400e800800199e8e54a842fc2e2ad800000332755fde8280adc0406bc06080eb82d9,60), (0x364098000be520ec9c2a21f600c00020007801b03d0ab0360f001900180038120780100000782a0,61)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v348 : ℕ := Short.expand stream stride rawCell3967
noncomputable def rawCell3968 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2127)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3619 : ℕ := Short.expand stream stride rawCell3968
noncomputable def rawCell3969 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1370)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3620 : ℕ := Short.expand stream stride rawCell3969
noncomputable def rawCell3970 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x1000000000000000000000000000000000000000000000,22), (0x641d00180001d3df440b0000c0000590000000806400480000000ce6c10,24), (0x19b0071f1d1309ac2a5bb78546eeab7001e000000000050008002f2ec75e06800602400001805800,25), (0xb89b1798a15f04000073a00832342000000000000000004876943847a9b11c26014b8b5dd5042eae,26), (0x17868243504aebcc81d2c3d86d67aa0bd2878,27), (0xc0029e0000f003a001c000000000243000e007bbe0000ed80000000000000,28), (0xa1255cc58e1dbb200000000000000000000000000000000000000000000000000000000000000000,29), (0x54e8e072b643ce9088980a46b958f0265c03ea8a338d1a4262c8a9a097b19efb38bdf67466062d9a,30), (0xa831c500fd1744a9898c8522e3ba78,31), (0x9001501000b80000000000015000000000000000000000000000000003c000000000000000000000,32), (0x20e801a0000000010002237b2a0b0000d01400340003c10001007801800000000000036004800,33), (0x800e010004800001f80001603000a8000981000001304800e0000e83a003c007001ab0000183d5,34), (0x3000000000a800d727b4483c000000d000b01800e101700000380006000005c0b00060f0017,35), (0x836072343000000000000000000000000000000,36), (0x16d14c05a46040ecca2f40b60e00009800000000000c300000000000000000000003000000000000,37), (0x93865bbe5c035fb0000841c6608e8062091500398da6fa9b3cc5dd9bb85df77063bf59a5d2019b43,38), (0xaf9400bd471246b580ea7f650b369638876e8010e4c3e0bd68d355d7cc4aaac11b96f1019c690321,39), (0x5e31e2dcbab5c6bd0648284a299c3eb77c91eabdbb73e8e2ab21ceac6526c94a18cdfe2689477489,40), (0x8814140747dbf46d0aca45c54c067205a4ad8a6f15e7aded41a25457891a4fb3abe2c339516c16c2,41), (0x9a1e908261a9b9d47815692b2e03c20c4d7353443f5d3ecd9263cfc462125f5da05ba54444c8e52f,42), (0x7e2d2df4f0154d645971a638393580bdcfe4f05d0000000000f0eda03fafc8d0c2040c902e135108,43), (0x1ab4dfd8c782981805139a86181c76ea5dddb23a8ac8b92b712a03325f3fb9227d3,44), (0x1100000000000000000000000000000000000000000000000000000000000000000,57), (0xaf2202800006ee028adb78aa2a270f3823300005001c0ab50019bd28c01198000000000000000000,58), (0x50da0e4f6510ce7178e58af177563e045fb175e7ee0321c63b675fc18c4029b428b7393bdc49906e,59), (0x93040503800700098015001b7691b0f66645c0b7d000000086a8f957c3a07b81803480ee4128010a,60), (0x882e0e8340d10e0bb3d86f6ef05c00040005000f01166083a06800c003000381105c0200000a0360,61), (0x28b,62)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v349 : ℕ := Short.expand stream stride rawCell3970
noncomputable def rawCell3971 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2107)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3621 : ℕ := Short.expand stream stride rawCell3971
noncomputable def rawCell3972 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1365)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3622 : ℕ := Short.expand stream stride rawCell3972
noncomputable def rawCell3973 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2124)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3623 : ℕ := Short.expand stream stride rawCell3973
noncomputable def rawCell3974 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2125)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3624 : ℕ := Short.expand stream stride rawCell3974
noncomputable def rawCell3975 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2126)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3625 : ℕ := Short.expand stream stride rawCell3975
noncomputable def rawCell3976 : ℕ := by
  run_tac
    let w := short (thin 10 0x1a8a1b16a0e5d1432cf884e245ad29d35a5296ab1a6d694d9a0c67b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3626 : ℕ := Short.expand stream stride rawCell3976
noncomputable def rawCell3977 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x16000000000000000000000000000000000000000000000,22), (0x2c08003c000113022e03000028000ef0000000904c008000000004db415,24), (0x93e8bee2d063a08788cb654f0c1c909800400000000007800f002d77ba4803c00e80a00000900c00,25), (0x80724a2f24a34a0002b22c9deddf40000000000000000053d3df2f3d0897847b92cc0e20f67863d7,26), (0x10349947679bb88101e5e69a0a965c8c988b8,27), (0xc00006000020024001c0000000003ba00280071040001bf00000000000000,28), (0xc8fb236fd578dbd00000000000000000000000000000000000000000000000000000000000000000,29), (0x25a04c6998c325598e958639ca5b74aa8ce09f5880c94f01a09de84b8db096913bbe7242b0bb42fe,30), (0xe81288c8901051e4ce60e0ec71037a,31), (0xa0019074000000000000000050000000000000000000000000000000012000000000000000000000,32), (0x200c800b00000000070032a21080480001822002c0005c0c002008800500000000000010003000,33), (0x68006818000400001890000f0340050000b03c00000f0780080000a036006800f000060000b805a,34), (0xd000000000d801d69457a03800014080003054004801b0000048000200000600a001a0a8017,35), (0xdc00da73c8000000000000000000000000000000,36), (0x540ba978b252ea7cc9c7f21800000058000000000010c00000000000000000000000c00000000000,37), (0x4ac423d4f100840000052929a429ee2785dd2c804859af367eb2cdde966c2aa852386ae408c366d6,38), (0x3d1808f74129c485c42a0c545db25b3f87c000164a1e66bb71f557cdcd048281b0ead528d71081c2,39), (0x4275a9b0716d84d7dac95dd218d022de488ef9e7b105c30b2665b9eaf035d5cc4e99450f21a3b993,40), (0x20e6b94a91e57157d16acede4298654ea2088827d27b928f8dd9e9d8bc3758cc6b86b92d9f49c7a6,41), (0xa2895a035cf0c4245803d2e81b1170b4dc63339281f04e23a4ae49ccc086286d62d01d551172a60e,42), (0xab76fd7a026f761e9678c338035dc94555ab9ea400000001801e20f072f582c866e40a282b5d9dbb,43), (0x58bf9dc11e1701e0d9cf9e9e18ac807cc90f5a3000aa95b86ef9451a123577b503,44), (0x1100000000000000000000000000000000000000000000000000000000000000000,57), (0x22a6028160029a0a97d1ac941c54a3b012a0005d003a0a91c035eb4e009098000000000000000000,58), (0x4f620eac6604a360d025f6ba50253d698f63d853a7b5a276ecb2d677c5a0ece74aefc02d085ba1e1,59), (0x77560a81c0074008801b002a4aa5623548aacc8660000003a67ea91a5e409441102f0056c0128085,60), (0x78320b0180679201ddc17966106c0005400f000205d03c80e0b8000000a004c1b0400d00000000e0,61), (0x16eb922edc14,62)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v350 : ℕ := Short.expand stream stride rawCell3977
noncomputable def rawCell3978 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2102)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3627 : ℕ := Short.expand stream stride rawCell3978
noncomputable def rawCell3979 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1363)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3628 : ℕ := Short.expand stream stride rawCell3979
noncomputable def rawCell3980 : ℕ := by
  run_tac
    let w := short (thin 10 0x1df8a1a0f6ae07ad720f3acd5ee0d00b0ba01916a0402e98ea00d54401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3629 : ℕ := Short.expand stream stride rawCell3980
noncomputable def rawCell3981 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x17000000000000000000000000000000000000000000000,22), (0x3c18001600005db70401800088000884000000d05800480000000c00002,24), (0xb961570cd736e9dc5e8062b16c4002280040000000000780160005c903db01400581000000404c00,25), (0x9624f177878800000068dc2b05c74000000000000000006ae3195fb3b0bbc354bf1aa473182482a7,26), (0x17791a3cd608877db2e25928d29162317f4de,27), (0x10001530000d001a00240000000003bd00100015a00001b800000000000000,28), (0x13725f66c07ba7d00000000000000000000000000000000000000000000000000000000000000000,29), (0x3e02032b377e1722f726b15f7018efc2473360424be02cbc5960b88981854538713ecb7d2660ce12,30), (0x800f815e65539403599c702a463afa,31), (0x1801700c0060000000000000e0000000000000000000000000000000008000000000000000000000,32), (0x340c000a0000000012000a484f2050000d80c006c000541200340f000d00000000000008005000,33), (0x18002826006000000480001500800a0000802600000803800e000058180040001800d0800008118,34), (0x800000000a001ee9cbcf0320000207801d03c000b40a0000038000700000501b001e070005,35), (0x5b8333a6d6000000000000000000000000000000,36), (0x1615da9a27201297bb1615b4080000b8000000000020200000000000000000000000600000000000,37), (0xb40c07c5a60644100005b2880b8146f0b56a17395cd6b572f0449dd38398b73100cc4f8e8bb1414a,38), (0x78700ef1e4c46de7cc58644837e954a4b6cb000244cf808e99ad4dbae1e0e2c151d41c6815188168,39), (0x8263bc73c54e03cd98a1a5c245c87239e6805502ce12c816488b97d9882a0f772140d68ef45d1adc,40), (0x3aa0c42e2730fb518eab31cab6137e705f93dbbaa188e16a4f931b80bc81db300aa17ec3ce976251,41), (0xb5364e83c6d6e797ac0f8f7c7f47de0df6f2a328a1af1981b9f5c7a7067a4cb809289db9dd644695,42), (0x3b093069c95e8dde6b859e911b6738790e551ba30000000040a0ee7053c99f64585c1e20075db761,43), (0xff512fc847a60180abcd03e6f588af013656bd8760dfb8d5ea5f3d8fc360472de8,44), (0x1300000000000000000000000000000000000000000000000000000000000000000,57), (0x76520202e00668008a2e281741347d303bc0023600260692c000ba10714d08000000000000000000,58), (0xaa80029f871b1f6d5bdeba4ce4b56811bcf14c2f2e8fe73a7b2d1b390240983a528b6d9154d30136,59), (0x30940202e0010000001100307ba074548bd2a78b50000001762c61a81bc01ac12016608881ec8234,60), (0x500a0481a08b640d7258c6dc404800064001000d0753680340d001a00040050170140100000b83c0,61), (0x1e8b800be960e2016,62)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v351 : ℕ := Short.expand stream stride rawCell3981
noncomputable def rawCell3982 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 1635)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3630 : ℕ := Short.expand stream stride rawCell3982
noncomputable def rawCell3983 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1279)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3631 : ℕ := Short.expand stream stride rawCell3983
noncomputable def rawCell3984 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x5c0100260001bc8926080000c8000f2c000001505c00980000001af400b,24), (0x66d2dbe40c8529713a5342d5ea0a2e6000100000000009800e0038c5170103c00202e00000f01000,25), (0x7986db3b59c5e600034b1f5d545fa00000000000000000641863c999c25a191063a7111f07ac3831,26), (0x12488e2ef30c179aa1a0c014f7adec372e24f,27), (0x14000e1000120034003c000000000356001e0011710000ed80000000000000,28), (0x2c000d08d78022900000000000000000000000000000000000000000000000000000000000000000,29), (0xc856d34d9c2934f41416d257d8b225cf5197c11484ac4a2621855bbc74fd8bf27598f661b8f3a37c,30), (0x382532d82b260a81d36a21ae17720c,31), (0x6801401800b800000000000080000000000000000000000000000000018000000000000000000000,32), (0x2a0d000c000000000700222cbe0000000e0180050000240500040600100000000000001a002400,33), (0x8008800005000000300001602c00f0000303000001e01000200000038000000a0008d0000b81a6,34), (0xaa40090000000004001e6937ca0060003002000b018009ac0c0000070000c0000010110014078018,35), (0x320e27c3870026d751954a4a0683103de8058380,36), (0x37a1878271d9e1ea5c9487640345a05800000000002560001496f26f000000000003a0000b494001,37), (0xb285891cad068d30001ca665d048179dc332437412dba73f3457079cdad38cdcd8aaa898e3538f84,38), (0x789e0a2aa4aa173389fc880dc74dfe22b25e800d5471dd32f2c829a141437280825965eb56408320,39), (0x6de0f476d01108537ad2253de1ad3b59b6d4f83be0c0fd2f91ca827f1bcb8bbc78ab791a37783d8a,40), (0xb9fc3aa41cf56042ba4442995f5e81196eb6041381c24e93d0f06c14d8e754486df3d164bd85ddfb,41), (0x2c2fb103808072d5d814a6dc018e227649a5367bccda1e257bcf19b07413b5d81300385aa5af2608,42), (0xf4caa43172d5c6f91678cabb3c2e75a69bd95485000000036046c3b01129395662c41e280762df99,43), (0x6bc1b01051e30020b8ad476c44d1784998ef0e65c8897a4ae40332ca1e8fe3296e,44), (0x200000000000000000000000000000000000000000000000000000000000000000,57), (0x183c006800950e6854dd5e0dd881fa0016f000e08c020d14be792f908000000000000000000,58), (0x520e0906e7c8000000235c9b8282d78c79af3dce36f8420609d978ba3f00d0000000000000000000,59), (0xc81a0b32e0a7002b80a6048741ab1042b22ac5e74013220d10a00087894025410048a0e7011f0241,60), (0x18e98000b00008802d64c3e0100016804002fc00000d8251a82a30710022400003aa0582010000,61), (0x26c090280024f40a0008,62)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v352 : ℕ := Short.expand stream stride rawCell3984
noncomputable def rawCell3985 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 2298)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3632 : ℕ := Short.expand stream stride rawCell3985
noncomputable def rawCell3986 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 1634)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3633 : ℕ := Short.expand stream stride rawCell3986
noncomputable def rawCell3987 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x12000000000000000000000000000000000000000000000,22), (0x2c0900080000d1cf920b0000e80005cc000000802800500000000319003,24), (0x959846e78be8e7bce319c1720cd62e88019000000000010015003591bd1306c00d82400000b00400,25), (0xd7239720ab042c0000ba6abcc6ada000000000000000006cd54f63c5940cef6487429b38dc1eab32,26), (0x150cd22adc4aa1d261adfae3e79c0c00c8960,27), (0x1d002250001c002000340000000000e20006005c6100006c00000000000000,28), (0xd69070712faf6e200000000000000000000000000000000000000000000000000000000000000000,29), (0x669ef28b97d4ac63351897974d8cbd292b7f2349b1a3cb124a3944fc6985bbd55f1f039e47deb4e6,30), (0x1025359a52a7a279df2c684ca180ad,31), (0x803c0058000000000000d0000000000000000000000000000000030000000000000000000000,32), (0x2e070010000000000e0008b41880e0000600000780007804001a09800500000000000026004400,33), (0x7000e0260000000030e0001e02c0010000682000000b00c0048000f022001800b801df00003032f,34), (0xd3000a8000000006800f8fb73e81c0002e05001805c00e880b00000b800080000058170038068019,35), (0x6af36e31bd0031ee4b7e89a0018334cd660d0120,36), (0xbeae2b2598b5933c0b0a1dea00a9006000000000000f20000675cc1100000000000000001b6bdc06,37), (0xab7341f1cb031bb000171b7cb492e2f222085534081ec550b58ea9886af39e9972666a025a94cf9a,38), (0xc5a00217044391e879d6548bb80ec34edb4e800dc5f2ea1ca7ad18f045cbf041730efe9049c8817c,39), (0xd264064a08c72d5e32248b9724795ed311e80fe60ee87edea53d86354bcd4aa996c4a9509d70b96,40), (0xf36100540abef230819ca3a42de96a246e1bd6da3605a665eb136b742cd37ce0286d14a5f5a93232,41), (0xb6761c02cd9aa23eb0087b15b9121620d18439f7aa2e81a8096aec15b3cd8db83c54a5e2a066555a,42), (0xb6cce1b4a9c98e8b1565ee87d21b2b21ce36c22400000002a0aa3bb04e2436ce917002e82dc1b071,43), (0xcbcb6b8196c8300bc193a80e94e0f18ec9448b77ba758c42a9f0e64841d3e5296,44), (0xf00000000000000000000000000000000000000000000000000000000000000000,57), (0x2d680e812006bc0d86c68dcdb8724d580d80008200380b2980418bcab6aa88000000000000000000,58), (0x49e40bdbae9988f49ba5ef087ee51e869f19bf9cd86423cf32d7357dc920507d85dd2d68df17fa2c,59), (0x470e032240b201690030024e6656fdd806e5bafc901a253caad666324f2095c02018c0ac41120113,60), (0x701883034048c404022760ae1040003ec1ec826001a97e0235e020e012c0de41a0165e02aa0a8080,61), (0x45c74013a0775141c208e012,62)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v353 : ℕ := Short.expand stream stride rawCell3987
noncomputable def rawCell3988 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 1613)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3634 : ℕ := Short.expand stream stride rawCell3988
noncomputable def rawCell3989 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1268)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3635 : ℕ := Short.expand stream stride rawCell3989
noncomputable def rawCell3990 : ℕ := by
  run_tac
    let w := short (thin 10 0x934a183ceae876432117acc35a0d31d41aaa882acbf069a0a00d55c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3636 : ℕ := Short.expand stream stride rawCell3990
noncomputable def rawCell3991 : ℕ := by
  run_tac
    let w := short (thin 10 0xc14a183d6ae0bcd730ec84c22e0d0100ba63a82b58906997e00b41401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3637 : ℕ := Short.expand stream stride rawCell3991
noncomputable def rawCell3992 : ℕ := by
  run_tac
    let w := short (thin 28 0x935950efc514a60ae18294924d2a4d068548e35520f6af195d700f5ab41e75d0dc6a780a40b0068082f35b43b20d08bd5b42906022e0b86b40f020152c7504eaa209aec41b1e9826c1f052b1202b2fc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3638 : ℕ := Short.expand stream stride rawCell3992
noncomputable def rawCell3993 : ℕ := by
  run_tac
    let w := short (thin 40 0x91b2a0efc528a60ac18295724d29543851da0d090fc6bd462d46471ac89375490ceb2047d70f30835ef10cbda20241ed7c32babc1eb5b03ceb01b8d4701483600d0c05e6a887641a117af6852032bf40351680c11704835a0baafc09139836add0098ea0155440b5d88023d300d83e05d62401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3639 : ℕ := Short.expand stream stride rawCell3993
noncomputable def rawCell3994 : ℕ := by
  run_tac
    let w := short (thin 35 0x126b288910ae3bf1442982b660a558934a6d0e1556834143f1aa88e35a823eb87bc40af6880907b598caea907ad700f3ac46e35a405202803418179a9a1d905845eaba1480eae306157e0d89cc1356e828c230617f2088100ae63a81755102d7620e0f4c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3640 : ℕ := Short.expand stream stride rawCell3994
noncomputable def rawCell3995 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x11000000000000000000000000000000000000000000000,22), (0x140c00220001b04ea00b800040000128000000604000b000000011d9c09,24), (0x93cb89eb79060581ef31276f4c346cb800b0000000000d80070027b8788301400880800001e04c00,25), (0xc4a76db960869000017805002a55400000000000000000382512e149793d0163d8b55727a2c76795,26), (0x93a6009f914a4988a15b5d219bcad02d5749,27), (0x30030a000080034004c00000000015900360058050001e700000000000000,28), (0x2f2494e4d8b382500000000000000000000000000000000000000000000000000000000000000000,29), (0xaec3cf2ae8ca7ad3873223648039157fa14a5255e592216811d6a6f0471477af38f7942df4f8f0a4,30), (0xe835c8c70d2f3c938a7e88fc719383,31), (0x580150340020000000000001b000000000000000000000000000000002e000000000000000000000,32), (0x32060001000000000f001653732070000501c0020000740700000100010000000000002a000800,33), (0x64001814003c000023c000060040070000181400000206c0078000080e004000a8000580005029e,34), (0xd1400a8000000002000453e0c6802000180c800700400aec1400000e8000a800007001000203801a,35), (0xd56ec26546002c04df8c761c000292b6120e83a0,36), (0xea1d210ede6a3afb96bbd044031fa0a800000000002160000e5108ad00000000000060001c208008,37), (0x48eef61ee90067e000086175ab6f91a4351156fc11e42201dda29d46dbd6aadf9860eddb01cdc966,38), (0xba660c36f9853a2acb62831bee85a855fb388006f1d085b9722a4e10fa5eab802e02983b568980a8,39), (0x335a63566b3777a06d87d6547eb3b09d6aaa1968934e934c11825991985a44b0e0e18c2f586f62f8,40), (0xc8a741d1987b960cf0bdd9603dab438503da340736ea81564ece9b8039b9e7ba65f501052d38a9a1,41), (0x92521b839d2df1a23404b4c24f5f9b37bd8b8622eb1d5e79747edc7489b571d79bd4e9b980a626e8,42), (0xde684116fdb18529dc63cf6f9732a6196080c44300000000a09acd20734167bbd82404f02d42c9cc,43), (0x1a5bc065bc8a580c080294e89a14a8d2b05e9522e12201b5af46365cb0ec78994cf,44), (0xa00000000000000000000000000000000000000000000000000000000000000000,57), (0xe804000fc03b6adc3eda44bcdf0378000f3001a0c2b80836830ebd6f0000000000000000000,58), (0xa1140e535570c4bc93b5c6ac0c310831b7d0f9bd08fa41377541c43e55e058000000000000000000,59), (0x780802bea0b0809e007401e6d9db9df5b1cae443b0094c0615b7742ed7c06a00b05e00a00194032d,60), (0x3628800040000700e93cfda0200022417b813900000a00cf280a6070c00680005a28052a0a8000,61), (0x4b6d6e8f8c24050001d038007a4c05001c,62)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v354 : ℕ := Short.expand stream stride rawCell3995
noncomputable def rawCell3996 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 1608)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3641 : ℕ := Short.expand stream stride rawCell3996
noncomputable def rawCell3997 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1265)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3642 : ℕ := Short.expand stream stride rawCell3997
noncomputable def rawCell3998 : ℕ := by
  run_tac
    let w := short (thin 10 0xa60a18caeae80a43300684d5c60d308c1a5fc82abb10687a600b07c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3643 : ℕ := Short.expand stream stride rawCell3998
noncomputable def rawCell3999 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 286)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3644 : ℕ := Short.expand stream stride rawCell3999
noncomputable def rawCell4000 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 3999)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3645 : ℕ := Short.expand stream stride rawCell4000
noncomputable def rawCell4001 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 290)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3646 : ℕ := Short.expand stream stride rawCell4001
noncomputable def rawCell4002 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 4001)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3647 : ℕ := Short.expand stream stride rawCell4002
noncomputable def rawCell4003 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 295)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3648 : ℕ := Short.expand stream stride rawCell4003
noncomputable def rawCell4004 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 4003)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3649 : ℕ := Short.expand stream stride rawCell4004
noncomputable def rawCell4005 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 299)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3650 : ℕ := Short.expand stream stride rawCell4005
noncomputable def rawCell4006 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 4005)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3651 : ℕ := Short.expand stream stride rawCell4006
noncomputable def rawCell4007 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 488)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3652 : ℕ := Short.expand stream stride rawCell4007
noncomputable def rawCell4008 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 4007)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3653 : ℕ := Short.expand stream stride rawCell4008
noncomputable def rawCell4009 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 595)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3654 : ℕ := Short.expand stream stride rawCell4009
noncomputable def rawCell4010 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 4009)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3655 : ℕ := Short.expand stream stride rawCell4010
noncomputable def rawCell4011 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 608)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3656 : ℕ := Short.expand stream stride rawCell4011
noncomputable def rawCell4012 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 4011)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3657 : ℕ := Short.expand stream stride rawCell4012
noncomputable def rawCell4013 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x4ce7112ec57772bedc635984d0984476005000000000000000000000000000000000000000000000,22), (0xbe2a7ecec4ab9d9b7a01159bb1bdce6f3c016d300916066d48b381154e50f6c5,23), (0x1a002400028220600b8000b0000f28000000905400680073f31165419,24), (0x4a18629243c4a8b94ddac83e32801c800200000000005000200229c38d905c00201a00000f03c00,25), (0xc055c52e185efa0d7bc7585def73407e01a03663cf9e9b3e5e7090485ca2d236641421c1ba4ada2b,26), (0x14b91d5c6e727e852561163e5794944ab232a,27), (0xa00398000070004004c0000000000f700220038810001d100000000000000,28), (0x4f1d31673cbf1c100000000000000000000000000000000000000000000000000000000000000000,29), (0x2992bbef390bea918a5af11afeb9646a0f8540a5f11ee1897d0195e67463776fcde5d673df37147e,30), (0x701b6863a55842173e8f18cf986902,31), (0x980040300028000000000000e000000000000000000000000000000003c000000000000000000000,32), (0x28080002000000000d00350ce8c050000e00000600004403003c06801e0000000000003a001800,33), (0x6800e83a006000002750000f01400c0000d82a00001b04800000002820005c0058014d000090308,34), (0x9a0008800000000d8012755576018000260e800f060000200900000a0000380000580b001e0f0010,35), (0x70d80f60f4000322104f383a040100824e0881e0,36), (0xe9d6b6a021c5046e893dbe1a0006a02800000000001d900004e209698000000000000000247c040f,37), (0x143c8d5a8206da80000a6ebae507867e2ba47b933548946963ef5d53f684eafd30c5dabef54b0344,38), (0x635e039d701178c7e891d8741449f0aa24b100189fb6e9f0e15a0cd63bb91641736dfc1019db00a8,39), (0x1577324a11e58d64631b1839575a76890cc8e02134794c2680f5f85d60da16943121d71bd764b164,40), (0xcbda683d0191e7a9b98821e203e22575803285db0a81cf26475272e5b1091b8ba9f49ba254999e8f,41), (0x2b775300144fa6bf3805f240d8dce51551c98c70a5657e643179b89e86562c15124566e417368f90,42), (0xeb0db379274130bef99ec304d23513905334204900000003001c2b404b8c7813110c11a808bbb9e3,43), (0x1db386bd88e282e0411b0de48c3fa9412e19915f260982a748995ba9a1905bd5a4,44), (0x100000000000000000000000000000000000000000000000000000000000000000,57), (0x88260023c062faf976a3456f1a808d001dc001808a5e09b16fbbd4568000000000000000000,58), (0x465c00b72e536fd29c58b604a73571c9790901eb9ebcd3d3094c9d555d8070000000000000000000,59), (0xc82e0ebb4062c01d017e029615c3479c129a5705182175df895e8b0e79c08001a02c8061c1ee00f4,60), (0x114600007800058188c8ee002c002c407c8042000006800e4028904640d5400000a603d2018000,61), (0x100341c04c010440a059b231cf943012558153000105c00c4c40e801c,62)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v355 : ℕ := Short.expand stream stride rawCell4013
noncomputable def rawCell4014 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 1601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3658 : ℕ := Short.expand stream stride rawCell4014
noncomputable def rawCell4015 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1260)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3659 : ℕ := Short.expand stream stride rawCell4015
noncomputable def rawCell4016 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xe8d81064fa733a881d85e6565017b122c0d000000000000000000000000000000000000000000000,22), (0xddea6e9489a3aded0da5ea5009030a51fa9a922d97874d9d62199cf339667755ec,23), (0x3c0f002000028c0a68018000e0000d38000000f07000880038671aeb802,24), (0xf457c40d7a55c234eca69d507b6a58a801400000000004801a000b438cd307000981600000e06400,25), (0xa19c9b2390f9e0e756fb778ef33005cc16e91eac02ab780294dfc6a79d3416a8e46105f86b038db,26), (0x1831cdc5b5ee28a8688b028c5ab28fd053199,27), (0x120008a00017000e006400000000000d0036001ce700007a00000000000000,28), (0x2445c3595260d9500000000000000000000000000000000000000000000000000000000000000000,29), (0x3e3563e5289210f706b5e7538beee4bcbd663858f12e8a47752472e54812527abb0c47143804c513,30), (0x38371e46e96e198cc9292aab268ad5,31), (0x3800b02800f0000000000001b0000000000000000000000000000000038000000000000000000000,32), (0x1a0c80150000000017002cdc56006000030100074000781900180f000700000000000004003c00,33), (0x64005838001400002520000806c0030000d01800001200800b8000982e0004005800bb8000681c0,34), (0x55c006000000000a00149b65d18360000e088014074008ec08000003800010000048070006098002,35), (0x4d343c2932000f819f064db40a03bcf44c0780c0,36), (0xc244f93f72f5b1b793c9150e0c772010000000000013c0001908bd0280000000000220000d4f6801,37), (0x683acb67100143c00018b6f47ef6211d19b3dc733433bc0af8d72d032099da735326c1759ea2f635,38), (0x35dc079622db40f3494adc2e440396bc8afe000e1af3ee568771234a96f0c600d98a361d481d83a3,39), (0x40d7953f6e6874f1c335bec4e229577ad75bab746e6f889858e6a52c45b6b25a28c1655cc13f1684,40), (0x14d0e778bc9e4367375ba556074fd74a77a3edde4422ac8446eb4a732518689f35f280b76c6da9ab,41), (0x52cb5c0110ca12e22018635acd93a70cd6ba236d12303cc46a5766ecb1b1c15053c8b79542993994,42), (0xaa6d126487e4b53e86ebe43ca3be560237929a5300000002007dce00092f56cb8e0c129816a9e665,43), (0x1142ef684d4a681e09e2644d46614c56d8c8550bc77bdd2912896bebd8120ae0669,44), (0x1300000000000000000000000000000000000000000000000000000000000000000,57), (0xa02a005ae04b027ead036c22df0248003d8003c05a4e0a56ad8b7be78000000000000000000,58), (0x36fc0932627bee01e8de884691237109359c6f14c11615e99e75d61f1ca0d0000000000000000000,59), (0xc03a08a78039c00781830044314615d47749054f802ed66a35cb2d349b40bcc0c02580240077020d,60), (0x235c8000a8000303730840f0480085c0ec017300000081fab026f062c085400020c401f6090000,61), (0x45ce80740f0580f0501306809bb1d6d740e36402b800c05400613c05000b,62)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v356 : ℕ := Short.expand stream stride rawCell4016
noncomputable def rawCell4017 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 2298)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3660 : ℕ := Short.expand stream stride rawCell4017
noncomputable def rawCell4018 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 1600)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3661 : ℕ := Short.expand stream stride rawCell4018
noncomputable def rawCell4019 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xa62d5cc4be3b4a914588836e777a0edc405000000000000000000000000000000000000000000000,22), (0x2549c9f2bbbc392c864c4d9f56e626f15801c508e8b376cba6482722b48af4629747,23), (0x2819002000019b1bdc030000e8000c00000001403800e8009b34660ec03,24), (0x2cd0c3f2579f8867d332f7569ce8b76801c000000000078005002202403b05c00281a00001a04000,25), (0x5c4edd46f0d8c00dae132c806a24a07501bee68b97540d9cfbcc898ad66eaba3e446c87ce835a5b0,26), (0x3a013799d9a644949fa73bb0f7958746803b,27), (0x1b002c90001a0002001400000000010a002a00602900017680000000000000,28), (0x1b6cb1d67784f8f00000000000000000000000000000000000000000000000000000000000000000,29), (0x84313166fa10d6ce9a3ecea9c95f6c94060a674db18afdd0a5aecd9b2b4a45e847e8c59a0e5905eb,30), (0xc023bb6911c96463a9da0d1b00e72b,31), (0xe801b02000c0000000000000b000000000000000000000000000000000a000000000000000000000,32), (0x24030014000000000e002a2e8e605800030100054000141b002207801300000000000022004c00,33), (0x1c00181a0028000017b000120780090000c8180000070300028000c01c002000c000708000182a5,34), (0xdf400e800000000180167823850040000003001a070002f41300000900009800004802000a02000d,35), (0x9d9008ea2900334d3163045c008117d8f80e0300,36), (0x4c8332bdf028136ed66e2d9a0698e0c80000000000197000138338cd000000000001a0002fb8e40b,37), (0xbe3a0266a106fae0000d93e6b01aaee210f5c9c52e9d1a3e4b0583c15fc8afb62da0bd1d97af216b,38), (0x13a6053990185d6609fa909fe691a3a5356f0001eb5c207984f19db43f8f94001e76484f847c8085,39), (0xb677572d8123678891080ed325de3b622fe0e60d4c16c7cebbecbd9ce3246b0a7616d7b9393af2f1,40), (0x99bc712936490a6bc3afe1999f3b31466e3d534c6cea55e528bee99a977cf4230f3ba1aca01a944b,41), (0xeed6098098c350c39c05aece37f35a7bc7e6d406d74a92ac74e707edbcb8cdeda3f260f25cba7b8d,42), (0x9da02067c9ab9a1c5818b59c8a18d8c4ca8b408b00000002c09d26d01583eca0372c1780395980b5,43), (0x5830b744acf28180a55b5be5f36fac55186d8048c3fa0a93cf4998c8c061d31715,44), (0x400000000000000000000000000000000000000000000000000000000000000000,57), (0x2db60b81c005800005e8b4881e2fc6902f30033a0012052800e069778573f0000000000000000000,58), (0x80a20f55e0ec2a71dc3ad2f477cdd7c703bf098bb986e61acc46e83f092001f48510b0bd9fa9a06f,59), (0x823805c1202141a8821e027a89f871dd1ad2c4dcc0105e2780b172fc91e0e1c09029801e408c0342,60), (0x70381800a06ce60bf674deb52008002001ca038906d22f038ea025a00b0068c0004cd904c20f01e0,61), (0x1f0c06dd60000a064040680e02c11c18bcd801925c09483880463d13480a8402,62)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v357 : ℕ := Short.expand stream stride rawCell4019
noncomputable def rawCell4020 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 2298)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3662 : ℕ := Short.expand stream stride rawCell4020
noncomputable def rawCell4021 : ℕ := by
  run_tac
    let w := short (thin 40 0x8cf2a05305299d0ac15b1572d629533e51da41090dcebd238d4688dac89cb5492ceb279843004dab5f010cbc1a02195d7c371abe0290b401a10409d46153ab442b5c03eea891341a1bfaf533603045c030d680cb610495e20bab6c09149836b230087a601307c0b005142cc300c0a45580d8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3663 : ℕ := Short.expand stream stride rawCell4021
noncomputable def rawCell4022 : ℕ := by
  run_tac
    let w := short (thin 10 0x19d0a18dc6ae0a9d72215acea7a0d30241a61082a00a2e9986008148a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3664 : ℕ := Short.expand stream stride rawCell4022
noncomputable def rawCell4023 : ℕ := by
  run_tac
    let w := short (thin 35 0x12432888a8ae14c1446742b656c558b58a6ccf955690414373aa911b5abcc2187c040af06808657598dc6a980a4310068450275a054ea210ad580fba9a44d0586feab4cd80f53d0615b60d8a4c13591828c0906184208aec40e1e9816c1f02c0145e330c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3665 : ℕ := Short.expand stream stride rawCell4023
noncomputable def rawCell4024 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x31a47ceca4894cd9e54e58e41a1e3908c05000000000000000000000000000000000000000000000,22), (0x5505ca6a00df4cdce4dabdd99b974af30a45cdea7819eaec9685ae3ae350d030b2893a489d,23), (0x2804000a00015917240d000050000e48000000d054009000920ced8740b,24), (0xa99e91d515423286693d9815b4e1d42001e00000000008800700151a0fa803800280a00000d07800,25), (0xcdea50b6da004201013d8acc7997a022c07c5b560209730e342e584a988b305061edd843cd10b87d,26), (0xd40e5d9eae18309ecf84973256eaa265f827,27), (0x19002380001c0008004c00000000008a0016002d6300006a80000000000000,28), (0x2c4b363c6288cc700000000000000000000000000000000000000000000000000000000000000000,29), (0x6d8a946a2e2784b5e9c71aac3c8d8670ed2c952281b2fc2f2b10b45087c78a2598a39062fdd9d55e,30), (0x10225f464264105b4e58d9cd0950a7,31), (0x58007074004000000000000140000000000000000000000000000000008000000000000000000000,32), (0xe0c000a0000000013000bc5a90000000083200080003405001e02000d00000000000038005400,33), (0x1400003a001000003840001305000c8000202600000c05c00900004834002800b800c70000a014e,34), (0xe2c00c000000000b80093e8bb302e000000e800903800bcc1900000d0000400000281d00280b0008,35), (0xba3247374c001391674585400902de0ec60a00c0,36), (0xa41891969b43173883a37bf8018ac078000000000019500015ece4c180000000000140002d712c0b,37), (0x4c9d36df070272a000184ac67f14ed97361ae88661dd9826458ea6ab82fb8182cf3a2540e677e348,38), (0x99a0094c01610b825879be9548e3742de391800956113bc60ee065a9a0735c812632d740857202c8,39), (0x4be6733c785a7aa793590d19df75a579e808ca28b7b531a5ef47b5a1606ed9d2494b3025e440a06c,40), (0x5d477931f3a2313eedd7e59170155d5389e593d1e59e145a867f882633426bee8ef54d521cdbc245,41), (0x9915c48033d5d25a281e38a10ba9751cee2c9616711fe06b23eb1f6aa51ad88cc2ce0f5d349cee6d,42), (0xecb681479a2429b35a790c1b4279b06d0407089a06845919a042ce506662bb031900011003c809ce,43), (0x416118dd7bd48180a62f26fb9888256c1f1823650eb9c73e0db1b6d94c1aef7709,44), (0xb00000000000000000000000000000000000000000000000000000000000000000,57), (0x7824001f8086608dd92d9facb78193001830036097a809362649f7a88000000000000000000,58), (0x7f8201e902e8000001c715d3ea01675fa370370645c78a864abe6183b76090000000000000000000,59), (0x1a0078203f009103b70190c41856599fac913d38083481442b177c49a0b5c1106c80b2c03702b0,60), (0x72800000000001747171d000003540b4818900000b8011081dc02e002d000001cc0518000000,61), (0xc6aae08040006b0440e0700603c0d02000ebe1788c0055c1510015000002cce000000,62)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v358 : ℕ := Short.expand stream stride rawCell4024
noncomputable def rawCell4025 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 2298)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3666 : ℕ := Short.expand stream stride rawCell4025
noncomputable def rawCell4026 : ℕ := by
  run_tac
    let w := short (thin 35 0x12bb2889a4ae1829442b62b6db2558c24a698ea159bd41444daa89cb5abde2180add4afde8081eb59c052090bcd710ec8442a75a03eea29134186b1a983eb558806ab50980eb61062ab20daeb413612828bb10607a608d6240e65f816d0502c06c5e36b401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3667 : ℕ := Short.expand stream stride rawCell4026
noncomputable def rawCell4027 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xd844aad157a8a53354f6cb430f7a28ec03000000000000000000000000000000000000000000000,22), (0x41107ab596d07b92333072644f4500480a95eb7d0b2c677751d3d679168b9835e63486b9d0e,23), (0x6c0e00000003bb912409800028000e90000000502400200719c88a2640a,24), (0x94d6b1065dcaa34b003e6812d1aaea7000b000000000010005002e42613906000883400000c03c00,25), (0x66bb9b81b98e4a0619e4297a4c84e0a1c16ced1b9cd7657ac3477d832d6581b6e442b36710929f77,26), (0x1e61f61b22d1c8b57c31b9d98086c1f2b1f00,27), (0x1d0019c000030014004800000000035d002000356f00002c80000000000000,28), (0xe91837226656b3600000000000000000000000000000000000000000000000000000000000000000,29), (0x836829e5fd98a85c662f96da758455e6c79f553a0a2456a3039044d287c4618d94500a9267361741,30), (0xd821ee76d3164b339e2ca65230a599,31), (0x6001300000400000000000017000000000000000000000000000000002a000000000000000000000,32), (0x3808801100000000100027da1de090000d80800380001c0800220e001600000000000006006c00,33), (0x4c00803c002000001ab0000c02c00e000098260000130240038000381000040068007e000028315,34), (0x4b400d800000000e800e21b2bf01200012010008070008400b00000100006000006014002e058014,35), (0x9b92f4686f003b168334055a0603aa39e4048380,36), (0xf6d490cdc49aae4f525d15040f01401000000000002d10000035db1c000000000000c0003839d01b,37), (0xaf0e6969a078fb0001c0bec9c65f5bcc8c30848d58fbe72cece07285913d8a6b649a2e21645bc0a,38), (0x47b20a558c3b4a2c09acde23a660d0cf7ae080199674aed1daab5a973fae0640aa892c28302a813a,39), (0xadaf5c15c7cae8b79580a0707ab0dada9c6be1e7dc88a4c08744f516dc70626e0b791219e52e8044,40), (0x934704d4a39e8ae1dc1cedada541af3315694023c9ab2c9b0f366c90bccd69fd2990a17a0d2c6529,41), (0xc66998291d434a6e0084c484ab0cfde480392270ece1b0ed55f6dbab783a25384d4b4ad1f1a0d2d,42), (0xe6f63ae728de5d73b944133bc1915477708f6a18ab568a29003cc8d0736974a8db5c0e00277390ca,43), (0xb29a1c802c8d63008a9d592f30f6e0f23d9da092cd1cbeba31349b639ab5202b4d,44), (0xf00000000000000000000000000000000000000000000000000000000000000000,57), (0x3808001800f611c479290a78be81c30034e000a06bd001819c1071578000000000000000000,58), (0x1a400ebe8a70000002eb7f788100fa36fba88df9c2118aa23575b05d1320d0000000000000000000,59), (0x34000f00b4c1c900ce054000000000000000006019be0a93822a6bed80c600f01ca0dd803203b5,60), (0x1188000000000039977246000003d40ee823c00000d801ec00420748096c000017003bc028000,61), (0x592d3048064c15000c20201b0740a02000014006b8ac034009f4144000e0000060b8000000,62)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v359 : ℕ := Short.expand stream stride rawCell4027
noncomputable def rawCell4028 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 610)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3668 : ℕ := Short.expand stream stride rawCell4028
noncomputable def rawCell4029 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 470)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3669 : ℕ := Short.expand stream stride rawCell4029
noncomputable def rawCell4030 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x405385285e871734aea510853e5e38e405b78e335574c897a796c300000000000000000000000000,5), (0x2800010001e680a3800003af7800c613347ca472db1bf6565ec6b56b44a904832660ac384a,6), (0xda0a2d6d4f11f2614ade7e92c424000000000000000000000000000e000e07000a00150000000000,7), (0x7a406ea493ec1da578e7234bb1b49857b2299c363db298ece70eb286257a3555a52a256eb1770960,8), (0x58000780000160280c0000000001b00020003a000014,9), (0x3cfc77115dc232f3000000000000000000000000000,11), (0x91aab4e49420819d0768bd58a9d4d98346cf244a63261f4c19e40040000000000000000000000000,13), (0x30cf5e83da6e19c41861d81193c5c269f0858e12dab20e8dc03c9fd1d66b2548a7a3a9f2704f5f57,14), (0x5920337b3d5a0c26089a29d1102d8ff5fc17b801ebdf6236aab63c09001806c00070000010000000,15), (0x38d013cd075ba881afe01bdc8a0781f2fe4955836f934c4599b00a6136171f9419ba88f93a4393,16), (0x514c9793614b4e3aaf49231607021e3061993c036643a7cdc72aacf8828cb4003002898edeb181e2,17), (0x5e012e8140012a049fc0a85029701000d0890ec7f744c2ac8dbf5960561b90126ad529094b413d80,18), (0x7980a2e0e6980170035300016d00100746d7100038019009e00000e0000007000e8000065e2052e0,19), (0x3280f02a000009dfb29a066e5dda7aed59ad32cce141442291c3b61d0a000000,20), (0xe800405c00002c007404003b5b44008000507900c800d00400a01e0e8019c65f325f600000000000,21), (0x7e6413b942abde782d08180122868c2c00ae0000d00000340001c0001800b01e006c00e801c00cc0,22), (0x9a1210c16db0b6c5a3d630acb66520b56d7e58dab04e9d1cedcebaa8c52261b8ba3cd3de7385b3a5,23), (0x582209021230200aac000000000000000000000000000000000000000170011c0d08771469069806,24), (0xcf873848007e6d14eae8d59cd0000000000871e4bf420f0000000000000000060a80143d81100114,25), (0x378b27cb10d2d600000fb81e7308000000000000000000018e864e0037c22dbd140000069d80033a,26), (0xebdf8074f817b39c6fac00f23e1a386f9f91e081aa1bcd562b3a7a9d2478bdc9ae73acc4c836068b,27), (0x35030104207040c4c0c38767c2246050600b0c303248d80d95b18dd5fa8,28), (0x59d57587480e00003400000000000000000000000000000000000000000000000000000000000000,29), (0x1e1d2de50f384a48a3385f6065d75233c,30), (0xa8000020000000003c0002f000000000000000000000000000a8000c8000000000000000000,32), (0x800000796045ef6000000000000080003c00001e0001400000f0000093f68d80000000000000,33), (0x3000007400001b60000020000280000740002c00c00000000004c000380000177000000380002c00,34), (0x355ae11eb0000000000000080001b000001000000040068000241700060003200000500000,35), (0x1640000000000000000000000000000000000000,36), (0x2a000000000000000000000000000003c080017eb71233f783cf2b49531c1000000000000000000,39), (0x5648,40), (0x4c1a92f4ea5c4002e34f78e846f03e53375fa20b18e724d2c380000000000000000000000000000,41), (0x2200000002459b98000000000000000000000000000000000000000000000000000d00360002d1,42), (0x2200000c0001aee3bbf18006800000000,43), (0x40000000000036000000000000040000000000000000000000000000000000000,44), (0x1800000000000000000000000000000000000000000000000000000000000000000,57), (0x1e001340000006da3a41da00001a00369001c00684002d69415b040000000000000000000,58), (0x3c78000000000000023e689c1080001bf9c46d5d980e8353d0380000000000000000000000000000,59), (0x9b000000000000000000000000000000000000000000000000000000000000000000000000000,62)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v360 : ℕ := Short.expand stream stride rawCell4030
noncomputable def rawCell4031 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 4030)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3670 : ℕ := Short.expand stream stride rawCell4031
noncomputable def rawCell4032 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x1921e9f3686f174656a4f8e027b96f3c00000000000000000000000000000000000000000000000,22), (0xc1bd91956f04077061d1ce99cdfd1f37ae6dc848415cc197d5e6facb42a0d065eee2c49ac,23), (0xd97590000000,24), (0xcd0000000000000a1c158e6f9854e628000000000000000000000000000000000,26), (0x1f800000000000000000000000000000000000000000000000000000000000000000000000000000,35), (0x1be8166517720202c9d14e000020,36), (0x37a000000000000000000016e0f11d00000000000000001efb0c1c,37), (0x18002001c001e000c0000000000000000000394e5000000000000000000000000000000000,60), (0x600120038004ae0048000000000000d801700160068000000e003c00540090000002c00310000000,61), (0x28000e0006000008000c0036a02c1c04c1801012000003800000000d8008001400037a0000005c00,62)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v361 : ℕ := Short.expand stream stride rawCell4032
noncomputable def rawCell4033 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 4030)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3671 : ℕ := Short.expand stream stride rawCell4033
noncomputable def rawCell4034 : ℕ := by
  run_tac
    let w := short (thin 10 0x236651ba8cae7cd97300d2cc278ad0dd15a1ae2aaca2568874a0b4a941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3672 : ℕ := Short.expand stream stride rawCell4034
noncomputable def rawCell4035 : ℕ := by
  run_tac
    let w := short (thin 10 0xa28a1bd894e7ef2b300a54c5775d0efeba1fbd6a809ae894b50a1d6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3673 : ℕ := Short.expand stream stride rawCell4035
noncomputable def rawCell4036 : ℕ := by
  run_tac
    let w := short (thin 10 0x1ec4a1a0a6ae1dfd723f7acce520d49c41a91d82b22706922600c8cc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3674 : ℕ := Short.expand stream stride rawCell4036
noncomputable def rawCell4037 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xf0000000000001e0,61), (0xd00200,63)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v362 : ℕ := Short.expand stream stride rawCell4037
noncomputable def rawCell4038 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 4030)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3675 : ℕ := Short.expand stream stride rawCell4038
noncomputable def rawCell4039 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x1c5a0000000000000000000000000000000000000000000000000000000000000000000000000000,58), (0x19bd6916907186d013b,59), (0x1c00000000000000000000000000000000000000000000000000000000000000000000000000000,60), (0x480000000,63)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v363 : ℕ := Short.expand stream stride rawCell4039
noncomputable def rawCell4040 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 4030)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3676 : ℕ := Short.expand stream stride rawCell4040
noncomputable def rawCell4041 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x25b80000000000000000000000000000000482a05c165f5834d08403430e2b800000000000000000,39), (0xc29,40), (0x20547e000000e212bc00000000000000000000000000000000000000000000000000000000000000,42), (0x280056180000cf25f51b000f000090d06,43), (0xa000000000000000000000000000000000000000000000000000,44), (0x1100000000000000000000000000000000000000000000000000000000000000000,57), (0x50160061c0014125e63d190347000b00357002400736006ab19335088000000000000000000,58), (0xf5440980a3100000008d4669db023479aec2a17324df53c23076eb07ce4070000000000000000000,59), (0x283400020007400b801000000000000000000000f00000000000000002400640001000e801400360,60), (0x280000000501400000203208001c0014000c0000c180000050000,61), (0xb0000000000,63)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v364 : ℕ := Short.expand stream stride rawCell4041
noncomputable def rawCell4042 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 4030)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3677 : ℕ := Short.expand stream stride rawCell4042
noncomputable def rawCell4043 : ℕ := by
  run_tac
    let w := short (thin 10 0x228f51c02cae9499732e92cda265d38c4ba75796a3b856a246508ed941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3678 : ℕ := Short.expand stream stride rawCell4043
noncomputable def rawCell4044 : ℕ := by
  run_tac
    let w := short (thin 10 0x1e4e51afc4ae66f972d312ce61a5d5124baa7b96a74a56aa7e509ed141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3679 : ℕ := Short.expand stream stride rawCell4044
noncomputable def wireM26R6S0 : ℕ × ℕ := by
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
    let x ← collect [978, 2298]
    let y ← collect [3861, 4017]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM26R6S0 : Bundle.Follows s 1024 wireM26R6S0.1 wireM26R6S0.2 :=
  Bundle.follow readyGate6 (by decide +kernel) (by decide +kernel)

noncomputable def wireM26R15S0 : ℕ × ℕ := by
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
    let x ← collect [964, 969, 973, 978, 2249, 2244, 2239, 2234, 2229, 2223, 2219, 2214]
    let y ← collect [3862, 3863, 3864, 3865, 3870, 3887, 3890, 3893, 3896, 3899, 3903, 3906]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM26R15S0 : Bundle.Follows s 33554432 wireM26R15S0.1 wireM26R15S0.2 :=
  Bundle.follow readyGate15 (by decide +kernel) (by decide +kernel)

noncomputable def wireM26R15S1 : ℕ × ℕ := by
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
    let x ← collect [2210, 2207, 2203, 2198, 2194, 2189, 2182, 2178, 2172, 2167, 2150, 2146]
    let y ← collect [3911, 3914, 3917, 3920, 3923, 3926, 3929, 3935, 3938, 3941, 3946, 3955]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM26R15S1 : Bundle.Follows s 33554432 wireM26R15S1.1 wireM26R15S1.2 :=
  Bundle.follow readyGate15 (by decide +kernel) (by decide +kernel)

noncomputable def wireM26R15S2 : ℕ × ℕ := by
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
    let x ← collect [2141, 2137, 2132, 2127, 2107, 2124, 2125, 2126, 2102, 1635, 1634, 1613]
    let y ← collect [3959, 3962, 3965, 3968, 3971, 3973, 3974, 3975, 3978, 3982, 3986, 3988]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM26R15S2 : Bundle.Follows s 33554432 wireM26R15S2.1 wireM26R15S2.2 :=
  Bundle.follow readyGate15 (by decide +kernel) (by decide +kernel)

noncomputable def wireM26R15S3 : ℕ × ℕ := by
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
    let x ← collect [1608, 1601, 1600, 610, 4030]
    let y ← collect [3996, 4014, 4018, 4028, 4038]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM26R15S3 : Bundle.Follows s 33554432 wireM26R15S3.1 wireM26R15S3.2 :=
  Bundle.follow readyGate15 (by decide +kernel) (by decide +kernel)

noncomputable def wireM26R21S0 : ℕ × ℕ := by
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
    let x ← collect [2404, 1345, 1348, 1209, 1212, 1363, 1365, 1370, 1375, 1389, 1392, 1402]
    let y ← collect [3867, 3873, 3874, 3875, 3876, 3877, 3878, 3879, 3880, 3881, 3882, 3883]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM26R21S0 : Bundle.Follows s 34359738368 wireM26R21S0.1 wireM26R21S0.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

noncomputable def wireM26R21S1 : ℕ × ℕ := by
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
    let x ← collect [1407, 1434, 1397, 1430, 286, 3999, 290, 4001, 295, 4003, 299, 4005]
    let y ← collect [3884, 3885, 3932, 3933, 3999, 4000, 4001, 4002, 4003, 4004, 4005, 4006]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM26R21S1 : Bundle.Follows s 34359738368 wireM26R21S1.1 wireM26R21S1.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

noncomputable def wireM26R21S2 : ℕ × ℕ := by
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
    let x ← collect [488, 4007, 595, 4009, 608, 4011, 4030]
    let y ← collect [4007, 4008, 4009, 4010, 4011, 4012, 4031]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM26R21S2 : Bundle.Follows s 34359738368 wireM26R21S2.1 wireM26R21S2.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

noncomputable def wireM26R18S0 : ℕ × ℕ := by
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
    let x ← collect [1421, 1418, 1415, 1412, 1410, 1434, 1430, 1404, 1399, 1407, 1394, 1383]
    let y ← collect [3871, 3888, 3891, 3894, 3897, 3900, 3904, 3907, 3912, 3915, 3918, 3921]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM26R18S0 : Bundle.Follows s 1073741824 wireM26R18S0.1 wireM26R18S0.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

noncomputable def wireM26R18S1 : ℕ × ℕ := by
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
    let x ← collect [1380, 1378, 1402, 1372, 1367, 1360, 1397, 1392, 1389, 1330, 1375, 1370]
    let y ← collect [3924, 3927, 3930, 3936, 3939, 3942, 3947, 3956, 3960, 3963, 3966, 3969]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM26R18S1 : Bundle.Follows s 1073741824 wireM26R18S1.1 wireM26R18S1.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

noncomputable def wireM26R18S2 : ℕ × ℕ := by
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
    let x ← collect [1365, 1363, 1279, 1268, 1265, 1260, 470, 4030]
    let y ← collect [3972, 3979, 3983, 3989, 3997, 4015, 4029, 4033]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM26R18S2 : Bundle.Follows s 1073741824 wireM26R18S2.1 wireM26R18S2.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

noncomputable def wireM26R9S0 : ℕ × ℕ := by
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
    let x ← collect [978, 2298, 4030]
    let y ← collect [3872, 3985, 4042]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM26R9S0 : Bundle.Follows s 32768 wireM26R9S0.1 wireM26R9S0.2 :=
  Bundle.follow readyGate9 (by decide +kernel) (by decide +kernel)

noncomputable def wireM26R12S0 : ℕ × ℕ := by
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
    let x ← collect [2298, 4030]
    let y ← collect [3944, 4040]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM26R12S0 : Bundle.Follows s 1048576 wireM26R12S0.1 wireM26R12S0.2 :=
  Bundle.follow readyGate12 (by decide +kernel) (by decide +kernel)

lemma q3537 : Good s t3537 := Bundle.recover ready fiveMask_ok wiredM26R6S0 0 (by decide) t3537 p125 (by decide +kernel) (by decide +kernel)
lemma q3538 : Good s t3538 := Bundle.recover ready fiveMask_ok wiredM26R15S0 0 (by decide) t3538 p122 (by decide +kernel) (by decide +kernel)
lemma q3539 : Good s t3539 := Bundle.recover ready fiveMask_ok wiredM26R15S0 5 (by decide) t3539 p123 (by decide +kernel) (by decide +kernel)
lemma q3540 : Good s t3540 := Bundle.recover ready fiveMask_ok wiredM26R15S0 10 (by decide) t3540 p124 (by decide +kernel) (by decide +kernel)
lemma q3541 : Good s t3541 := Bundle.recover ready fiveMask_ok wiredM26R15S0 15 (by decide) t3541 p125 (by decide +kernel) (by decide +kernel)
lemma q3542 : Good s t3542 := shift hs t3542 36508270593 0x13fe0074e500030024cf0057d7000e0024e800583a001900284c00585e0013003dc90031a5001a0039dd003202001a003de20032040015003e49003333001a003e390032ea000100430a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3543 : Good s t3543 := Bundle.recover ready fiveMask_ok wiredM26R21S0 0 (by decide) t3543 p289 (by decide +kernel) (by decide +kernel)
lemma q3544 : Good s t3544 := shift hs t3544 36508303360 0x13f70074e5000300284b0057d7000e00248800583a00190024cf00585e0013003d8a0031a5001a003e4d003202001a003e120032040015003dca003333001a0039dd0032ea0001003de20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p324 : Good s v324 := Short.verify (d:=stride) hs stream_ok v324 [(0xb000000000000000000000000000000000000000000000,group22), (0x181d000800013854480b800010000220000000101800e00000000e29401,group24), (0x1e7d07f6b28668d9d02b90a5013721f00130000000000c000e00173ed53202000503200001400000,group25), (0xc5af62ea802d300000a2270ae6d6c000000000000000000ec2bd30742f182d0362b2c8f6741bd880,group26), (0xa4649eed723b4c8d23574784d932c5a202f0,group27), (0x500015000180020007000000000023c00160005cf0001be80000000000000,group28), (0x98ee711b888c32500000000000000000000000000000000000000000000000000000000000000000,group29), (0xae64cdc5b83ecfc926b45f56f24e563cfaa6380cabf184a50ae2f44a86ef9b9bd8be8f135e401f84,group30), (0x7814ff20af43a07921cbb5f8e7c8fd,group31), (0x800030340098000000000000c0000000000000000000000000000000024000000000000000000000,group32), (0x1a09800200000000050024273fc0a8000d8280068000600b001a0300190000000000001e002400,group33), (0x5400a82a0008000004a0000e03800e8000303400000e00400b8000a8360068007000ea0000900eb,group34), (0x724002000000000f0011de4d4082a0003a0b80150300074c1d0000038000600000040300020c0010,group35), (0x25ec056a0a001b156ebb7cf20d00fc703a050020,group36), (0x1b4eacd2ad9eadacaeac2d520845802000000000000710000d46d2d0800000000000e0003a42941a,group37), (0x732d8cd86b04d120000c6b40ff649e57ae7833cabb9299d9a88f16be10ddd9168a7838d39bba8c08,group38), (0x207805f19819713b1c2b0989af17d6f51b1f001eda38c702bc2eab4bda250081ded620cc8aa6813c,group39), (0xe4e37961b05c1fa7f458a6db15d3d1d10d51ae8cbcf5a586f6ddeb75f68817bcb51f16a1eb421f52,group40), (0xdb94a0cb58d4087860e67d252cc45e35cb004fcf13ee8c661e2a3c1ea9e087234b0aae25976c53c4,group41), (0x1c25208129d89aec001d28015a0b9bb220d714f863e6ff3216b378fd11fd51a4ddd63522b4eb911e,group42), (0xabbc30bf9225b37a2fb1a83beca4f28db718f9dd00000001c0b5ce805f8c2af72ae007c021d465e4,group43), (0x1df0eafc9d9ac03a0f30afd19e9b19e542ec6dad264f9608b17dba9e10d6d86c2a6,group44), (0x1800000000000000000000000000000000000000000000000000000000000000000,group57), (0xc00e002a20daa67a67ab7d8585003c00159000c097ba0c5eb10adf2a0000000000000000000,group58), (0x5c940b323640000001786a376b03db847cf7056b5e35e89e72424fa2ecc040000000000000000000,group59)] (Packet.join (Packet.add 2 q3532 (Packet.add 29 q3533 (Packet.add 16 q3531 (Packet.add 12 q3528 (Packet.add 9 q3526 (Packet.add 22 q3524 (Packet.add 1 q3522 (Packet.add 6 p318 (Packet.add 1 p319 (Packet.add 29 p320 (Packet.add 10 p321 (Packet.add 2 p322 (Packet.add 11 p323 (Packet.add 25 q3534 (Packet.add 19 q3535 (Packet.add 9 q3536 (partial_zero s))))))))))))))))) (Packet.add 16 q3537 (Packet.add 26 q3538 (Packet.add 21 q3539 (Packet.add 23 q3540 (Packet.add 3 q3541 (Packet.add 27 q3542 (Packet.add 30 q3543 (Packet.add 18 q3544 (partial_zero s)))))))))) (by decide +kernel)
lemma q3545 : Good s t3545 := Bundle.recover ready fiveMask_ok wiredM26R15S0 20 (by decide) t3545 p268 (by decide +kernel) (by decide +kernel)
lemma q3546 : Good s t3546 := Bundle.recover ready fiveMask_ok wiredM26R18S0 0 (by decide) t3546 p182 (by decide +kernel) (by decide +kernel)
lemma q3547 : Good s t3547 := Bundle.recover ready fiveMask_ok wiredM26R9S0 0 (by decide) t3547 p125 (by decide +kernel) (by decide +kernel)
lemma q3548 : Good s t3548 := Bundle.recover ready fiveMask_ok wiredM26R21S0 5 (by decide) t3548 p157 (by decide +kernel) (by decide +kernel)
lemma q3549 : Good s t3549 := Bundle.recover ready fiveMask_ok wiredM26R21S0 10 (by decide) t3549 p158 (by decide +kernel) (by decide +kernel)
lemma q3550 : Good s t3550 := Bundle.recover ready fiveMask_ok wiredM26R21S0 15 (by decide) t3550 p139 (by decide +kernel) (by decide +kernel)
lemma q3551 : Good s t3551 := Bundle.recover ready fiveMask_ok wiredM26R21S0 20 (by decide) t3551 p140 (by decide +kernel) (by decide +kernel)
lemma q3552 : Good s t3552 := Bundle.recover ready fiveMask_ok wiredM26R21S0 25 (by decide) t3552 p161 (by decide +kernel) (by decide +kernel)
lemma q3553 : Good s t3553 := Bundle.recover ready fiveMask_ok wiredM26R21S0 30 (by decide) t3553 p162 (by decide +kernel) (by decide +kernel)
lemma q3554 : Good s t3554 := Bundle.recover ready fiveMask_ok wiredM26R21S0 35 (by decide) t3554 p164 (by decide +kernel) (by decide +kernel)
lemma q3555 : Good s t3555 := Bundle.recover ready fiveMask_ok wiredM26R21S0 40 (by decide) t3555 p166 (by decide +kernel) (by decide +kernel)
lemma q3556 : Good s t3556 := Bundle.recover ready fiveMask_ok wiredM26R21S0 45 (by decide) t3556 p170 (by decide +kernel) (by decide +kernel)
lemma q3557 : Good s t3557 := Bundle.recover ready fiveMask_ok wiredM26R21S0 50 (by decide) t3557 p171 (by decide +kernel) (by decide +kernel)
lemma q3558 : Good s t3558 := Bundle.recover ready fiveMask_ok wiredM26R21S0 55 (by decide) t3558 p175 (by decide +kernel) (by decide +kernel)
lemma q3559 : Good s t3559 := Bundle.recover ready fiveMask_ok wiredM26R21S1 0 (by decide) t3559 p177 (by decide +kernel) (by decide +kernel)
lemma q3560 : Good s t3560 := Bundle.recover ready fiveMask_ok wiredM26R21S1 5 (by decide) t3560 p186 (by decide +kernel) (by decide +kernel)
lemma p325 : Good s v325 := Short.verify (d:=stride) hs stream_ok v325 [(0x2000000000000000000000000000000000000000000000,group22), (0xc0100380002a8394e038000100008a8000001403c00d0000000067d01d,group24), (0x371b3d524b881b7214416425a3551200020000000000b001200178b91b105800080600000501000,group25), (0xb0234a1599de9400009edf60c5c54000000000000000006760cbd4ea28d83ac100349a50d4d10c62,group26), (0x14bb4d6a2ead9eb030c63d15d180b432cef75,group27), (0x1a0024a0001a0004002c0000000000d3003a00010a00004e80000000000000,group28), (0xd2f77c7879a1b3600000000000000000000000000000000000000000000000000000000000000000,group29), (0xaad8f25ba1838753f76fd60968964323eaf24f7e029ab50545c1c1c7f4164f06a5ee1ccab02bcf56,group30), (0x20342ba6b52cb26279a6784a5e5b0f,group31), (0x9000703c00e8000000000000d000000000000000000000000000000001e000000000000000000000,group32), (0x1601801600000000010017a0eea058000501c0054000201500060a80060000000000002e004c00,group33), (0x4c00c8380048000005a0000c0400078000500800001e05400980008004001000e000be000010185,group34), (0xb900098000000004800b649a2e014000280b800002000f4c160000038000d80000101500100d0005,group35), (0xe199214573000e1159990c2601024519b4048020,group36), (0x3cdf1de87b90820c9f1699360e86207800000000001a700018663a76000000000002e000214a300b,group37), (0x85ebae9de2045dd0001c52d14d28c44b6a2800cbde2a579c3376f6812ad11a5cd8aaa899c4ce250c,group38), (0x26440ee04eb31ae9b54f1a0ee73144c90c2c000c31a65d878c556e3a8752960016ab52e207338314,group39), (0x277ad9fda49ca8df182d1ca7592ccb5d033e85ec0ee48326eab8e2278172c9fcda63c4ee16e10ba,group40), (0xa90bbcc9a758e8e1a8c47ea5e508152b1cc75c51294e839ebb117c831ec362d19358097b12a05974,group41), (0x7ed157000f1e1ca8000a03da16719ee03bd77af55b842cd7619e48e829e7b6219b3a378c73d1a61a,group42), (0x8dde87ee770d89cd701041ca19ddd3d7257a13c60000000120b0fb30224f48b850b41ae013718c01,group43), (0xb8a78380ef5a834082cf0c6e17f21f9bb247e6a45cc6971e20585d7ce8a9327573,group44), (0x1600000000000000000000000000000000000000000000000000000000000000000,group57), (0x583a005f40da920150d430333683840036f000e0b1f00ade0ea036740000000000000000000,group58), (0x29280c1875b0000002692646fa006b435109863d5aed836e1bb229e0e340e8000000000000000000,group59)] (Packet.join (Packet.add 4 q3545 (Packet.add 27 q3546 (Packet.add 7 q3533 (Packet.add 28 q3531 (Packet.add 4 q3528 (Packet.add 28 q3526 (Packet.add 19 q3524 (Packet.add 18 q3522 (Packet.add 21 p318 (Packet.add 10 p320 (Packet.add 26 p321 (Packet.add 2 p323 (Packet.add 15 q3534 (Packet.add 6 q3535 (Packet.add 16 q3537 (Packet.add 27 q3547 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 18 q3548 (Packet.add 8 q3549 (Packet.add 9 q3538 (Packet.add 11 q3539 (Packet.add 15 q3540 (Packet.add 29 q3541 (Packet.add 19 q3550 (Packet.add 21 q3551 (Packet.add 30 q3552 (Packet.add 12 q3553 (Packet.add 22 q3554 (Packet.add 13 q3555 (Packet.add 4 q3556 (Packet.add 12 q3557 (Packet.add 16 q3558 (Packet.add 24 q3559 (partial_zero s))))))))))))))))) (Packet.add 16 q3560 (Packet.add 12 q3542 (Packet.add 8 q3543 (Packet.add 15 q3544 (Packet.add 22 p324 (partial_zero s)))))))) (by decide +kernel)
lemma q3561 : Good s t3561 := Bundle.recover ready fiveMask_ok wiredM26R15S0 25 (by decide) t3561 p266 (by decide +kernel) (by decide +kernel)
lemma q3562 : Good s t3562 := Bundle.recover ready fiveMask_ok wiredM26R18S0 5 (by decide) t3562 p181 (by decide +kernel) (by decide +kernel)
lemma p326 : Good s v326 := Short.verify (d:=stride) hs stream_ok v326 [(0x1a000000000000000000000000000000000000000000000,group22), (0x1413003600014ebce008000020000354000000e00000c8000000061500e,group24), (0x90b6c9fd9d48d82ce26b91cde2433d801c0000000000300090028b8709400000180400001d01000,group25), (0x2c627cb04b5b40000149e8a12437400000000000000000618eeb2132c0201cfb39b8fc3201810428,group26), (0x1145c20bc463792807aaf309cfd5e108f07d0,group27), (0x9002c00001d002e00740000000002e800380060750001a480000000000000,group28), (0x4a6de60aa6e40cd00000000000000000000000000000000000000000000000000000000000000000,group29), (0x70ae7ad8117ac22ab6fef7af728738aac3c114b68ce7aef9a0949cc634fa1c16e27b8c8034fb27bc,group30), (0xb011d0c125715390d0783567eee487,group31), (0xb801202400a0000000000000d0000000000000000000000000000000012000000000000000000000,group32), (0x1a060000000000000c001c50bee0d8000782e00600004411003a0d800e0000000000002e007400,group33), (0xa838003800001b6000000300008000601c000018044007800078380074005801408000803c1,group34), (0xa140048000000006800fb0bae5014000340e000b05c003c81300000000006000006017001c00001c,group35), (0xeb64b0eaa1002758d6af944c08007bcdec0082e0,group36), (0xc4ce21173befafb2dfb42bc6013fa0980000000000385000033679ad800000000001a00024405807,group37), (0xf51e5a14fc00aa000013c3f8add2a5ae9027a99cca262414e4269154601a24f093e8bb31ce71ce66,group38), (0x21c0ac753b85e745b7cf5279f21c820dc71001e499261e0e60f920882f1ca0163a03a5ee3d60130,group39), (0x2f4f24c9f4a9845401478a5318bf141704ee9b42c78674404918d1a98430c24ce253b9e92d68a938,group40), (0x6c586d2d9203614a4470958318b2351fae16f9377cad4c052344163a421056bb08c9d42f47b21b1a,group41), (0x7ee7d381fd2a7c9de00e0dcdb6e444c847ed818a4ad91891bbd0aecbf7116a757ec6b455c865286d,group42), (0xcb038d6cf9ec5e0e2a1be67c4430878d04fc1aad0000000060a7bda03a8190e2d098163015101171,group43), (0xa283a10463280060c60779121e377303104cee5cdacd94cd4845ea334a6d67ccb9,group44), (0x700000000000000000000000000000000000000000000000000000000000000000,group57), (0xe006001800132991c62c235de783db003a5000207daa011b2eba24898000000000000000000,group58), (0x8b9000587520000002699b2290823179930c3b0a2f5b79ed8db68745c0e068000000000000000000,group59)] (Packet.join (Packet.add 20 q3561 (Packet.add 11 q3562 (Packet.add 17 q3546 (Packet.add 25 q3533 (Packet.add 1 q3528 (Packet.add 27 q3526 (Packet.add 16 q3524 (Packet.add 29 q3522 (Packet.add 11 p318 (Packet.add 5 p319 (Packet.add 7 p320 (Packet.add 18 p321 (Packet.add 26 p322 (Packet.add 7 p323 (Packet.add 22 q3534 (Packet.add 17 q3535 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 2 q3536 (Packet.add 25 q3537 (Packet.add 11 q3547 (Packet.add 28 q3548 (Packet.add 9 q3549 (Packet.add 13 q3538 (Packet.add 22 q3539 (Packet.add 30 q3540 (Packet.add 3 q3541 (Packet.add 2 q3550 (Packet.add 12 q3551 (Packet.add 26 q3552 (Packet.add 29 q3553 (Packet.add 17 q3554 (Packet.add 3 q3555 (Packet.add 20 q3556 (partial_zero s))))))))))))))))) (Packet.add 29 q3557 (Packet.add 18 q3558 (Packet.add 27 q3559 (Packet.add 18 q3560 (Packet.add 8 q3542 (Packet.add 26 q3543 (Packet.add 10 q3544 (Packet.add 1 p324 (Packet.add 12 p325 (partial_zero s)))))))))))) (by decide +kernel)
lemma q3563 : Good s t3563 := Bundle.recover ready fiveMask_ok wiredM26R15S0 30 (by decide) t3563 p264 (by decide +kernel) (by decide +kernel)
lemma q3564 : Good s t3564 := Bundle.recover ready fiveMask_ok wiredM26R18S0 10 (by decide) t3564 p180 (by decide +kernel) (by decide +kernel)
lemma p327 : Good s v327 := Short.verify (d:=stride) hs stream_ok v327 [(0x1d000000000000000000000000000000000000000000000,group22), (0x2c19000a0001f73b820e8000b8000610000000e0340050000000020ec0a,group24), (0xedee8bfa517604da8dcc76c5a1f22b8801300000000008000f0029dae9a400000900200000c02c00,group25), (0x488c3bd792d06c000076d5655b5220000000000000000025a6738f88c355bafcfcca5e96c099a51d,group26), (0xb7fac94c531e36ae3a75759e0950aa54cb36,group27), (0x1e002a400008003c00600000000000a700320008e700019b00000000000000,group28), (0x71bcc4ec184631500000000000000000000000000000000000000000000000000000000000000000,group29), (0xcb767de36f2d9c12ada19f2e5760c7d997f1d171b37261af804a32eb0cd3abb1c20e10070be5d97,group30), (0x9006299927967d26f742d30948ac60,group31), (0x80018070009000000000000120000000000000000000000000000000002000000000000000000000,group32), (0x6070015000000000b0006a21400d0000783000300006010003007801a0000000000000c005400,group33), (0x64004010005c00000a90000205c00d8000c80800001502000d8000b01c00000000017f0000a0144,group34), (0x7ac00a8000000000800453e0c682c000040380090240011c0000000d80006000005c14000c0f0016,group35), (0xda548195af001f96d07c7df20d81999ee40a80e0,group36), (0xa8c678265d8955684c483454085b403800000000001480000635cbda800000000001a00005cf500c,group37), (0x4b16684f6004a320001ecb6e7558fd8b24635fa150922ef1aabddbcc813dd5d949b65d1e1e601964,group38), (0xf73a0ac9ccba8bc2a1c84cacb899d69beb56000e833b0defc613161bcd7093414be196c6724d034d,group39), (0x407c4dd7428d5026e4294a50b45dd6d9f625c2b4af1d579025566ba54f22f132e54c312586b1fa1c,group40), (0xaa163b1a321843216fa3b07a3a89c9d49dd86476a5e637f12242864e797d0e4d2e69f5265ab35cfd,group41), (0x7d1d3003928dee78501366587a074ac1c532bfa07e89139aac9e6f5320ef1fb1ada5b83eb9bb6dfa,group42), (0x6a3144d2d8803a71531261074759a31f462664e700000001807d4db02d87d95d5744142809577417,group43), (0x2442a79be4f503804bb9c7c56dd7912739b6529067b31de00585605e3a96a3f537,group44), (0xe00000000000000000000000000000000000000000000000000000000000000000,group57), (0x981e0050e07dd6493a423b89e9018d000b0003607c9203628b6923eb0000000000000000000,group58), (0x8f0035cf440000002fb9f9de781b5d53633081e27bbd796cf8ad9268b80e0000000000000000000,group59)] (Packet.join (Packet.add 18 q3563 (Packet.add 13 q3564 (Packet.add 10 q3562 (Packet.add 22 q3546 (Packet.add 1 q3531 (Packet.add 2 q3528 (Packet.add 1 q3526 (Packet.add 20 q3524 (Packet.add 11 q3522 (Packet.add 17 p318 (Packet.add 21 p319 (Packet.add 12 p320 (Packet.add 30 p321 (Packet.add 23 p322 (Packet.add 5 p323 (Packet.add 25 q3534 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 4 q3535 (Packet.add 25 q3536 (Packet.add 20 q3537 (Packet.add 13 q3547 (Packet.add 19 q3548 (Packet.add 5 q3549 (Packet.add 1 q3538 (Packet.add 17 q3539 (Packet.add 26 q3540 (Packet.add 24 q3541 (Packet.add 8 q3550 (Packet.add 17 q3551 (Packet.add 11 q3552 (Packet.add 23 q3553 (Packet.add 6 q3554 (Packet.add 12 q3555 (partial_zero s))))))))))))))))) (Packet.add 18 q3556 (Packet.add 23 q3557 (Packet.add 10 q3558 (Packet.add 15 q3559 (Packet.add 10 q3560 (Packet.add 13 q3542 (Packet.add 3 q3543 (Packet.add 7 q3544 (Packet.add 6 p324 (Packet.add 28 p325 (partial_zero s))))))))))))) (by decide +kernel)
lemma q3565 : Good s t3565 := Bundle.recover ready fiveMask_ok wiredM26R15S0 35 (by decide) t3565 p262 (by decide +kernel) (by decide +kernel)
lemma q3566 : Good s t3566 := Bundle.recover ready fiveMask_ok wiredM26R18S0 15 (by decide) t3566 p179 (by decide +kernel) (by decide +kernel)
lemma p328 : Good s v328 := Short.verify (d:=stride) hs stream_ok v328 [(0x1b000000000000000000000000000000000000000000000,group22), (0x7014003c00037d46e20e8000c0000668000001b0680070000000194081a,group24), (0xd1064a29a1727d331052dd668106443000200000000005001c0028f6c1d507800b80000001600400,group25), (0xa91f772846b44c00020b25d74200a00000000000000000357e04bcd1c99c261fcd10b1a488cd36d1,group26), (0x124ce3aaa7b835fa91aeb02b6412f29026324,group27), (0x12000d800008002400700000000000790028000d6f00001380000000000000,group28), (0x940f43f43952f9e00000000000000000000000000000000000000000000000000000000000000000,group29), (0x1db662354a12b2f2b1c376bb63c79b12b0881556551b8f0bde2936a84d2ad22a55c4ad0e861f55b0,group30), (0x401b61df19e316ddba6df375839907,group31), (0xb001d01c0080000000000000e000000000000000000000000000000000c000000000000000000000,group32), (0x200a000f0000000002000b38e40078000d03600300002401000206000300000000000036007400,group33), (0x2000c002006c00003bb000160280070000903400000302400180008004001400d801390000c8097,group34), (0xee800580000000028008a7838d0360000405001906c00690030000060000d800005c16003205001a,group35), (0x32fbdab551002f6ab82e537208036d50720e81c0,group36), (0xd9240a6b22915dee9d2c363408ca00100000000000329000111707c4000000000000800000ca9c10,group37), (0xeb842a4f330710d0001df6254f685ced8b2568c4a42d82506e69f9bf743b02168a7838d231ec2ac1,group38), (0x57a60c283b81eac65cc90a2f9742e7e232f5800ec06f9860a4c34621dd3c0f00c8fa12a7391d0042,group39), (0x28d0611d223fa0a23c109e0515c0a035601cb820230f481e9594f7c0007b1c7d9a55b56af628aa31,group40), (0x376ce7acb4f586eb336511b187a625c986f64f188dd2623f72cf833ea8755493b98608b0328d02ab,group41), (0xab11718126c2d49648178eb6c78f4158f32362a8aee1d5db2bf0d3c7121660157b75b53a8a10e1ba,group42), (0xad839d9b976cf85e158d497d1cd6cf8b8d0522810000000280b9d1b02307cbb589481d2833080129,group43), (0x9beedb22ed748340443bd379e653988ef7ce5cd4d4dc68e437d96c404f341be8bd,group44), (0x1700000000000000000000000000000000000000000000000000000000000000000,group57), (0x6002080622f69e486edb56901cc001bd00000a75c0d37be6878f90000000000000000000,group58), (0x670c02adbc08000001a4f3f0690121115e85801e2aa05c22cfc000000000e0000000000000000000,group59)] (Packet.join (Packet.add 15 q3565 (Packet.add 16 q3566 (Packet.add 28 q3564 (Packet.add 26 q3562 (Packet.add 22 q3546 (Packet.add 25 q3533 (Packet.add 29 q3531 (Packet.add 18 q3528 (Packet.add 12 q3526 (Packet.add 6 q3524 (Packet.add 18 q3522 (Packet.add 10 p318 (Packet.add 15 p319 (Packet.add 5 p320 (Packet.add 19 p321 (Packet.add 27 p322 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 29 p323 (Packet.add 18 q3534 (Packet.add 27 q3535 (Packet.add 26 q3536 (Packet.add 4 q3537 (Packet.add 14 q3547 (Packet.add 30 q3548 (Packet.add 3 q3549 (Packet.add 6 q3538 (Packet.add 21 q3539 (Packet.add 23 q3540 (Packet.add 11 q3550 (Packet.add 4 q3551 (Packet.add 19 q3552 (Packet.add 20 q3553 (Packet.add 16 q3554 (partial_zero s))))))))))))))))) (Packet.add 1 q3555 (Packet.add 17 q3556 (Packet.add 20 q3557 (Packet.add 6 q3558 (Packet.add 9 q3559 (Packet.add 6 q3560 (Packet.add 8 q3542 (Packet.add 27 q3543 (Packet.add 22 q3544 (Packet.add 12 p324 (Packet.add 12 p325 (Packet.add 1 p327 (Packet.add 20 p326 (partial_zero s)))))))))))))))) (by decide +kernel)
lemma q3567 : Good s t3567 := Bundle.recover ready fiveMask_ok wiredM26R15S0 40 (by decide) t3567 p260 (by decide +kernel) (by decide +kernel)
lemma q3568 : Good s t3568 := Bundle.recover ready fiveMask_ok wiredM26R18S0 20 (by decide) t3568 p178 (by decide +kernel) (by decide +kernel)
lemma p329 : Good s v329 := Short.verify (d:=stride) hs stream_ok v329 [(0x1c000000000000000000000000000000000000000000000,group22), (0x2c0900340002bd2420038000e80008f4000000b07800080000001b0541e,group24), (0x443764c26e6acd60e692e6549f0fa07000f0000000000a800f001ebb293c03400d00a00000804c00,group25), (0x71de6de5fa6c040000eed99d51748000000000000000000edb2887a3a51211e9841ce471323a3653,group26), (0xd6407403e959639ad4ebe5ac9b292a4567d6,group27), (0x15002c70000f002000440000000000b2001e003af900007f00000000000000,group28), (0x3f14633040a04f300000000000000000000000000000000000000000000000000000000000000000,group29), (0x6edd97039b5b08e50bd8e30ee414ed58cc5784b90812c6c6447790672c49adb82a588cb72fc21537,group30), (0x9a6e692a8e51a1d0abf6535b22b,group31), (0x68018070006800000000000070000000000000000000000000000000012000000000000000000000,group32), (0x360c8006000000000300358cf200a0000181e00400006c08000e0a00100000000000001c004000,group33), (0x2800482e002800002850000002400b8000501400000106800280009832002400780176000080078,group34), (0xadc005800000000c8008a7838d0140000e0f00020380001c1b00000500007000005c05001a08000f,group35), (0x337505a9420017a60123bd8603010b0dc0078160,group36), (0x1f74c62f768ed29c2192507801c240a0000000000004c0000cbab11b000000000002600010975c08,group37), (0x7ab64e1b640788a00015595fa29db4da3c009a4189e7db25c6123a5a298b260cacd93e8f80a9cd5a,group38), (0xad1c0166717971d5e5db5d74e125c8662dea000d68677ecfd0a733a183b31c414b140b5ba34e816c,group39), (0xb774bb8b09b4acd9bad52ecf6c1ae82762a02c475b0ce2f9032f4785b396ea3cdeea057c09ab9306,group40), (0x5c15e1ce64d8e9cec3dd70d6bf58384296b86c0375616306c53e31225e69dfa8a2cd0539095e380f,group41), (0x63ddd000de5ae791d004469706a1b9df3627aa9729f1dd44f508a2beba7ee286decd93da0dd52a3d,group42), (0xf13b70d1dd96e2e7b334ce14e90d2129ed27aef200000002a0002e4008c7d72485200c80088860ed,group43), (0x6c4b1e4f3a2903c063df290c2d133534af5806c352ef790f6131160d51743a47c2,group44), (0xc00000000000000000000000000000000000000000000000000000000000000000,group57), (0x3022004a40082f1f0f8a8b948d01970013a002202e220f5c608896660000000000000000000,group58), (0x88b600397870000002c461681e83137a4e99b9ed56fa91360f9ab364fa2088000000000000000000,group59)] (Packet.join (Packet.add 17 q3567 (Packet.add 14 q3568 (Packet.add 30 q3566 (Packet.add 11 q3564 (Packet.add 9 q3562 (Packet.add 15 q3546 (Packet.add 14 q3533 (Packet.add 3 q3531 (Packet.add 25 q3528 (Packet.add 16 q3526 (Packet.add 16 q3524 (Packet.add 25 q3522 (Packet.add 21 p318 (Packet.add 5 p319 (Packet.add 15 p320 (Packet.add 14 p321 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 6 p322 (Packet.add 28 p323 (Packet.add 12 q3534 (Packet.add 8 q3535 (Packet.add 28 q3536 (Packet.add 26 q3537 (Packet.add 18 q3547 (Packet.add 12 q3548 (Packet.add 26 q3549 (Packet.add 18 q3538 (Packet.add 21 q3539 (Packet.add 23 q3540 (Packet.add 8 q3541 (Packet.add 23 q3550 (Packet.add 14 q3551 (Packet.add 20 q3552 (partial_zero s))))))))))))))))) (Packet.add 8 q3553 (Packet.add 25 q3554 (Packet.add 19 q3555 (Packet.add 13 q3556 (Packet.add 8 q3557 (Packet.add 21 q3558 (Packet.add 16 q3559 (Packet.add 21 q3560 (Packet.add 22 q3542 (Packet.add 15 q3543 (Packet.add 23 q3544 (Packet.add 4 p324 (Packet.add 24 p325 (Packet.add 14 p327 (Packet.add 29 p326 (Packet.add 27 p328 (partial_zero s))))))))))))))))))) (by decide +kernel)
lemma q3569 : Good s t3569 := Bundle.recover ready fiveMask_ok wiredM26R15S0 45 (by decide) t3569 p258 (by decide +kernel) (by decide +kernel)
lemma q3570 : Good s t3570 := Bundle.recover ready fiveMask_ok wiredM26R18S0 25 (by decide) t3570 p186 (by decide +kernel) (by decide +kernel)
lemma q3571 : Good s t3571 := shift hs t3571 1142947840 0x1c640074e50003002b890057d7000e002b9a00583a0019002bcb00585e0013004a4b0031a5001a0045cd003202001a0045ce0032040015004b18003333001a0046750032ea0001004b2e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p330 : Good s v330 := Short.verify (d:=stride) hs stream_ok v330 [(0x3660700000000000000000000000000000000000000000000000000000000000000000000000000,group58), (0xf0000000000000000000000000000000000000000000007a612a140e1c811eae412732cf4e2,group59)] (Packet.add 27 q3569 (Packet.add 4 q3570 (Packet.add 8 q3571 (Packet.add 12 q3568 (Packet.add 11 q3566 (Packet.add 25 q3564 (Packet.add 20 q3562 (Packet.add 16 q3546 (Packet.add 13 q3533 (Packet.add 6 q3531 (Packet.add 12 q3528 (Packet.add 19 q3526 (Packet.add 29 q3524 (Packet.add 21 q3522 (partial_zero s))))))))))))))) (by decide +kernel)
lemma q3572 : Good s t3572 := Bundle.recover ready fiveMask_ok wiredM26R15S0 50 (by decide) t3572 p256 (by decide +kernel) (by decide +kernel)
noncomputable def cells60 : List ℕ := [rawCell3840, rawCell3841, rawCell3842, rawCell3843, rawCell3844, rawCell3845, rawCell3846, rawCell3847, rawCell3848, rawCell3849, rawCell3850, rawCell3851, rawCell3852, rawCell3853, rawCell3854, rawCell3855, rawCell3856, rawCell3857, rawCell3858, rawCell3859, rawCell3860, rawCell3861, rawCell3862, rawCell3863, rawCell3864, rawCell3865, rawCell3866, rawCell3867, rawCell3868, rawCell3869, rawCell3870, rawCell3871, rawCell3872, rawCell3873, rawCell3874, rawCell3875, rawCell3876, rawCell3877, rawCell3878, rawCell3879, rawCell3880, rawCell3881, rawCell3882, rawCell3883, rawCell3884, rawCell3885, rawCell3886, rawCell3887, rawCell3888, rawCell3889, rawCell3890, rawCell3891, rawCell3892, rawCell3893, rawCell3894, rawCell3895, rawCell3896, rawCell3897, rawCell3898, rawCell3899, rawCell3900, rawCell3901, rawCell3902, rawCell3903]
noncomputable def group60 : Short.Bucket s stream stride := ⟨cells60,by decide +kernel,directPush (x:=rawCell3840) (by decide +kernel) p318 (directPush (x:=rawCell3841) (by decide +kernel) q3522 (directPush (x:=rawCell3842) (by decide +kernel) q3523 (directPush (x:=rawCell3843) (by decide +kernel) p319 (directPush (x:=rawCell3844) (by decide +kernel) q3524 (directPush (x:=rawCell3845) (by decide +kernel) q3525 (directPush (x:=rawCell3846) (by decide +kernel) p320 (directPush (x:=rawCell3847) (by decide +kernel) q3526 (directPush (x:=rawCell3848) (by decide +kernel) q3527 (directPush (x:=rawCell3849) (by decide +kernel) p321 (directPush (x:=rawCell3850) (by decide +kernel) q3528 (directPush (x:=rawCell3851) (by decide +kernel) q3529 (directPush (x:=rawCell3852) (by decide +kernel) p322 (directPush (x:=rawCell3853) (by decide +kernel) q3530 (directPush (x:=rawCell3854) (by decide +kernel) q3531 (directPush (x:=rawCell3855) (by decide +kernel) p323 (directPush (x:=rawCell3856) (by decide +kernel) q3532 (directPush (x:=rawCell3857) (by decide +kernel) q3533 (directPush (x:=rawCell3858) (by decide +kernel) q3534 (directPush (x:=rawCell3859) (by decide +kernel) q3535 (directPush (x:=rawCell3860) (by decide +kernel) q3536 (directPush (x:=rawCell3861) (by decide +kernel) q3537 (directPush (x:=rawCell3862) (by decide +kernel) q3538 (directPush (x:=rawCell3863) (by decide +kernel) q3539 (directPush (x:=rawCell3864) (by decide +kernel) q3540 (directPush (x:=rawCell3865) (by decide +kernel) q3541 (directPush (x:=rawCell3866) (by decide +kernel) q3542 (directPush (x:=rawCell3867) (by decide +kernel) q3543 (directPush (x:=rawCell3868) (by decide +kernel) q3544 (directPush (x:=rawCell3869) (by decide +kernel) p324 (directPush (x:=rawCell3870) (by decide +kernel) q3545 (directPush (x:=rawCell3871) (by decide +kernel) q3546 (directPush (x:=rawCell3872) (by decide +kernel) q3547 (directPush (x:=rawCell3873) (by decide +kernel) q3548 (directPush (x:=rawCell3874) (by decide +kernel) q3549 (directPush (x:=rawCell3875) (by decide +kernel) q3550 (directPush (x:=rawCell3876) (by decide +kernel) q3551 (directPush (x:=rawCell3877) (by decide +kernel) q3552 (directPush (x:=rawCell3878) (by decide +kernel) q3553 (directPush (x:=rawCell3879) (by decide +kernel) q3554 (directPush (x:=rawCell3880) (by decide +kernel) q3555 (directPush (x:=rawCell3881) (by decide +kernel) q3556 (directPush (x:=rawCell3882) (by decide +kernel) q3557 (directPush (x:=rawCell3883) (by decide +kernel) q3558 (directPush (x:=rawCell3884) (by decide +kernel) q3559 (directPush (x:=rawCell3885) (by decide +kernel) q3560 (directPush (x:=rawCell3886) (by decide +kernel) p325 (directPush (x:=rawCell3887) (by decide +kernel) q3561 (directPush (x:=rawCell3888) (by decide +kernel) q3562 (directPush (x:=rawCell3889) (by decide +kernel) p326 (directPush (x:=rawCell3890) (by decide +kernel) q3563 (directPush (x:=rawCell3891) (by decide +kernel) q3564 (directPush (x:=rawCell3892) (by decide +kernel) p327 (directPush (x:=rawCell3893) (by decide +kernel) q3565 (directPush (x:=rawCell3894) (by decide +kernel) q3566 (directPush (x:=rawCell3895) (by decide +kernel) p328 (directPush (x:=rawCell3896) (by decide +kernel) q3567 (directPush (x:=rawCell3897) (by decide +kernel) q3568 (directPush (x:=rawCell3898) (by decide +kernel) p329 (directPush (x:=rawCell3899) (by decide +kernel) q3569 (directPush (x:=rawCell3900) (by decide +kernel) q3570 (directPush (x:=rawCell3901) (by decide +kernel) q3571 (directPush (x:=rawCell3902) (by decide +kernel) p330 (directPush (x:=rawCell3903) (by decide +kernel) q3572 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q3573 : Good s t3573 := Bundle.recover ready fiveMask_ok wiredM26R18S0 30 (by decide) t3573 p185 (by decide +kernel) (by decide +kernel)
lemma p331 : Good s v331 := Short.verify (d:=stride) hs stream_ok v331 [(0xdef3351dae65ac57db8373f20a000000000000000000000000000000000000000000000000000000,group37), (0x7bbbaa816305c000000700000000000000000000000000000000000000000010a3dc6e52e068d64d,group38), (0x936c0028377c4aecf2ca49f767baeeee88c2001c9c1311dca0254dadeb0f12c00783be2df2b30080,group39), (0x661,group40), (0xc10ee78000008719e400000000000000000000000000000000000000000000000000000000000000,group42), (0x3c00060d0000950a44bc000d00042af6e,group43), (0xe000000000000000000000000000000000000000000000000000,group44), (0xe00000000000000000000000000000000000000000000000000000000000000000,group57), (0xd69403808003b00076d349d5a2078bd801e002a20010002de0035253918d30000000000000000000,group58), (0x40520981be5bb4510848545b59af072b057bbf2c30aa7c62b846475f2b60dc54f5debe2a4663d218,group59), (0xf3c0060280014000800600000000000000000000700000000000000000c003800068008000e00000,group60)] (Packet.add 1 q3573 (partial_zero s)) (by decide +kernel)
lemma q3574 : Good s t3574 := Bundle.recover ready fiveMask_ok wiredM26R15S0 55 (by decide) t3574 p254 (by decide +kernel) (by decide +kernel)
lemma q3575 : Good s t3575 := Bundle.recover ready fiveMask_ok wiredM26R18S0 35 (by decide) t3575 p176 (by decide +kernel) (by decide +kernel)
lemma q3576 : Good s t3576 := shift hs t3576 36508270592 0x10070074e500030013f70057d7000e00142400583a00190013fe00585e00130028010031a5001a002488003202001a0024cf0032040015002836003333001a0024e80032ea000100284c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3577 : Good s t3577 := shift hs t3577 36509319168 0x18620074e500030027c60057d7000e00283c00583a001900284300585e001300424a0031a5001a003db1003202001a003dbc0032040015004317003333001a003e1b0032ea00010042830033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p332 : Good s v332 := Short.verify (d:=stride) hs stream_ok v332 [(0x5000000000000000000000000000000000000000000000,group22), (0x601800160002d89a460900006000090400000140240030000000084a010,group24), (0x20d8631e2a54b5555f2bb2a64874e4400050000000000e000f002b289dee00c00e82200001600000,group25), (0x9622fb09dc71060001bbd267e4bf0000000000000000006df6c2aa38fa6b01efb361f25c5688ec72,group26), (0xdd6e5c390f6e428261cfa11f4926c7b4d575,group27), (0x30008c0000e003c00580000000002d20024005a350001db00000000000000,group28), (0x7482c8472cc472100000000000000000000000000000000000000000000000000000000000000000,group29), (0x3c34c4001bba4fddd449b53026bce1422e7390c073e7ca4ad3e973e54fa27f66b5a345c2540bc83d,group30), (0xb80c48e8907dc6c619698448c5f045,group31), (0x4000306800d800000000000190000000000000000000000000000000034000000000000000000000,group32), (0xc090018000000001e001d7ea82000000080e00200006419000a0e80110000000000000c001400,group33), (0x800180600700000031000050740000000880600000307000c80001834006c00c801970000601e1,group34), (0x3ec00580000000010008a7838d0360002809800707000d200800000a80002000004000000a008009,group35), (0xdcee29d819000e54b8666bba03027462b00382e0,group36), (0x15bb0525c3c12be427ce4dc00b35a060000000000027800002b3c0c98000000000028000285c940a,group37), (0xc4e8704b7607a40000167ac0bcf7862691e5ca41190118f0c17c597279232d4f6c1744ca3a270cf5,group38), (0x40760209822e8f02028c520abbfba0249fea801e757d63f2c1bc87b6c56fa18070c61781271c811c,group39), (0x396a7a37a1b97d8889487acc29276348b2ba0ae395f19db98e692a5f5603f77cb0995d4eb56d5101,group40), (0x7a32c521617b5f50a839006adccbb267b0bd954ae1c513e374cb5a0f74017606ac8c3cdce965d576,group41), (0xbd277701f6c558c368123540d88a4e1528c7509b9e12b74209a89d5d217830f29dda536033a2bb3e,group42), (0x80a5c28e15bc21093630acdb57044ff487764c8100000002600f729045cd56ad1ab805c81a36877e,group43), (0x1210e22005a37814090e09bb3dc2b4f8c6e7a5b2011f19413927b727e7c7cbad48c,group44), (0x400000000000000000000000000000000000000000000000000000000000000000,group57), (0x381a005ea029ba21d97d35f4880093002f9001e0eea4005d4b0d54478000000000000000000,group58), (0x404601ad3ba80000026b2547cd008359169728d738c0a2c0961db05d132048000000000000000000,group59), (0x20260530e02d800a00d004ac2b06ae38659f2e2a102cae6ac57192e928e0b8c0d052a07bc18d0171,group60)] (Packet.add 8 q3574 (Packet.add 23 q3575 (Packet.add 4 q3577 (partial_zero s)))) (by decide +kernel)
lemma q3578 : Good s t3578 := Bundle.recover ready fiveMask_ok wiredM26R15S1 0 (by decide) t3578 p252 (by decide +kernel) (by decide +kernel)
lemma q3579 : Good s t3579 := Bundle.recover ready fiveMask_ok wiredM26R18S0 40 (by decide) t3579 p174 (by decide +kernel) (by decide +kernel)
lemma p333 : Good s v333 := Short.verify (d:=stride) hs stream_ok v333 [(0x12000000000000000000000000000000000000000000000,group22), (0x280a002600008a72b0030000500007d4000000905c00280000000aaf018,group24), (0x5b415162a8b56af5eeedd8b7ae3da0200040000000000980080027aeaacd00c00302e00000e00c00,group25), (0x153c222788dda0000002c9fb6c170000000000000000005e0c351fe9a55e9f8c247b728a098e05c8,group26), (0x1b151ee98dc820056ee8f9d74a800578aaed0,group27), (0x1b001b40001900320028000000000324001c0018a100003e00000000000000,group28), (0x3568e9933d1d67700000000000000000000000000000000000000000000000000000000000000000,group29), (0x2d0de418b7997ba20cbeebb4ad342827200780ee9cb519598e654b73c258c85b11061565da0c2e5d,group30), (0x701b97af7b4d06c08bdbec1560c5ee,group31), (0x7001d02c0058000000000000e0000000000000000000000000000000038000000000000000000000,group32), (0x2e0900080000000009001a7c116098000e80200600004404002807800b0000000000002c000000,group33), (0x2c00f008002400002f40000c02800c0000d80a00001502000b00007836001000b00051800088299,group34), (0x36800580000000088008a7838d0000002e09000900c009d00400000e8000e0000000110014040004,group35), (0x7bab3d75c30011ead70ee4360c0178612a088160,group36), (0x4f877a2eb96016c868c220ba01f5003000000000003cb000120146f48000000000016000127d0811,group37), (0xe31feef95e05ed600012ae2e1e8235b042d88e278ee614bb25ead3ce79d8beb9a1d1703d2e776c54,group38), (0xd35c0b486debd5e7c265e159c559bc548e14801dbb2f871431b702de437c3bc0318b49d771498168,group39), (0x2d97287379070f3de5d8c82ca5681e685394f2bd04cca0e34029db92c96d9da809855d577d78732a,group40), (0x9e79ba5b62d548ef10ee75ea24c1e39ba160d2485fb14434edc69e812239498061d6d83f0f23d103,group41), (0x29a5ec82056138d13406aa3371b929777369d44610a1b702a2b8f2b31a70c3a0665829b9f937f514,group42), (0xe32f2e710ff4b4fa77bec9105ec290ca3cb3331500000001c08e542000d8b904d4e815d01b8d4096,group43), (0xf01981a6900a810040da2e9fda05477a9f903bd1e3419cf0d67729006bb0c0b768,group44), (0xe00000000000000000000000000000000000000000000000000000000000000000,group57), (0x103a0074402c71ed2110dc1e6e807a00355001803f00067a976834d70000000000000000000,group58), (0xded208e431900000035ee3097382fc885e601c5d74bb0f682f1e3bc1aa00b8000000000000000000,group59), (0x4038094f80dd810f0243060741ab1042b22ac5e75004789ae70998733620b000d01e008d008480c7,group60)] (Packet.add 5 q3578 (Packet.add 26 q3579 (Packet.add 19 q3575 (Packet.add 15 q3577 (Packet.add 11 p332 (partial_zero s)))))) (by decide +kernel)
lemma q3580 : Good s t3580 := Bundle.recover ready fiveMask_ok wiredM26R15S1 5 (by decide) t3580 p251 (by decide +kernel) (by decide +kernel)
lemma q3581 : Good s t3581 := Bundle.recover ready fiveMask_ok wiredM26R18S0 45 (by decide) t3581 p177 (by decide +kernel) (by decide +kernel)
lemma p334 : Good s v334 := Short.verify (d:=stride) hs stream_ok v334 [(0xd6da26abd452f0f1634768f406000000000000000000000000000000000000000000000000000000,group37), (0x8d6bdbc8b703c000001a000000000000000000000000000000000000000000354d1c04e72f45e49e,group38), (0x36ce0049b886d465efd396d17bca1d05c1d08018f62be3b0d96ab9b48c7802c0063e94dc28c001a0,group39), (0x28bd,group40), (0x3c3db80000661ad2400000000000000000000000000000000000000000000000000000000000000,group42), (0x220011900000d8875176000b80121ed48,group43), (0x3a000000000000000000000000000000000000000000000000000,group44), (0x1000000000000000000000000000000000000000000000000000000000000000000,group57), (0xeb76010160017200193c0086418e8068017001980022000ca0017beacf8aa8000000000000000000,group58), (0x959c03828a5a199f62c0ba47ef3c6c7b2717958c81ba865d60d468a679802a63b1e92a1bf4eaa880,group59), (0xa5e0f0260050004001700000000000000000000c80000000000000002c005c0000c006800100000,group60)] (Packet.add 4 q3580 (Packet.add 27 q3581 (Packet.add 10 q3579 (Packet.add 3 q3575 (Packet.add 24 p331 (partial_zero s)))))) (by decide +kernel)
lemma q3582 : Good s t3582 := Bundle.recover ready fiveMask_ok wiredM26R15S1 10 (by decide) t3582 p249 (by decide +kernel) (by decide +kernel)
lemma q3583 : Good s t3583 := Bundle.recover ready fiveMask_ok wiredM26R18S0 50 (by decide) t3583 p172 (by decide +kernel) (by decide +kernel)
lemma p335 : Good s v335 := Short.verify (d:=stride) hs stream_ok v335 [(0xd000000000000000000000000000000000000000000000,group22), (0x3018000c00003a43e60b0000f00007dc000000a05c00180000001309009,group24), (0x8242091ca53812618f225f2107e2e76001300000000003801b00396616a600c00700800001305800,group25), (0x50942196c983440000ed2702ec138000000000000000000335ca1eccf4c046db180dce4dd677e420,group26), (0x187a4c42c5b99cea676e5d4349b1c01795755,group27), (0x14000120001b0014000800000000034a00160060cb00000b80000000000000,group28), (0xb194c60d492f4ed00000000000000000000000000000000000000000000000000000000000000000,group29), (0x4870bb837d304535697bd40c270d2191aee01a43655129736321b317e0b79459764e4149fca39ca7,group30), (0xa0213ba242d982297b4df51f5e9444,group31), (0x900070640078000000000001c000000000000000000000000000000002e000000000000000000000,group32), (0x1e0b0000000000001d0008ea7aa090000603a0068000741a00340c800d0000000000000e002800,group33), (0x280048100060000018d0001b0680038000101000001501400d8000103a0058007001b00000d01fd,group34), (0xe8c00c800000000c0015326c1702600018060008070006a40900000a00006800005c13002a058006,group35), (0xdc99baf26a0025c1b2a00e8c0b807c9854058080,group36), (0xcf2c52ddcb3d15754aa403ea0038e020000000000014a00012f61c9e000000000001a0000bc7a40c,group37), (0x8e0590302002dc90000c16b6acb5ea55df646d73ccae18c6b76f8b3caca54766b649a2e0144be773,group38), (0xa63c0ea1ab2a1dd8e2e992b5b1e13b1aebac00109e67006dc54af175b9b1f04187577ac487d983cd,group39), (0xab126daa0fc3f9b0f29a615fe928b7d1a8877b0abafb7678fa8cd7d93aca1b7118533a3ee0d31dac,group40), (0x39047a8b0304badc7a11d88882853b315f6bc30211c5c76e474ca879f5fcaa84cdcc771a91e595c0,group41), (0x53161681ab5697ac0419b4caf7de55a8fa8cac2b165b9c922601c35a2a581ae104a1889f3ab32bb4,group42), (0x86a8e968ceec6e65c54aef9a4196d330b96b626e00000001e0031c402b2b93d28c140d9011a07881,group43), (0x19904dd6750fc00e08a06b01dba38c11a95298e6171dc90bab3c5a57e23e920c407,group44), (0x1e00000000000000000000000000000000000000000000000000000000000000000,group57), (0xa818001220d2e4e40f535e4e078216000f00004092f4025713f3a6020000000000000000000,group58), (0x80f40078c808000001dc0d443f018cccaf99b74c441f1a95078114f831a080000000000000000000,group59), (0xc0020d19805241c0028504379df3d4571121f56178281ce5670cf08c27a02600601d600e410781b4,group60)] (Packet.add 22 q3582 (Packet.add 9 q3583 (Packet.add 25 q3580 (Packet.add 17 q3579 (Packet.add 3 q3575 (Packet.add 20 q3577 (Packet.add 9 p332 (Packet.add 20 p333 (partial_zero s))))))))) (by decide +kernel)
lemma q3584 : Good s t3584 := Bundle.recover ready fiveMask_ok wiredM26R15S1 15 (by decide) t3584 p247 (by decide +kernel) (by decide +kernel)
lemma q3585 : Good s t3585 := Bundle.recover ready fiveMask_ok wiredM26R18S0 55 (by decide) t3585 p169 (by decide +kernel) (by decide +kernel)
lemma p336 : Good s v336 := Short.verify (d:=stride) hs stream_ok v336 [(0xd000000000000000000000000000000000000000000000,group22), (0x40000000208c1080680005000098c000000c04c00400000000f82810,group24), (0x6af59142cb3412046017a81fed4a21a00090000000000d8000000d75195006000703a00000600400,group25), (0x54db3a1b2031a2000374d99d7bec2000000000000000003dfef26c47e4c7cb902d4a944111485f8c,group26), (0xf0a8e519a68ae8f6899d4bc93c6b19c542b4,group27), (0x3001b30000a003a004c000000000163002200098600006b80000000000000,group28), (0xe20f3c488c4eb1a00000000000000000000000000000000000000000000000000000000000000000,group29), (0xa73ad961a3d99000f531a50e9f559070483c40301bb140c26da6eb7bd8b8904924e81b5d51768f51,group30), (0xa0052957312c387d38bbbd2e3cb37c,group31), (0xb001d0400000000000000000e0000000000000000000000000000000024000000000000000000000,group32), (0x36000010000000000900001f36c080000a80e00480001816003c0c800c00000000000000002000,group33), (0x7000602400100000354000100500080000403400000005800980009012004000e80008800018211,group34), (0x5b000400000000078003bcd891026000280b001d070000180c0000078000b800006c0d000a000012,group35), (0xb774692c67001672e699cce00083db931c0b0380,group36), (0xf0de816d03340c97265b5f340ce5e09000000000000230001ebbe1ba000000000000c0001c4a380e,group37), (0x4e5183a2d506d91000180832f7f2e0946e6538efbaba5ae984e6b1bb0944d89f9860eddab66214ce,group38), (0x475a0c467526d1e69c0b995083ddec485d05001eeee50dbd73d0cc14f13d4100b4ead1be95dd8126,group39), (0x6df97a231acbaf9e8f989f752ad8dc19078d7625ea52f915ce7f2181885e3a061cbad7d44cf3e023,group40), (0x1296ddf36618433e42d0be8b7a916c3ce20237cd7e0f89839b470d096035145af4a73d30670ac70c,group41), (0x1d0a2582b5448473b80732f7e3464c3c4da80dbd840fd21f336bdb055cdeda080ba719ce199c8178,group42), (0xf422c471bc5cf467aa2de406d158965d49b6d8bb00000002408b6f203f0cf339d02014001b9de6da,group43), (0x13c72538c4eaa0260331a7a0223e5770e5bcc402be85345246c69b3696e34c865e1,group44), (0x1d00000000000000000000000000000000000000000000000000000000000000000,group57), (0x58020070406ade46cd1ec0f3a701680000c0006020380976711558360000000000000000000,group58), (0x80e609e51430000001438ee026803944f77557b1183855d5f47229e0e34038000000000000000000,group59), (0xb00a06a7a00301cc808803a6d9db9df5b174e443301a103105741f577780d141c0046096c0d403cc,group60)] (Packet.add 27 q3584 (Packet.add 4 q3585 (Packet.add 20 q3583 (Packet.add 2 q3580 (Packet.add 23 q3579 (Packet.add 14 q3575 (Packet.add 25 q3577 (Packet.add 1 p332 (partial_zero s))))))))) (by decide +kernel)
lemma q3586 : Good s t3586 := Bundle.recover ready fiveMask_ok wiredM26R15S1 20 (by decide) t3586 p245 (by decide +kernel) (by decide +kernel)
lemma q3587 : Good s t3587 := Bundle.recover ready fiveMask_ok wiredM26R18S1 0 (by decide) t3587 p168 (by decide +kernel) (by decide +kernel)
lemma p337 : Good s v337 := Short.verify (d:=stride) hs stream_ok v337 [(0x1c000000000000000000000000000000000000000000000,group22), (0x41e002e000067ea180d800020000a640000019064002000000016ee819,group24), (0x19a210248d386602db0a9ee24ab327400060000000000c8011003c31f50504000583200001207000,group25), (0xa1bdc49ef4974800005dac00fd44600000000000000000330951721f49789b05284922b00a7df60c,group26), (0xf6b9ec980461885233d2322c8d61b8830076,group27), (0x600163000040004007400000000015200060025a400015780000000000000,group28), (0xeb5fd43b6dd0ca300000000000000000000000000000000000000000000000000000000000000000,group29), (0x6a4bb50d1dabc33b8071964b59bcdc14af5954d3516d2ae74683bb9ed70833cd9320996cef7b45d7,group30), (0x601dd05d2ea176b3d56bca4f64cc5c,group31), (0x3001e05800b0000000000001c0000000000000000000000000000000010000000000000000000000,group32), (0x200f0004000000000e0004f1b880e8000501e00600001409000203001600000000000012003800,group33), (0x20000828003800001320000b01c0030000b03200001800c00500007032007400e8013d8000c02cb,group34), (0x59c007000000000a000d8aaa898100000007000302800c700900000c80001000003410003a008019,group35), (0xef488950a20009c8142644ae0e01ac761a010000,group36), (0xee96e42df800f0c0cf566df405f860c80000000000037000084a0f03800000000001000014f9ac0f,group37), (0x5ee4bd559a029140000a498bcc6212139c36913a9d4ca143ab4179b5327280d949b65d182fc86985,group38), (0xaa3004e88159032be23abcea4abc24dd5baf0017207c4b75e2364ee6ab768b00f123515965bd0303,group39), (0xb8ce6f3f087f744290abee4497eb77700a22a47a6cdd43581165cb252b857b5e5dbb67d4f7873d11,group40), (0x8a9339c42e0e6c3c3de1e844fa8790c296e3ed2cd6f27863b8bcef389fa9ad4fbd2d13638b1da178,group41), (0xbe9f4e8167b349686019db30997725c5f0de8bb3a0d2fca973e95360e942229f866467e61a12f67c,group42), (0xdaa1458ec853f1662f0848563248692f4434c32300000003202978e061165eab78cc03c00a624db2,group43), (0xd29108b8ece0020058b83d0c64e79d3b847e402538c2e104fcb550843c7879eb66,group44), (0x100000000000000000000000000000000000000000000000000000000000000000,group57), (0x90160064a0d3376dca9802684783ab001cb00360eca20086c32d0c508000000000000000000,group58), (0xe7a8045122e0000003836d40bb015c3c3cb7d408ba0770b4f0e79a4df280d0000000000000000000,group59), (0xc0260f71007f4108812901ec2b06ae38659f2e2a00015400ee103d451a80df814038800140cc8152,group60)] (Packet.add 24 q3586 (Packet.add 7 q3587 (Packet.add 29 q3585 (Packet.add 30 q3583 (Packet.add 11 q3580 (Packet.add 26 q3579 (Packet.add 23 q3575 (Packet.add 1 p332 (Packet.add 13 p333 (Packet.add 19 p336 (Packet.add 23 p335 (partial_zero s)))))))))))) (by decide +kernel)
lemma q3588 : Good s t3588 := Bundle.recover ready fiveMask_ok wiredM26R15S1 25 (by decide) t3588 p243 (by decide +kernel) (by decide +kernel)
lemma q3589 : Good s t3589 := Bundle.recover ready fiveMask_ok wiredM26R18S1 5 (by decide) t3589 p167 (by decide +kernel) (by decide +kernel)
lemma p338 : Good s v338 := Short.verify (d:=stride) hs stream_ok v338 [(0x1a000000000000000000000000000000000000000000000,group22), (0x6c09003a0000ea0f8a020000c8000e6c000000b024001000000005be01e,group24), (0xd7351e160421496f12ac613557d373b800a00000000005801e00175a5a5101400e01e00000f01800,group25), (0x10656f2b09e82400035c2ed058e74000000000000000006ab1299cd3cbd1826ef795f4471dac866f,group26), (0x90cd09216751d504c133ead36525476b6738,group27), (0x7000e4000000000005400000000022a000e00378800003200000000000000,group28), (0xcee86895c4b546800000000000000000000000000000000000000000000000000000000000000000,group29), (0x5b24caabd749c54b623aacf5cd45e1cd33e255a985b8c8de8c0cc06b54b55144a5346639a2715c85,group30), (0x81195de657f1a56f444e448c3f40e,group31), (0xb0012044000800000000000050000000000000000000000000000000010000000000000000000000,group32), (0x260b000b0000000001000bb011c020000e0200004000201700340a80080000000000001c007400,group33), (0x3800700a000c000005e0001505000a8000c80c0000140700088000d820006c004800ca80007039a,group34), (0x65c00b000000000600104f451a8040000209000c02c0039c0c00000c8000180000041a002608001e,group35), (0x697b60b63c0039eecd71ecda0b034493c6028080,group36), (0xee5d3105e2aeaabf0fbd9bda023060d0000000000002d00012346a0200000000000020001ee1900a,group37), (0x3a61d55ae0156f0001236d24d584876cf2ef5d56a9dbcc0de3212f183426dd949b65d186f17318d,group38), (0x38940de8adf14469756f6dfbaf78e4527d22000460b7949ae82c57181d6c7481c2049b4f4d71802e,group39), (0xd17ce0f3587dd051f2daa8cc299028726597fb66629a07ac5e22db7e8f9c14b8eec320a5cefc2764,group40), (0x3f8ae3045eec9ccc358c60ebe2ca5253010589317b2fcc16788ec202cf1130a95083cff1948ec157,group41), (0xd6c5db03cdc7167b200d3208e109cde9f948e947aa63371062a11adc0d60018da6deb31a88b06405,group42), (0xdd5d3ec23dc95687784ac8fbe2d9a61aa270d13700000001e0075bb05745d04d1ae0018001782dfc,group43), (0x9daa730dfba0000c30062deef522614ca474bdabca5c541eb83b86026c1643f87,group44), (0x1000000000000000000000000000000000000000000000000000000000000000000,group57), (0xa82a001a808151b8276c033da5814a00171001c09ea6099a574950670000000000000000000,group58), (0xe60e088bc2980000011a13a43380088237226c24ec8b600ae16114f831a070000000000000000000,group59), (0x880006e7a01480c183c8067cef1ee591c54c3f48b80b2369a857412d51a0b9419046e0a081d703dc,group60)] (Packet.add 16 q3588 (Packet.add 15 q3589 (Packet.add 16 q3587 (Packet.add 7 q3585 (Packet.add 7 q3583 (Packet.add 1 q3580 (Packet.add 3 q3579 (Packet.add 18 q3575 (Packet.add 20 q3577 (Packet.add 10 p332 (Packet.add 21 p333 (Packet.add 11 p336 (Packet.add 25 p335 (Packet.add 24 p337 (partial_zero s))))))))))))))) (by decide +kernel)
lemma q3590 : Good s t3590 := Bundle.recover ready fiveMask_ok wiredM26R15S1 30 (by decide) t3590 p241 (by decide +kernel) (by decide +kernel)
lemma q3591 : Good s t3591 := Bundle.recover ready fiveMask_ok wiredM26R18S1 10 (by decide) t3591 p175 (by decide +kernel) (by decide +kernel)
lemma q3592 : Good s t3592 := shift hs t3592 1141932032 0x17db0074e50003002b750057d7000e00281e00583a001900281600585e00130045910031a5001a004642003202001a0045da0032040015004623003333001a0041fd0032ea00010046320033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3593 : Good s t3593 := Bundle.recover ready fiveMask_ok wiredM26R21S1 10 (by decide) t3593 p173 (by decide +kernel) (by decide +kernel)
lemma q3594 : Good s t3594 := Bundle.recover ready fiveMask_ok wiredM26R21S1 15 (by decide) t3594 p185 (by decide +kernel) (by decide +kernel)
lemma p339 : Good s v339 := Short.verify (d:=stride) hs stream_ok v339 [(0x1b000000000000000000000000000000000000000000000,group22), (0x1415003200032a65560a0000c8000ed8000000206800a000000000d9412,group24), (0x8df79aa00794864011eb3102d60945e800b0000000000d0016001456c22301800e02c00001e00000,group25), (0x872a45e74f9db60000d45a762be66000000000000000000ee0b636d02c7ae0ad36d842bacb4b80e9,group26), (0xc4eed036b15b9de26ad2f3e38e865d88dbb9,group27), (0x10036500000000400000000000003500026007b8600000b80000000000000,group28), (0x7011e593183401000000000000000000000000000000000000000000000000000000000000000000,group29), (0x1a75758aa3becd9af33453db643bc8b8876d829d1936c3a8e6b31eb8e90983dc8dd860f5b8c95f2c,group30), (0x1011cb50ac932159485b9bcce9057b,group31), (0xd001403400d8000000000000c000000000000000000000000000000002a000000000000000000000,group32), (0x32078014000000000f00246f3d20e0000a0300060000441b003403801300000000000034003400,group33), (0x44009006005400000300001303c0040000601a00001306400500000034004000d8002f000078009,group34), (0xd000000000a801a556c5682a000260c0001034002a41d0000060000880000681800200e0005,group35), (0x15d0cb8c16000000000000000000000000000000,group36), (0x59c50ac3bee44538cbb3e0c4028000d800000000001c500000000000000000000001c00000000000,group37), (0x1dfb97f36201b3e0000a2d7762c4e6515eee4a425694a06530c42c60f85dc30947284a5b6d3444f0,group38), (0xcc2c0189953f6f4e191cb2084ba530dc97748007454e53a837156388a31138813bd3d8938efe8137,group39), (0xec238b36959a93b2a0ea823aab87890d82bbe31921a70a2b3566c5203bd735e8f1332b014a35d81e,group40), (0x29c2ec930f116ee4f49a1d8ed3a2f810ccb730db3bf272f795a0bc4ddb5b6c3548f396ec5c851f74,group41), (0xb78150009a621f0950172d294517680b351bb8883ea5449927b9db455c3e056078592916e6b3b54d,group42), (0x5c97b0b0c33da502b767a0595b8badda526b0090000000080654fc00b9b52add4600cc833b8902d,group43), (0x18968be07897a0360c443e36f2c4ea01da49d44b6f59705099f0a3dd9c0ca503dc1,group44), (0x1b00000000000000000000000000000000000000000000000000000000000000000,group57), (0x1a6c018160075c06727b10f666794e10267003a9001601b200b19fcc425350000000000000000000,group58), (0x8334061c2bcf8cab1f3cd99e978c1cc62e58dfa1397620b6a3e3b50060a061d16c5809e238fb6c3d,group59), (0x68c0f02e00500058000001c8dc5cea21b748fce28000001b469c10f138061c09015003441678351,group60)] (Packet.add 5 q3590 (Packet.add 26 q3591 (Packet.add 26 q3592 (Packet.add 28 q3589 (Packet.add 13 q3587 (Packet.add 6 q3583 (Packet.add 5 q3580 (Packet.add 21 q3579 (Packet.add 6 q3575 (Packet.add 4 p331 (Packet.add 12 p334 (Packet.add 26 q3593 (Packet.add 20 q3594 (partial_zero s)))))))))))))) (by decide +kernel)
lemma q3595 : Good s t3595 := Bundle.recover ready fiveMask_ok wiredM26R15S1 35 (by decide) t3595 p239 (by decide +kernel) (by decide +kernel)
lemma q3596 : Good s t3596 := Bundle.recover ready fiveMask_ok wiredM26R18S1 15 (by decide) t3596 p165 (by decide +kernel) (by decide +kernel)
lemma p340 : Good s v340 := Short.verify (d:=stride) hs stream_ok v340 [(0x7000000000000000000000000000000000000000000000,group22), (0x740900340003d2bf5a018000d80005bc000001b03800880000001a67014,group24), (0x312725620f44645f40be85dde1c5d6a80030000000000c00000012c99cb803c00981800000f00c00,group25), (0xee674585d413d0000293cc3161c8c000000000000000003f55ada4c98e27a23bd755aae86e631426,group26), (0x11c268a11620954c6055e8504d83eb1aead00,group27), (0x15001940001c002a0068000000000313001c00787500013280000000000000,group28), (0x19b1dc4451c901a00000000000000000000000000000000000000000000000000000000000000000,group29), (0x1a5487e83e29af82f2aa4a429e664ce4840e80ed697573679c9bad78a216d25aea6dce8ba2805065,group30), (0x4838ac978f7b0a23b7891317ae3824,group31), (0x9800900400880000000000016000000000000000000000000000000003a000000000000000000000,group32), (0x1401800a000000001a0029baf98088000983a00180007805003a01000200000000000028005400,group33), (0x580068020058000032b0001b0480060000380a00001400c00e0000180c0038000800d90000381f8,group34), (0x64c001000000000a8018ef06a800e000160780180500052c1400000c8000a800004c09002c088015,group35), (0xed7bbf180e002f4b9b4ca4b80d024d662c010280,group36), (0x90faa25c8db2615a2aa8c4f40869e088000000000030f000061959c9800000000000e00002de941b,group37), (0xa03412d0f3071f100010482b8ead850bf56a8cbc1e65c705e3471d9e6dc03d103bcd891679dcc258,group38), (0xc5a0a220ac3c974329845032a78a03b42d2000bc4448e5fc932d07dcfc2da8086409bb0687a015d,group39), (0xbf02385f87d66ba61d59aecb1aca61def7ad3b3c29401b3b77963395bbb78d0c9cec53ef34640f18,group40), (0x48d963d13b33c14154dd617c7aa3b7ef80b1279434640a48b94892a0b622ebc37c45b9a5355ddb76,group41), (0xb4de28279bbd99e6c0d5bf076ed0f4c54b328f9c07ca088e2be279e232348875a9e6c33e584566b,group42), (0xa18bd63b4185f532b339033c30b811e5a5cef25200000001a0d41a203e7d7fb4d85c094827e15e0e,group43), (0xf6da35599c420120b3419de4f1993336def5bd6583977574dcac2ec946f38ce5bc,group44), (0x500000000000000000000000000000000000000000000000000000000000000000,group57), (0x401c0078606de3acde221f3d2b80c20011700100e1160c0d8d53c7628000000000000000000,group58), (0xecd605b60e580000002b0ce25003b01651b69c70436c5f5cb0e8ef362440a0000000000000000000,group59), (0x883a082d60260016001401ef3be7a9a660536ec2a83ae2bbb0a43c27c480ba419031602580ee80bd,group60)] (Packet.join (Packet.add 15 q3595 (Packet.add 16 q3596 (Packet.add 18 q3590 (Packet.add 7 q3592 (Packet.add 28 q3589 (Packet.add 6 q3587 (Packet.add 15 q3585 (Packet.add 22 q3583 (Packet.add 11 q3580 (Packet.add 25 q3579 (Packet.add 21 q3575 (Packet.add 23 q3577 (Packet.add 9 p332 (Packet.add 10 p333 (Packet.add 10 p336 (Packet.add 2 p335 (partial_zero s))))))))))))))))) (Packet.add 21 p338 (partial_zero s))) (by decide +kernel)
lemma q3597 : Good s t3597 := Bundle.recover ready fiveMask_ok wiredM26R15S1 40 (by decide) t3597 p237 (by decide +kernel) (by decide +kernel)
lemma q3598 : Good s t3598 := Bundle.recover ready fiveMask_ok wiredM26R18S1 20 (by decide) t3598 p163 (by decide +kernel) (by decide +kernel)
lemma p341 : Good s v341 := Short.verify (d:=stride) hs stream_ok v341 [(0x1a000000000000000000000000000000000000000000000,group22), (0x240a002e00013a2794020000e0000c14000001106400280000000ed701b,group24), (0x844104c09c5475910421748986a8f6000110000000000e80090039e42e3001400602a00001506400,group25), (0x361e8b3782e3c80001939ed147d2400000000000000000172bb5eaa587083aa9e97389864e626014,group26), (0x1812925ad9310ec664c2010bdc210d594b97e,group27), (0x1a003510001e0004003000000000015c00160074ec0000bb80000000000000,group28), (0x1142fcdd8e3fa2800000000000000000000000000000000000000000000000000000000000000000,group29), (0xcb5f8d3539a2178a28ed42a3112a4d5c89dae48959bb8e5267647b6751a6e8bb92b5bd51392b358a,group30), (0x9002d8567d4d40f0c8725d83999393,group31), (0xd8019008004800000000000080000000000000000000000000000000000000000000000000000000,group32), (0x2e00801400000000050035c4f72000000e014002c000040600340780020000000000003c005000,group33), (0x400c02c001c0000375000090080058000502000001a0580040000a818003c00780170000048396,group34), (0x54c00100000000040018ef06a80220003603800606c008100a00000800009000000c03000c0b0017,group35), (0x8d31ea01e4002e3cdfafa9580d02ccb7a60e0380,group36), (0x5a3d6f65456bbbc8d684390c01f840c8000000000019300005c47da4000000000000600022843004,group37), (0x470e2c811003b7b00015a32d25f83a9d7509366eae6ac02156894aae4a0ec336e21b2bf299b09fdd,group38), (0xb1a806644920cfd2c489e2416bee77aa736c8009869f4594a7b206820f2113c09e503df639e780b7,group39), (0x71066b86914f9c4ab5c114fafcf0a4b3d634e8433086e9c3259a12f6dcd3086c67cf86954ab54f32,group40), (0x9bc5ccbbdbd1193492f943cb4761632d0019d2cc0dc13c43880b71a0f99bbf3a9b282c3e2c2b674c,group41), (0xa3b93783b212c46c4c193bf1be0b9ad6ceb519e176368d1c806b00475db4ea21030af75f4b068176,group42), (0x18b179edbd64ecf30e8d3b1b1e057c7632d2d30800000002a0a6ae707460a4de616013881d8a7598,group43), (0x1242c818cdee601001eea119c6468795dc653869c18dd644efd09291df5d78c4918,group44), (0x1700000000000000000000000000000000000000000000000000000000000000000,group57), (0x181a00630015404876a7943b6302c70013900020e3160304af4f0e298000000000000000000,group58), (0xe53409b656a800000131bec8858118e9e91cfa83c9a438559c1178ba3f0008000000000000000000,group59), (0x90300075e0c2412b81280069ea3cb863ec3828fac827276071ebf62551406701001f4031006a8274,group60)] (Packet.join (Packet.add 10 q3597 (Packet.add 21 q3598 (Packet.add 8 q3596 (Packet.add 28 q3590 (Packet.add 12 q3592 (Packet.add 16 q3589 (Packet.add 19 q3587 (Packet.add 9 q3585 (Packet.add 24 q3583 (Packet.add 17 q3580 (Packet.add 8 q3579 (Packet.add 2 q3577 (Packet.add 27 p332 (Packet.add 12 p333 (Packet.add 13 p336 (Packet.add 29 p335 (partial_zero s))))))))))))))))) (Packet.add 6 p337 (Packet.add 3 p338 (Packet.add 4 p340 (partial_zero s))))) (by decide +kernel)
lemma q3599 : Good s t3599 := Bundle.recover ready fiveMask_ok wiredM26R15S1 45 (by decide) t3599 p235 (by decide +kernel) (by decide +kernel)
lemma q3600 : Good s t3600 := Bundle.recover ready fiveMask_ok wiredM26R18S1 25 (by decide) t3600 p160 (by decide +kernel) (by decide +kernel)
lemma p342 : Good s v342 := Short.verify (d:=stride) hs stream_ok v342 [(0xc000000000000000000000000000000000000000000000,group22), (0x6409002e0002f485d60b0000300005c8000001c04c00e800000003c240d,group24), (0x31539113cf2a433309c503f1d956c0000150000000000800070036d30f5302400481800000c05000,group25), (0xa39a062b53724400008879fa6ba1a000000000000000000b43f0552e57512a91aac4fcd4d02d5737,group26), (0x1e24aa45337ed17d3b55a26010378caac9a7a,group27), (0x500391000090036002c000000000247002e0029800000df00000000000000,group28), (0x5c78e3bdf87867c00000000000000000000000000000000000000000000000000000000000000000,group29), (0x3b61172ba121b4392c50bea400b49598a604e3d12494803faec96136a741c423bc0a6655aedd9fc8,group30), (0x783baef58756f2250ef40d6121dbd4,group31), (0x9800d04000d0000000000000a0000000000000000000000000000000036000000000000000000000,group32), (0x30070005000000001d000f7661a070000c00600100007412002003801e00000000000034000800,group33), (0x4400802c003000002520000505c0028000500600001900c00b8000d8140020006800be8000082ca,group34), (0xd24004000000000e8003bcd891034000100f000307400adc0000000c00003800002010002e018003,group35), (0x368d778e73002407934cf7bc04830562c4038280,group36), (0x4970a542d33bd6573885a1f001e7404800000000000f500001019b80000000000002400007ac4c16,group37), (0x25b3e9ca57041130001ce3f43390ed14d0928475df611480090a2c9d8e5d1b568a7838d38ea79f5e,group38), (0x6b0e00d608002aa51e6cc568008d40885170001e096e1bbda49fb422247070016ec2c70bd43b00a5,group39), (0x148c97fb90165305a2ad9ae77c84d3adc69b46034191765844f3fc51f8b19adcd599309c4debe36a,group40), (0x112bc1052e84b2e5a467565a96a99e1c1ab8526b3b38dabb4e2fb717ed3830495d8266cdd4629944,group41), (0x3ce520028914f3823c0d792c3ce064295de455c7568baee852c5518f306a9248fc78ec6a8b890d62,group42), (0x2f223479fa305712774fbb6fc9ae350bd9e628a00000000200602c9000086858bb1c1290043bc51a,group43), (0xf7c0522f686681e0cb61759eb696c11b990da87434b96faadb74e83e469f8009d1,group44), (0x1400000000000000000000000000000000000000000000000000000000000000000,group57), (0x1022001d80a5c20227d39708518316001b300200e87203b3b2c368108000000000000000000,group58), (0xe3b40051c8180000021e45a99d02612265e245ea455987edadf63bc1aa0020000000000000000000,group59), (0xf02206a4e02b408b01a0011615c3479c13c7d705e00f70a4a3db62f9ab60f301d01dc08a816483dd,group60)] (Packet.join (Packet.add 1 q3599 (Packet.add 30 q3600 (Packet.add 17 q3598 (Packet.add 18 q3596 (Packet.add 22 q3590 (Packet.add 13 q3589 (Packet.add 14 q3587 (Packet.add 24 q3585 (Packet.add 5 q3583 (Packet.add 8 q3580 (Packet.add 25 q3579 (Packet.add 7 q3575 (Packet.add 2 q3577 (Packet.add 22 p332 (Packet.add 12 p333 (Packet.add 4 p336 (partial_zero s))))))))))))))))) (Packet.add 10 p335 (Packet.add 16 p337 (Packet.add 3 p338 (Packet.add 5 p340 (Packet.add 27 p341 (partial_zero s))))))) (by decide +kernel)
lemma q3601 : Good s t3601 := Bundle.recover ready fiveMask_ok wiredM26R12S0 0 (by decide) t3601 p283 (by decide +kernel) (by decide +kernel)
lemma p343 : Good s v343 := Short.verify (d:=stride) hs stream_ok v343 [(0x68000000000000000000,group59), (0x88200d81800340038003000000000000000000001800000000000000024006c0002c00a000400200,group60)] (Packet.add 17 q3601 (Packet.add 14 q3599 (Packet.add 18 q3598 (Packet.add 9 q3596 (Packet.add 29 q3590 (Packet.add 30 q3592 (Packet.add 22 q3589 (Packet.add 2 q3587 (Packet.add 1 q3585 (Packet.add 23 q3583 (Packet.add 19 q3580 (Packet.add 5 q3579 (Packet.add 8 q3575 (partial_zero s)))))))))))))) (by decide +kernel)
lemma q3602 : Good s t3602 := Bundle.recover ready fiveMask_ok wiredM26R15S1 50 (by decide) t3602 p233 (by decide +kernel) (by decide +kernel)
lemma q3603 : Good s t3603 := Bundle.recover ready fiveMask_ok wiredM26R18S1 30 (by decide) t3603 p173 (by decide +kernel) (by decide +kernel)
lemma q3604 : Good s t3604 := shift hs t3604 1141899265 0x18050074e500030028160057d7000e00285100583a0019002bac00585e00130045c70031a5001a0041fd003202001a004632003204001500469a003333001a0046d60032ea0001004b3f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3605 : Good s t3605 := shift hs t3605 1141899296 0x18000074e5000300281e0057d7000e002bdb00583a001900285100585e00130045a70031a5001a004623003202001a0041fd0032040015004b70003333001a00469a0032ea00010046d60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3606 : Good s t3606 := shift hs t3606 1141899264 0x13510074e500080017db0057d700050017c10057fa001c00180000583a000900180500585e001200263300323f0015002ce7003192000a002b75003290000f0027fa0031f4001800281e003202000d002816003204001a002b540032a9000700282200321e00050027e50032480002002bdb00333300160028510032ea000d002bac0033b6000d004a870016ab00180045a70012d800170045c700130d000f0046230017b800090041fd0013d100130046320017f600130046310017f4001b00420d0013bb00130046550018260014004b7000235e000500469a001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3607 : Good s t3607 := shift hs t3607 1141899264 0x1e8d00587b00100017db0057d7000a0017c10057fa001800180000583a001700180500585e000a001f5400349f000700263300323f0012002f440031ac001d002d260031a80003002ce70031920012002d540031cd0009002d5b0031ba0012002b890031a60018002b5a0031a5000d002b9a0031db0019002bcb0031f90002002b75003290001e0027fa0031f4000f00281e00320200160028160032040010002b540032a9000300282200321e000d0027e50032480018002bdb00333300080028510032ea000d002bac0033b6001d004a870016ab00060045cd00127c00030045ce0012fc00060045a70012d800120045c700130d0017004b18001a5b00090046750015e2001b004b2e001a8900020041fd0013d100020046320017f6000b0046310017f4000100420d0013bb0003004655001826000b004b7000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3608 : Good s t3608 := shift hs t3608 1141900288 0x17c10074e500030027fa0057d7000e00282200583a00190027e500585e0013004aa80031a5001a00414f003202001a00419a0032040015004631003333001a00420d0032ea00010046550033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3609 : Good s t3609 := shift hs t3609 1141899264 0x13510074e50002001c640057e4001c0017db0057d700040017c10057fa001b00180000583a001600180500585e000d001f5400349f001500263300323f000a002f440031ac000a002ce70031920015002b890031a60018002b9a0031db0005002bcb0031f90002002b7500329000130027fa0031f4000900281e00320200180028160032040011002b540032a9001400282200321e00020027e5003248000c002bdb00333300060028510032ea000b002bac0033b6000b004a870016ab0007004aa80016fc0018004b18001a5b001b0046750015e20013004b2e001a89001400414f00139a001800419a00139700110046230017b8000e0041fd0013d1000b0046320017f6000b0046310017f4001c00420d0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p344 : Good s v344 := Short.verify (d:=stride) hs stream_ok v344 [(0xa000000000000000000000000000000000000000000000,group22), (0x580c00080001f9831a0b8000d0000bf4000000007400e80000001b0c016,group24), (0xd2257a900c2eed21f4c31b6d20f900680050000000000b801b0029c443d200400803600001006400,group25), (0xea57b8a6902cca00015585dac015a000000000000000003f17228ed82159158402246df40a546121,group26), (0x105b81c7dc45e679992ab7a89f25b210df8b0,group27), (0x90000700007002400040000000000850036005e8900003800000000000000,group28), (0xbc644b1c994857900000000000000000000000000000000000000000000000000000000000000000,group29), (0x9ac6cec84d38e2d079e5a0944a5f72b758795328c4d2d93246bd2f70eadb6ab1a0890c993c931492,group30), (0x1c4588baae32ebc931ca140e9a89,group31), (0x3000d06000c000000000000120000000000000000000000000000000028000000000000000000000,group32), (0x2002000300000000180011dbda604800060080050000240900160d801100000000000022000400,group33), (0x60001022007400003d20000603800d0000b03c00001100c0000000d82a000000d801e38000781e8,group34), (0xc000000000a800bbedaa700e000240b000f04c00b701100000e8000c800005c0000040c8000,group35), (0x418f03a3b9000000000000000000000000000000,group36), (0xd90586873a85d3331afa41200a0000a800000000002c600000000000000000000001600000000000,group37), (0x2d8dd7bb08036c20000ba443b170c364016821566f55b9cf1ae73de01282f1997d1f509b110acd34,group38), (0x62a209bfb07c8065575da02205e493d60ef70019269326edac92173e08bb39414890e9898da30063,group39), (0xed44d1df3869926494b6449069342f4f585f32168e8f54e18659d5db2d25deef22b19442667c0a2a,group40), (0x89c267c209ba366f73493f9711a45589422d5e7429e9b01f40d80195dc70cf8410c86e3a1a1a2d27,group41), (0xd249c0800649e2da2403bccad3dc6a1d6d26b19c9207dc12ac7f76342db36a139ca480db46d3798b,group42), (0x33d9491e56ab5c5e6c2293641983d21a934d9e7c00000000a00666704bba9d6d847803a00565e352,group43), (0x3296965b616f03605cab1dd035967cee5863812f12cf3d4deb23dd0e90339a7141,group44), (0xc00000000000000000000000000000000000000000000000000000000000000000,group57), (0x7ea00003a00532055e44465ed790911017a002850036073f40160beb4bb5a0000000000000000000,group58), (0xeb12035a8eb54957bc4a0851b9f1237d76970f227ec812bbba3b2940c4809aa7cb3f13309f73dab6,group59), (0x28da0f024000400e000a0035604fb1c1de6a644310000002c191ed709c604b813002606a816b038c,group60)] (Packet.join (Packet.add 10 q3602 (Packet.add 21 q3603 (Packet.add 10 q3604 (Packet.add 8 q3605 (Packet.add 3 q3606 (Packet.add 19 q3607 (Packet.add 2 q3608 (Packet.add 9 q3609 (Packet.add 14 q3600 (Packet.add 26 q3598 (Packet.add 30 q3596 (Packet.add 30 q3590 (Packet.add 27 q3592 (Packet.add 19 q3587 (Packet.add 26 q3585 (Packet.add 9 q3583 (partial_zero s))))))))))))))))) (Packet.add 22 q3580 (Packet.add 30 q3579 (Packet.add 14 q3575 (Packet.add 4 p331 (Packet.add 27 p334 (Packet.add 9 q3593 (Packet.add 19 q3594 (Packet.add 8 p339 (partial_zero s)))))))))) (by decide +kernel)
lemma q3610 : Good s t3610 := Bundle.recover ready fiveMask_ok wiredM26R15S1 55 (by decide) t3610 p231 (by decide +kernel) (by decide +kernel)
lemma q3611 : Good s t3611 := Bundle.recover ready fiveMask_ok wiredM26R18S1 35 (by decide) t3611 p171 (by decide +kernel) (by decide +kernel)
lemma q3612 : Good s t3612 := shift hs t3612 35500621824 0x17100074e50003002c100057d7000e0026e500583a001900272500585e0013003b550031a5001a003f77003202001a003f810032040015003f0f003333001a003b7f0032ea0001003f0c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p345 : Good s v345 := Short.verify (d:=stride) hs stream_ok v345 [(0x14000000000000000000000000000000000000000000000,group22), (0x7410002c0002e3392a0c800088000b9c000000207400b80000000432814,group24), (0xd32ba201425adaf2a1af4663dcd323400050000000000a0005001368cf1702000500600000204c00,group25), (0xb120d64cb41c54000086e53266f18000000000000000000a6147540f5c08078088f2aab038f1765b,group26), (0x5181dae76800200a8ded3ec254d12ca3e5cd,group27), (0x1c003ab00012000a0054000000000133002c00672d00005300000000000000,group28), (0x1adebb0e88df75000000000000000000000000000000000000000000000000000000000000000000,group29), (0x351878dc0bda5b046f61969103a11adaec7455ba3d89c2570b8c82f53de928fcc0a299933d1a0270,group30), (0xa0017435ec0741e6f8c93163b3e4a1,group31), (0xc801e00800400000000000015000000000000000000000000000000002c000000000000000000000,group32), (0x1c08001e000000000300181164a098000e0060078000400c000e0b00020000000000000e000400,group33), (0x5c00e826000c00001540001c00400a8000903800001d01c0010000f00e0030009000f28000a80c8,group34), (0x38000000002001c05702402a0000c08000f05c001300a0000068000000000181800200b8013,group35), (0x2496b51959000000000000000000000000000000,group36), (0x62f51d98bd05a52c4e470ec80180005000000000001d600000000000000000000002e00000000000,group37), (0xa6b3e92aba0438c00000a3885531851c9e472c74e64e498b08e4620be0c9ce4406799a10d5608410,group38), (0x37760db1632b06580822797738a68ef585d780165ab605c2d5a32b7d31875981c3c65dccc78d024f,group39), (0x38796ae13a4a27b9889ce55095e8c2287a989006353cca0ac8ec4ed7369860935b0cf7bfb140dcc8,group40), (0x1d8c648e3b456c604a51670e6d32f49d09e1e08113b5e2c1e58990b92f139e2dd6b9de19e22b4b74,group41), (0x40230c8059e6b719140494c08aec977a3ce10731eecf0a41984c7717512ae1d9945cb1193388790f,group42), (0x72daf92ea1e311c0d23beeade33fda469a6ec6330000000220e573901828ba1e9a4c0ab82419de34,group43), (0x8627acf5daa000004275f0dd104ba1e09f8b8ec5e836f28af44c33482c18899dc,group44), (0x1d00000000000000000000000000000000000000000000000000000000000000000,group57), (0x625c0401e004740f10998ef272546f180dc000ad0008060560017300817060000000000000000000,group58), (0x6c540ee7ae0047418b41a61c37e5f0199d1073b92c1ac756d04850dabee08318b51020d469c6f171,group59), (0xe8aa0680c0078009801a0008262a99986205d1d598000002a0a2d207da20adc1904c2057411981a3,group60)] (Packet.join (Packet.add 7 q3610 (Packet.add 24 q3611 (Packet.add 6 q3602 (Packet.add 13 q3604 (Packet.add 6 q3605 (Packet.add 16 q3606 (Packet.add 6 q3607 (Packet.add 2 q3608 (Packet.add 30 q3609 (Packet.add 24 q3600 (Packet.add 12 q3598 (Packet.add 27 q3596 (Packet.add 28 q3590 (Packet.add 9 q3592 (Packet.add 20 q3589 (Packet.add 24 q3587 (partial_zero s))))))))))))))))) (Packet.add 8 q3585 (Packet.add 17 q3583 (Packet.add 8 q3580 (Packet.add 12 q3579 (Packet.add 25 q3575 (Packet.add 30 p331 (Packet.add 7 p334 (Packet.add 22 q3593 (Packet.add 25 q3594 (Packet.add 29 p339 (Packet.add 14 p344 (Packet.add 10 q3612 (partial_zero s)))))))))))))) (by decide +kernel)
lemma q3613 : Good s t3613 := Bundle.recover ready fiveMask_ok wiredM26R15S2 0 (by decide) t3613 p229 (by decide +kernel) (by decide +kernel)
lemma q3614 : Good s t3614 := Bundle.recover ready fiveMask_ok wiredM26R18S1 40 (by decide) t3614 p170 (by decide +kernel) (by decide +kernel)
lemma p346 : Good s v346 := Short.verify (d:=stride) hs stream_ok v346 [(0x15000000000000000000000000000000000000000000000,group22), (0x4814000e00012fb91205800088000ab8000000304000180000000b92812,group24), (0xbc94a1f52820e4035339940423a8178000500000000007801b000334a59801000b02000001303c00,group25), (0x75257c99d7aa320002b12bebccd2c00000000000000000198d0f7756c6c4f05a8d025ac5270ae2e6,group26), (0xc088e781c8bab6561c30b02c2535ece2af76,group27), (0x190031800001003a0048000000000100000c00519b0001e900000000000000,group28), (0x21afe006797bb2a00000000000000000000000000000000000000000000000000000000000000000,group29), (0xca4d9a814b088a23c51525614bf73386ac9decbf333dc6641610fa801bde6ea8c000ff26a84ab9d,group30), (0xc82c1bae7acda8cbb87ee678722769,group31), (0xb801902c0080000000000000b000000000000000000000000000000002e000000000000000000000,group32), (0x3a058004000000000c001d8ab9a018000082a0078000381a003202801a0000000000002a000400,group33), (0x4800882c000c000033a000040680030000283600001805000e8000c81c00000050003f0000d031b,group34), (0x900000000058005430ef48380001e090015040005141800000d8000b000004813002006801d,group35), (0x7b0f1da22d000000000000000000000000000000,group36), (0xe93d55b9ef9e94d20db753a20d000028000000000013600000000000000000000002400000000000,group37), (0x98707743b1023470000a1081567bd62fa9ac671c1cf240ed97ec725b9e96d65282e580a632918501,group38), (0x58200d2dad7f9cb407459201e491c6bdd9a3000dc13319e5631699e7250dc241e29192f4301c0026,group39), (0x607024206de5239a901448fd665947a9bd58db7ea20c0928c8e22700870def0670f715de5636c800,group40), (0xe00ab33ab866204b27275472b90a794685324920d9091803700d3a4a3a7db5124399637e2e8b96a1,group41), (0x925d6a025e8602f4a017318f7d65075b52e3b5ccb4dae64aae8e618730531de671766603b2e987ae,group42), (0xc6839d537914d9b4de871b6c69baec12db7cf30900000002c062aa603d34edfa2ed41df00e65d3b6,group43), (0x1a9ab1ad4f0fd0040265f4983006a0d8abaf5be7b4c31356295bdd4ce14e58210be,group44), (0xe00000000000000000000000000000000000000000000000000000000000000000,group57), (0x65a20c02a002700951d57bb38cd439f03a90013600320a7ba02dcb80c1d738000000000000000000,group58), (0x65620c5b057277d1bf68ba3c123d2d08318290db3c21500566232fb008e0b5f10dc6c9824757307c,group59), (0x8a2405000002400c0018001cc42dd4e8e084000040000002f3853ba8e2005141d017203f8091018f,group60)] (Packet.join (Packet.add 28 q3613 (Packet.add 3 q3614 (Packet.add 11 q3610 (Packet.add 27 q3602 (Packet.add 30 q3604 (Packet.add 8 q3605 (Packet.add 28 q3606 (Packet.add 22 q3607 (Packet.add 11 q3608 (Packet.add 18 q3609 (Packet.add 9 q3600 (Packet.add 9 q3598 (Packet.add 4 q3596 (Packet.add 10 q3590 (Packet.add 8 q3592 (Packet.add 13 q3589 (partial_zero s))))))))))))))))) (Packet.add 3 q3587 (Packet.add 18 q3585 (Packet.add 17 q3583 (Packet.add 19 q3580 (Packet.add 19 q3579 (Packet.add 2 q3575 (Packet.add 1 p331 (Packet.add 14 p334 (Packet.add 19 q3593 (Packet.add 15 q3594 (Packet.add 14 p339 (Packet.add 2 p344 (Packet.add 1 q3612 (Packet.add 22 p345 (partial_zero s)))))))))))))))) (by decide +kernel)
lemma q3615 : Good s t3615 := Bundle.recover ready fiveMask_ok wiredM26R15S2 5 (by decide) t3615 p227 (by decide +kernel) (by decide +kernel)
lemma q3616 : Good s t3616 := Bundle.recover ready fiveMask_ok wiredM26R18S1 45 (by decide) t3616 p153 (by decide +kernel) (by decide +kernel)
lemma p347 : Good s v347 := Short.verify (d:=stride) hs stream_ok v347 [(0x6000000000000000000000000000000000000000000000,group22), (0x7817003a00024314560b0000d8000910000000202400780000001353c04,group24), (0x46ceb92f07d23673bb32ac831a8a3da80120000000000380150039b6184005000001600001706400,group25), (0xc8cc01d744960600014f0de272d5c000000000000000006c0c7093b0ea85af25cd8ed269490380e8,group26), (0xe10b31557daeefcb6ba029fb6d22d08c969e,group27), (0x190006a00019003600000000000001310010002dfe00007280000000000000,group28), (0x981682a994c4c4500000000000000000000000000000000000000000000000000000000000000000,group29), (0x30ca6d9dc49c967854c2564d8ca08e8f753611f2e72f2ac87272584258f0af129eadd6acb68b6eaa,group30), (0x81fad32fd943d4d59a66290466543,group31), (0xa800e04c002800000000000100000000000000000000000000000000010000000000000000000000,group32), (0x220c8009000000000c002c86f980a8000e00a00480000007002605800c00000000000030005800,group33), (0x4000f010002400002400000300c0010000582200001902800b800050080070002800088000102d9,group34), (0xdc80008000000007000cf3a2540200002a04800c008001c81000000a80006000007009001c07800b,group35), (0x3da5969056003d4d52a2bd640681a2de1c0903c0,group36), (0xc125736e84af06090bd28de004cd60c8000000000038b0001841297b800000000003800003779008,group37), (0xbf473baea203aea00014eec4622448d55f41576bb01d601141af6d0de432b37093e8bb3491dd3e2b,group38), (0xcc4407979327b19c89e431eba00082d8c872000ee8838802d32cf03e97139481ce21e5af846482fa,group39), (0x30f12cd912f10e040156eddfc4125956e100a8a10c071b2b273c5ce2f4d15bf07240dabf4c11a4d1,group40), (0x34a8050aa7809ab7b3828f2156be3bcdd31a1c3dcab9b1f210557bb94198bed78d21f09f605861a0,group41), (0x270d8182ef264c6b0810364c66bc8123f8c8177c680f052cf32b293acb3d6e3734fbb0e78f348e9b,group42), (0xeaf52af6340539e9557e806b2328fa091a2c620d00000003a04c9c00346652a3a7b40998159b419b,group43), (0xd47b72d627d032076eb3c6c087a45362c05c2521d689d7b0eac3ab35053babcd9,group44), (0x1600000000000000000000000000000000000000000000000000000000000000000,group57), (0xd802002520c3f78f013a49cec3838a0006e00160b3300e7b864edc598000000000000000000,group58), (0xa2900d24e350000000fd79af75812075ddc5f7c0a41854848a6b886cafc098000000000000000000,group59), (0x68200b6340c981b602320408620c2ba8eede0a9e582daeece70b6892d62005806002c07d00f200d1,group60)] (Packet.join (Packet.add 11 q3615 (Packet.add 20 q3616 (Packet.add 29 q3613 (Packet.add 27 q3602 (Packet.add 7 q3604 (Packet.add 28 q3605 (Packet.add 21 q3606 (Packet.add 10 q3607 (Packet.add 18 q3608 (Packet.add 25 q3609 (Packet.add 21 q3600 (Packet.add 13 q3598 (Packet.add 30 q3596 (Packet.add 4 q3590 (Packet.add 6 q3592 (Packet.add 4 q3589 (partial_zero s))))))))))))))))) (Packet.add 26 q3587 (Packet.add 21 q3585 (Packet.add 18 q3583 (Packet.add 27 q3580 (Packet.add 24 q3579 (Packet.add 14 q3575 (Packet.add 17 q3577 (Packet.add 23 p332 (Packet.add 29 p333 (Packet.add 28 p336 (Packet.add 2 p335 (Packet.add 9 p337 (Packet.add 5 p338 (Packet.add 5 p340 (Packet.add 24 p341 (Packet.add 4 p342 (partial_zero s)))))))))))))))))) (by decide +kernel)
lemma q3617 : Good s t3617 := Bundle.recover ready fiveMask_ok wiredM26R15S2 10 (by decide) t3617 p225 (by decide +kernel) (by decide +kernel)
lemma q3618 : Good s t3618 := Bundle.recover ready fiveMask_ok wiredM26R18S1 50 (by decide) t3618 p166 (by decide +kernel) (by decide +kernel)
lemma p348 : Good s v348 := Short.verify (d:=stride) hs stream_ok v348 [(0xf000000000000000000000000000000000000000000000,group22), (0x540b000600035559da010000a00001f4000001b010006000000013ed414,group24), (0x37128aa7687ce80739bc0a82165c63c801c0000000000a800600292f4ef204800981e00000105400,group25), (0xf1fa9e811769120001b7ec346c6ee000000000000000006c9d33e78d148ee2ed778f4370399f780d,group26), (0x3583dece02df687c45bdce01f11748b17a2d,group27), (0xa001c30001d0028000c000000000230002600251b0001db80000000000000,group28), (0x7f84838a0ea5a3600000000000000000000000000000000000000000000000000000000000000000,group29), (0x891b6b76d563b0c29e4272f8dd0124805c99ce1c9bf65cc5fb7964aacf1c0f141429c9c8097e5c22,group30), (0x302daecc7eb9647b9b699c8e7f32b0,group31), (0x8000703400a8000000000000e000000000000000000000000000000001c000000000000000000000,group32), (0x36058001000000001d001ea052204800060000008000480800320b001800000000000030002400,group33), (0x2c00502a001c000005e0001201800d8000400a00000a02c00c0000d01c001400e000a8000058256,group34), (0x5800000000d000cdb2c3400a000000c0015040001740900000d8000400000001200320a000d,group35), (0x805900402b000000000000000000000000000000,group36), (0xa26f8309f1b82e781812e28e08800030000000000021a00000000000000000000003400000000000,group37), (0x95ae73d8ce0258800005741c720b8e4c01493131db20261efd3df14df15ee70fe6000768716dc49e,group38), (0x89580f0b38e2444000c00e06954a3021c4898014e3cd81e423edcbc92debbf41a1162a154260821d,group39), (0xdc170686b4492d09c25ec3a29c708918a33253a15910e426b2f4a8fee3d9804ae2a31e0a2d942633,group40), (0x26d0fe11d271bc340293a3424525c41f4000a4970b8c1719e23e580708852e54730a8352557b5d20,group41), (0x4a637a000b1dec7c101262d93dc00aaa811e4d7e29778010da1c90f104f0a3b256b1bb3436a8ce6a,group42), (0x24b1993dd278daf2f67344d7ef0ec91137db24850000000280e9bc10646c9b44f0ac05603318632a,group43), (0x4939a3c5e58500002298a836f4beda4d44679875d561adbeda62c31757728af1b0,group44), (0xb00000000000000000000000000000000000000000000000000000000000000000,group57), (0xa2520101a004580e8628b10750afb68034e002a70020059ca04b8f52fa5640000000000000000000,group58), (0xca80f4302a835ce8476dbcd3d4b80dd2e4b8631d6573714eca753282bc0ba93686496e09cb4a366,group59), (0x6b620f012003400e800800199e8e54a842fc2e2ad800000332755fde8280adc0406bc06080eb82d9,group60)] (Packet.join (Packet.add 18 q3617 (Packet.add 13 q3618 (Packet.add 19 q3616 (Packet.add 23 q3613 (Packet.add 29 q3610 (Packet.add 3 q3602 (Packet.add 22 q3604 (Packet.add 15 q3605 (Packet.add 8 q3606 (Packet.add 20 q3607 (Packet.add 2 q3608 (Packet.add 14 q3609 (Packet.add 8 q3600 (Packet.add 15 q3598 (Packet.add 27 q3596 (Packet.add 27 q3590 (partial_zero s))))))))))))))))) (Packet.add 22 q3592 (Packet.add 30 q3589 (Packet.add 25 q3587 (Packet.add 12 q3585 (Packet.add 14 q3583 (Packet.add 30 q3580 (Packet.add 1 q3579 (Packet.add 15 q3575 (Packet.add 21 p331 (Packet.add 18 p334 (Packet.add 10 q3593 (Packet.add 8 q3594 (Packet.add 15 p339 (Packet.add 18 p344 (Packet.add 9 q3612 (Packet.add 25 p345 (partial_zero s)))))))))))))))))) (by decide +kernel)
noncomputable def cells61 : List ℕ := [rawCell3904, rawCell3905, rawCell3906, rawCell3907, rawCell3908, rawCell3909, rawCell3910, rawCell3911, rawCell3912, rawCell3913, rawCell3914, rawCell3915, rawCell3916, rawCell3917, rawCell3918, rawCell3919, rawCell3920, rawCell3921, rawCell3922, rawCell3923, rawCell3924, rawCell3925, rawCell3926, rawCell3927, rawCell3928, rawCell3929, rawCell3930, rawCell3931, rawCell3932, rawCell3933, rawCell3934, rawCell3935, rawCell3936, rawCell3937, rawCell3938, rawCell3939, rawCell3940, rawCell3941, rawCell3942, rawCell3943, rawCell3944, rawCell3945, rawCell3946, rawCell3947, rawCell3948, rawCell3949, rawCell3950, rawCell3951, rawCell3952, rawCell3953, rawCell3954, rawCell3955, rawCell3956, rawCell3957, rawCell3958, rawCell3959, rawCell3960, rawCell3961, rawCell3962, rawCell3963, rawCell3964, rawCell3965, rawCell3966, rawCell3967]
noncomputable def group61 : Short.Bucket s stream stride := ⟨cells61,by decide +kernel,directPush (x:=rawCell3904) (by decide +kernel) q3573 (directPush (x:=rawCell3905) (by decide +kernel) p331 (directPush (x:=rawCell3906) (by decide +kernel) q3574 (directPush (x:=rawCell3907) (by decide +kernel) q3575 (directPush (x:=rawCell3908) (by decide +kernel) q3576 (directPush (x:=rawCell3909) (by decide +kernel) q3577 (directPush (x:=rawCell3910) (by decide +kernel) p332 (directPush (x:=rawCell3911) (by decide +kernel) q3578 (directPush (x:=rawCell3912) (by decide +kernel) q3579 (directPush (x:=rawCell3913) (by decide +kernel) p333 (directPush (x:=rawCell3914) (by decide +kernel) q3580 (directPush (x:=rawCell3915) (by decide +kernel) q3581 (directPush (x:=rawCell3916) (by decide +kernel) p334 (directPush (x:=rawCell3917) (by decide +kernel) q3582 (directPush (x:=rawCell3918) (by decide +kernel) q3583 (directPush (x:=rawCell3919) (by decide +kernel) p335 (directPush (x:=rawCell3920) (by decide +kernel) q3584 (directPush (x:=rawCell3921) (by decide +kernel) q3585 (directPush (x:=rawCell3922) (by decide +kernel) p336 (directPush (x:=rawCell3923) (by decide +kernel) q3586 (directPush (x:=rawCell3924) (by decide +kernel) q3587 (directPush (x:=rawCell3925) (by decide +kernel) p337 (directPush (x:=rawCell3926) (by decide +kernel) q3588 (directPush (x:=rawCell3927) (by decide +kernel) q3589 (directPush (x:=rawCell3928) (by decide +kernel) p338 (directPush (x:=rawCell3929) (by decide +kernel) q3590 (directPush (x:=rawCell3930) (by decide +kernel) q3591 (directPush (x:=rawCell3931) (by decide +kernel) q3592 (directPush (x:=rawCell3932) (by decide +kernel) q3593 (directPush (x:=rawCell3933) (by decide +kernel) q3594 (directPush (x:=rawCell3934) (by decide +kernel) p339 (directPush (x:=rawCell3935) (by decide +kernel) q3595 (directPush (x:=rawCell3936) (by decide +kernel) q3596 (directPush (x:=rawCell3937) (by decide +kernel) p340 (directPush (x:=rawCell3938) (by decide +kernel) q3597 (directPush (x:=rawCell3939) (by decide +kernel) q3598 (directPush (x:=rawCell3940) (by decide +kernel) p341 (directPush (x:=rawCell3941) (by decide +kernel) q3599 (directPush (x:=rawCell3942) (by decide +kernel) q3600 (directPush (x:=rawCell3943) (by decide +kernel) p342 (directPush (x:=rawCell3944) (by decide +kernel) q3601 (directPush (x:=rawCell3945) (by decide +kernel) p343 (directPush (x:=rawCell3946) (by decide +kernel) q3602 (directPush (x:=rawCell3947) (by decide +kernel) q3603 (directPush (x:=rawCell3948) (by decide +kernel) q3604 (directPush (x:=rawCell3949) (by decide +kernel) q3605 (directPush (x:=rawCell3950) (by decide +kernel) q3606 (directPush (x:=rawCell3951) (by decide +kernel) q3607 (directPush (x:=rawCell3952) (by decide +kernel) q3608 (directPush (x:=rawCell3953) (by decide +kernel) q3609 (directPush (x:=rawCell3954) (by decide +kernel) p344 (directPush (x:=rawCell3955) (by decide +kernel) q3610 (directPush (x:=rawCell3956) (by decide +kernel) q3611 (directPush (x:=rawCell3957) (by decide +kernel) q3612 (directPush (x:=rawCell3958) (by decide +kernel) p345 (directPush (x:=rawCell3959) (by decide +kernel) q3613 (directPush (x:=rawCell3960) (by decide +kernel) q3614 (directPush (x:=rawCell3961) (by decide +kernel) p346 (directPush (x:=rawCell3962) (by decide +kernel) q3615 (directPush (x:=rawCell3963) (by decide +kernel) q3616 (directPush (x:=rawCell3964) (by decide +kernel) p347 (directPush (x:=rawCell3965) (by decide +kernel) q3617 (directPush (x:=rawCell3966) (by decide +kernel) q3618 (directPush (x:=rawCell3967) (by decide +kernel) p348 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q3619 : Good s t3619 := Bundle.recover ready fiveMask_ok wiredM26R15S2 15 (by decide) t3619 p223 (by decide +kernel) (by decide +kernel)
lemma q3620 : Good s t3620 := Bundle.recover ready fiveMask_ok wiredM26R18S1 55 (by decide) t3620 p164 (by decide +kernel) (by decide +kernel)
lemma p349 : Good s v349 := Short.verify (d:=stride) hs stream_ok v349 [(0x1000000000000000000000000000000000000000000000,group22), (0x641d00180001d3df440b0000c0000590000000806400480000000ce6c10,group24), (0x19b0071f1d1309ac2a5bb78546eeab7001e000000000050008002f2ec75e06800602400001805800,group25), (0xb89b1798a15f04000073a00832342000000000000000004876943847a9b11c26014b8b5dd5042eae,group26), (0x17868243504aebcc81d2c3d86d67aa0bd2878,group27), (0xc0029e0000f003a001c000000000243000e007bbe0000ed80000000000000,group28), (0xa1255cc58e1dbb200000000000000000000000000000000000000000000000000000000000000000,group29), (0x54e8e072b643ce9088980a46b958f0265c03ea8a338d1a4262c8a9a097b19efb38bdf67466062d9a,group30), (0xa831c500fd1744a9898c8522e3ba78,group31), (0x9001501000b80000000000015000000000000000000000000000000003c000000000000000000000,group32), (0x20e801a0000000010002237b2a0b0000d01400340003c10001007801800000000000036004800,group33), (0x800e010004800001f80001603000a8000981000001304800e0000e83a003c007001ab0000183d5,group34), (0x3000000000a800d727b4483c000000d000b01800e101700000380006000005c0b00060f0017,group35), (0x836072343000000000000000000000000000000,group36), (0x16d14c05a46040ecca2f40b60e00009800000000000c300000000000000000000003000000000000,group37), (0x93865bbe5c035fb0000841c6608e8062091500398da6fa9b3cc5dd9bb85df77063bf59a5d2019b43,group38), (0xaf9400bd471246b580ea7f650b369638876e8010e4c3e0bd68d355d7cc4aaac11b96f1019c690321,group39), (0x5e31e2dcbab5c6bd0648284a299c3eb77c91eabdbb73e8e2ab21ceac6526c94a18cdfe2689477489,group40), (0x8814140747dbf46d0aca45c54c067205a4ad8a6f15e7aded41a25457891a4fb3abe2c339516c16c2,group41), (0x9a1e908261a9b9d47815692b2e03c20c4d7353443f5d3ecd9263cfc462125f5da05ba54444c8e52f,group42), (0x7e2d2df4f0154d645971a638393580bdcfe4f05d0000000000f0eda03fafc8d0c2040c902e135108,group43), (0x1ab4dfd8c782981805139a86181c76ea5dddb23a8ac8b92b712a03325f3fb9227d3,group44), (0x1100000000000000000000000000000000000000000000000000000000000000000,group57), (0xaf2202800006ee028adb78aa2a270f3823300005001c0ab50019bd28c01198000000000000000000,group58), (0x50da0e4f6510ce7178e58af177563e045fb175e7ee0321c63b675fc18c4029b428b7393bdc49906e,group59), (0x93040503800700098015001b7691b0f66645c0b7d000000086a8f957c3a07b81803480ee4128010a,group60), (0x882e0e8340d10e0bb3d86f6ef05c00040005000f01166083a06800c003000381105c0200000a0360,group61)] (Packet.add 11 q3619 (Packet.add 20 q3620 (partial_zero s))) (by decide +kernel)
lemma q3621 : Good s t3621 := Bundle.recover ready fiveMask_ok wiredM26R15S2 20 (by decide) t3621 p221 (by decide +kernel) (by decide +kernel)
lemma q3622 : Good s t3622 := Bundle.recover ready fiveMask_ok wiredM26R18S2 0 (by decide) t3622 p162 (by decide +kernel) (by decide +kernel)
lemma q3623 : Good s t3623 := Bundle.recover ready fiveMask_ok wiredM26R15S2 25 (by decide) t3623 q1901 (by decide +kernel) (by decide +kernel)
lemma q3624 : Good s t3624 := Bundle.recover ready fiveMask_ok wiredM26R15S2 30 (by decide) t3624 q1902 (by decide +kernel) (by decide +kernel)
lemma q3625 : Good s t3625 := Bundle.recover ready fiveMask_ok wiredM26R15S2 35 (by decide) t3625 q1903 (by decide +kernel) (by decide +kernel)
lemma q3626 : Good s t3626 := shift hs t3626 35501637632 0x16010074e5000300268f0057d7000e00263300583a00190026de00585e0013003e8a0031a5001a003b33003202001a003b220032040015003ecc003333001a003b2f0032ea0001003ec80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p350 : Good s v350 := Short.verify (d:=stride) hs stream_ok v350 [(0x16000000000000000000000000000000000000000000000,group22), (0x2c08003c000113022e03000028000ef0000000904c008000000004db415,group24), (0x93e8bee2d063a08788cb654f0c1c909800400000000007800f002d77ba4803c00e80a00000900c00,group25), (0x80724a2f24a34a0002b22c9deddf40000000000000000053d3df2f3d0897847b92cc0e20f67863d7,group26), (0x10349947679bb88101e5e69a0a965c8c988b8,group27), (0xc00006000020024001c0000000003ba00280071040001bf00000000000000,group28), (0xc8fb236fd578dbd00000000000000000000000000000000000000000000000000000000000000000,group29), (0x25a04c6998c325598e958639ca5b74aa8ce09f5880c94f01a09de84b8db096913bbe7242b0bb42fe,group30), (0xe81288c8901051e4ce60e0ec71037a,group31), (0xa0019074000000000000000050000000000000000000000000000000012000000000000000000000,group32), (0x200c800b00000000070032a21080480001822002c0005c0c002008800500000000000010003000,group33), (0x68006818000400001890000f0340050000b03c00000f0780080000a036006800f000060000b805a,group34), (0xd000000000d801d69457a03800014080003054004801b0000048000200000600a001a0a8017,group35), (0xdc00da73c8000000000000000000000000000000,group36), (0x540ba978b252ea7cc9c7f21800000058000000000010c00000000000000000000000c00000000000,group37), (0x4ac423d4f100840000052929a429ee2785dd2c804859af367eb2cdde966c2aa852386ae408c366d6,group38), (0x3d1808f74129c485c42a0c545db25b3f87c000164a1e66bb71f557cdcd048281b0ead528d71081c2,group39), (0x4275a9b0716d84d7dac95dd218d022de488ef9e7b105c30b2665b9eaf035d5cc4e99450f21a3b993,group40), (0x20e6b94a91e57157d16acede4298654ea2088827d27b928f8dd9e9d8bc3758cc6b86b92d9f49c7a6,group41), (0xa2895a035cf0c4245803d2e81b1170b4dc63339281f04e23a4ae49ccc086286d62d01d551172a60e,group42), (0xab76fd7a026f761e9678c338035dc94555ab9ea400000001801e20f072f582c866e40a282b5d9dbb,group43), (0x58bf9dc11e1701e0d9cf9e9e18ac807cc90f5a3000aa95b86ef9451a123577b503,group44), (0x1100000000000000000000000000000000000000000000000000000000000000000,group57), (0x22a6028160029a0a97d1ac941c54a3b012a0005d003a0a91c035eb4e009098000000000000000000,group58), (0x4f620eac6604a360d025f6ba50253d698f63d853a7b5a276ecb2d677c5a0ece74aefc02d085ba1e1,group59), (0x77560a81c0074008801b002a4aa5623548aacc8660000003a67ea91a5e409441102f0056c0128085,group60), (0x78320b0180679201ddc17966106c0005400f000205d03c80e0b8000000a004c1b0400d00000000e0,group61)] (Packet.add 29 q3621 (Packet.add 2 q3622 (Packet.add 9 q3623 (Packet.add 14 q3624 (Packet.add 29 q3625 (Packet.add 20 q3619 (Packet.add 23 p349 (Packet.add 22 q3626 (partial_zero s))))))))) (by decide +kernel)
lemma q3627 : Good s t3627 := Bundle.recover ready fiveMask_ok wiredM26R15S2 40 (by decide) t3627 p219 (by decide +kernel) (by decide +kernel)
lemma q3628 : Good s t3628 := Bundle.recover ready fiveMask_ok wiredM26R18S2 5 (by decide) t3628 p161 (by decide +kernel) (by decide +kernel)
lemma q3629 : Good s t3629 := shift hs t3629 1140916224 0x1d150074e50003002f4c0057d7000e002ba800583a0019002ba700585e001300463f0031a5001a004ba5003202001a004ba80032040015004baf003333001a0046fe0032ea0001004b6c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p351 : Good s v351 := Short.verify (d:=stride) hs stream_ok v351 [(0x17000000000000000000000000000000000000000000000,group22), (0x3c18001600005db70401800088000884000000d05800480000000c00002,group24), (0xb961570cd736e9dc5e8062b16c4002280040000000000780160005c903db01400581000000404c00,group25), (0x9624f177878800000068dc2b05c74000000000000000006ae3195fb3b0bbc354bf1aa473182482a7,group26), (0x17791a3cd608877db2e25928d29162317f4de,group27), (0x10001530000d001a00240000000003bd00100015a00001b800000000000000,group28), (0x13725f66c07ba7d00000000000000000000000000000000000000000000000000000000000000000,group29), (0x3e02032b377e1722f726b15f7018efc2473360424be02cbc5960b88981854538713ecb7d2660ce12,group30), (0x800f815e65539403599c702a463afa,group31), (0x1801700c0060000000000000e0000000000000000000000000000000008000000000000000000000,group32), (0x340c000a0000000012000a484f2050000d80c006c000541200340f000d00000000000008005000,group33), (0x18002826006000000480001500800a0000802600000803800e000058180040001800d0800008118,group34), (0x800000000a001ee9cbcf0320000207801d03c000b40a0000038000700000501b001e070005,group35), (0x5b8333a6d6000000000000000000000000000000,group36), (0x1615da9a27201297bb1615b4080000b8000000000020200000000000000000000000600000000000,group37), (0xb40c07c5a60644100005b2880b8146f0b56a17395cd6b572f0449dd38398b73100cc4f8e8bb1414a,group38), (0x78700ef1e4c46de7cc58644837e954a4b6cb000244cf808e99ad4dbae1e0e2c151d41c6815188168,group39), (0x8263bc73c54e03cd98a1a5c245c87239e6805502ce12c816488b97d9882a0f772140d68ef45d1adc,group40), (0x3aa0c42e2730fb518eab31cab6137e705f93dbbaa188e16a4f931b80bc81db300aa17ec3ce976251,group41), (0xb5364e83c6d6e797ac0f8f7c7f47de0df6f2a328a1af1981b9f5c7a7067a4cb809289db9dd644695,group42), (0x3b093069c95e8dde6b859e911b6738790e551ba30000000040a0ee7053c99f64585c1e20075db761,group43), (0xff512fc847a60180abcd03e6f588af013656bd8760dfb8d5ea5f3d8fc360472de8,group44), (0x1300000000000000000000000000000000000000000000000000000000000000000,group57), (0x76520202e00668008a2e281741347d303bc0023600260692c000ba10714d08000000000000000000,group58), (0xaa80029f871b1f6d5bdeba4ce4b56811bcf14c2f2e8fe73a7b2d1b390240983a528b6d9154d30136,group59), (0x30940202e0010000001100307ba074548bd2a78b50000001762c61a81bc01ac12016608881ec8234,group60), (0x500a0481a08b640d7258c6dc404800064001000d0753680340d001a00040050170140100000b83c0,group61)] (Packet.add 14 q3627 (Packet.add 17 q3628 (Packet.add 28 q3621 (Packet.add 30 q3629 (Packet.add 11 q3623 (Packet.add 26 q3624 (Packet.add 23 q3625 (Packet.add 22 q3619 (Packet.add 8 p349 (partial_zero s)))))))))) (by decide +kernel)
lemma q3630 : Good s t3630 := Bundle.recover ready fiveMask_ok wiredM26R15S2 45 (by decide) t3630 p200 (by decide +kernel) (by decide +kernel)
lemma q3631 : Good s t3631 := Bundle.recover ready fiveMask_ok wiredM26R18S2 10 (by decide) t3631 p151 (by decide +kernel) (by decide +kernel)
lemma p352 : Good s v352 := Short.verify (d:=stride) hs stream_ok v352 [(0x5c0100260001bc8926080000c8000f2c000001505c00980000001af400b,group24), (0x66d2dbe40c8529713a5342d5ea0a2e6000100000000009800e0038c5170103c00202e00000f01000,group25), (0x7986db3b59c5e600034b1f5d545fa00000000000000000641863c999c25a191063a7111f07ac3831,group26), (0x12488e2ef30c179aa1a0c014f7adec372e24f,group27), (0x14000e1000120034003c000000000356001e0011710000ed80000000000000,group28), (0x2c000d08d78022900000000000000000000000000000000000000000000000000000000000000000,group29), (0xc856d34d9c2934f41416d257d8b225cf5197c11484ac4a2621855bbc74fd8bf27598f661b8f3a37c,group30), (0x382532d82b260a81d36a21ae17720c,group31), (0x6801401800b800000000000080000000000000000000000000000000018000000000000000000000,group32), (0x2a0d000c000000000700222cbe0000000e0180050000240500040600100000000000001a002400,group33), (0x8008800005000000300001602c00f0000303000001e01000200000038000000a0008d0000b81a6,group34), (0xaa40090000000004001e6937ca0060003002000b018009ac0c0000070000c0000010110014078018,group35), (0x320e27c3870026d751954a4a0683103de8058380,group36), (0x37a1878271d9e1ea5c9487640345a05800000000002560001496f26f000000000003a0000b494001,group37), (0xb285891cad068d30001ca665d048179dc332437412dba73f3457079cdad38cdcd8aaa898e3538f84,group38), (0x789e0a2aa4aa173389fc880dc74dfe22b25e800d5471dd32f2c829a141437280825965eb56408320,group39), (0x6de0f476d01108537ad2253de1ad3b59b6d4f83be0c0fd2f91ca827f1bcb8bbc78ab791a37783d8a,group40), (0xb9fc3aa41cf56042ba4442995f5e81196eb6041381c24e93d0f06c14d8e754486df3d164bd85ddfb,group41), (0x2c2fb103808072d5d814a6dc018e227649a5367bccda1e257bcf19b07413b5d81300385aa5af2608,group42), (0xf4caa43172d5c6f91678cabb3c2e75a69bd95485000000036046c3b01129395662c41e280762df99,group43), (0x6bc1b01051e30020b8ad476c44d1784998ef0e65c8897a4ae40332ca1e8fe3296e,group44), (0x200000000000000000000000000000000000000000000000000000000000000000,group57), (0x183c006800950e6854dd5e0dd881fa0016f000e08c020d14be792f908000000000000000000,group58), (0x520e0906e7c8000000235c9b8282d78c79af3dce36f8420609d978ba3f00d0000000000000000000,group59), (0xc81a0b32e0a7002b80a6048741ab1042b22ac5e74013220d10a00087894025410048a0e7011f0241,group60), (0x18e98000b00008802d64c3e0100016804002fc00000d8251a82a30710022400003aa0582010000,group61)] (Packet.add 27 q3630 (Packet.add 4 q3631 (Packet.add 10 q3627 (Packet.add 20 q3621 (Packet.add 9 q3629 (Packet.add 26 q3623 (Packet.add 19 q3624 (Packet.add 4 q3625 (Packet.add 8 q3619 (partial_zero s)))))))))) (by decide +kernel)
lemma q3632 : Good s t3632 := Bundle.recover ready fiveMask_ok wiredM26R9S0 5 (by decide) t3632 p283 (by decide +kernel) (by decide +kernel)
lemma q3633 : Good s t3633 := Bundle.recover ready fiveMask_ok wiredM26R15S2 50 (by decide) t3633 q1434 (by decide +kernel) (by decide +kernel)
lemma p353 : Good s v353 := Short.verify (d:=stride) hs stream_ok v353 [(0x12000000000000000000000000000000000000000000000,group22), (0x2c0900080000d1cf920b0000e80005cc000000802800500000000319003,group24), (0x959846e78be8e7bce319c1720cd62e88019000000000010015003591bd1306c00d82400000b00400,group25), (0xd7239720ab042c0000ba6abcc6ada000000000000000006cd54f63c5940cef6487429b38dc1eab32,group26), (0x150cd22adc4aa1d261adfae3e79c0c00c8960,group27), (0x1d002250001c002000340000000000e20006005c6100006c00000000000000,group28), (0xd69070712faf6e200000000000000000000000000000000000000000000000000000000000000000,group29), (0x669ef28b97d4ac63351897974d8cbd292b7f2349b1a3cb124a3944fc6985bbd55f1f039e47deb4e6,group30), (0x1025359a52a7a279df2c684ca180ad,group31), (0x803c0058000000000000d0000000000000000000000000000000030000000000000000000000,group32), (0x2e070010000000000e0008b41880e0000600000780007804001a09800500000000000026004400,group33), (0x7000e0260000000030e0001e02c0010000682000000b00c0048000f022001800b801df00003032f,group34), (0xd3000a8000000006800f8fb73e81c0002e05001805c00e880b00000b800080000058170038068019,group35), (0x6af36e31bd0031ee4b7e89a0018334cd660d0120,group36), (0xbeae2b2598b5933c0b0a1dea00a9006000000000000f20000675cc1100000000000000001b6bdc06,group37), (0xab7341f1cb031bb000171b7cb492e2f222085534081ec550b58ea9886af39e9972666a025a94cf9a,group38), (0xc5a00217044391e879d6548bb80ec34edb4e800dc5f2ea1ca7ad18f045cbf041730efe9049c8817c,group39), (0xd264064a08c72d5e32248b9724795ed311e80fe60ee87edea53d86354bcd4aa996c4a9509d70b96,group40), (0xf36100540abef230819ca3a42de96a246e1bd6da3605a665eb136b742cd37ce0286d14a5f5a93232,group41), (0xb6761c02cd9aa23eb0087b15b9121620d18439f7aa2e81a8096aec15b3cd8db83c54a5e2a066555a,group42), (0xb6cce1b4a9c98e8b1565ee87d21b2b21ce36c22400000002a0aa3bb04e2436ce917002e82dc1b071,group43), (0xcbcb6b8196c8300bc193a80e94e0f18ec9448b77ba758c42a9f0e64841d3e5296,group44), (0xf00000000000000000000000000000000000000000000000000000000000000000,group57), (0x2d680e812006bc0d86c68dcdb8724d580d80008200380b2980418bcab6aa88000000000000000000,group58), (0x49e40bdbae9988f49ba5ef087ee51e869f19bf9cd86423cf32d7357dc920507d85dd2d68df17fa2c,group59), (0x470e032240b201690030024e6656fdd806e5bafc901a253caad666324f2095c02018c0ac41120113,group60), (0x701883034048c404022760ae1040003ec1ec826001a97e0235e020e012c0de41a0165e02aa0a8080,group61)] (Packet.add 14 q3632 (Packet.add 17 q3633 (Packet.add 8 q3631 (Packet.add 29 q3627 (Packet.add 17 q3621 (Packet.add 26 q3629 (Packet.add 1 q3623 (Packet.add 7 q3624 (Packet.add 8 q3625 (Packet.add 18 q3619 (Packet.add 24 p349 (Packet.add 9 p351 (Packet.add 17 q3626 (Packet.add 26 p350 (Packet.add 7 p352 (partial_zero s)))))))))))))))) (by decide +kernel)
lemma q3634 : Good s t3634 := Bundle.recover ready fiveMask_ok wiredM26R15S2 55 (by decide) t3634 p198 (by decide +kernel) (by decide +kernel)
lemma q3635 : Good s t3635 := Bundle.recover ready fiveMask_ok wiredM26R18S2 15 (by decide) t3635 p150 (by decide +kernel) (by decide +kernel)
lemma q3636 : Good s t3636 := shift hs t3636 1140883457 0x17e40074e50003002ba70057d7000e0028d800583a0019002bb900585e001300419a0031a5001a0046fe003202001a004b6c0032040015004723003333001a0047460032ea0001004b6f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3637 : Good s t3637 := shift hs t3637 1140883488 0x189c0074e50003002ba80057d7000e002bea00583a00190028d800585e001300414f0031a5001a004baf003202001a0046fe0032040015004b88003333001a0047230032ea00010047460033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3638 : Good s t3638 := shift hs t3638 1140883456 0x14010074e50008001d150057d7000500182f0057fa001c00189c00583a00090017e400585e00120026e500323f0015002d66003192000a002f4c003290000f002cc30031f40018002ba8003202000d002ba7003204001a002ce60032a9000700286c00321e00050028650032480002002bea00333300160028d80032ea000d002bb90033b6000d004ad80016ab001800414f0012d8001700419a00130d000f004baf0017b800090046fe0013d10013004b6c0017f6001300469c0017f4001b0042ad0013bb00130046d30018260014004b8800235e0005004723001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3639 : Good s t3639 := shift hs t3639 1140883456 0x1eb200587b0010001d150057d7000a00182f0057fa001800189c00583a00170017e400585e000a001fb300349f00070026e500323f0012002d260031ac001d002f900031a80003002d660031920012002d7b0031cd0009002d470031ba0012002b750031a600180027fa0031a5000d00281e0031db00190028160031f90002002f4c003290001e002cc30031f4000f002ba80032020016002ba70032040010002ce60032a9000300286c00321e000d0028650032480018002bea00333300080028d80032ea000d002bb90033b6001d004ad80016ab000600464200127c00030045da0012fc000600414f0012d8001200419a00130d0017004623001a5b00090041fd0015e2001b004632001a8900020046fe0013d10002004b6c0017f6000b00469c0017f400010042ad0013bb00030046d3001826000b004b8800235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3640 : Good s t3640 := shift hs t3640 1140883456 0x14010074e500020017db0057e4001c001d150057d7000400182f0057fa001b00189c00583a00160017e400585e000d001fb300349f00150026e500323f000a002d260031ac000a002d660031920015002b750031a6001800281e0031db00050028160031f90002002f4c0032900013002cc30031f40009002ba80032020018002ba70032040011002ce60032a9001400286c00321e0002002865003248000c002bea00333300060028d80032ea000b002bb90033b6000b004ad80016ab00070046350016fc0018004623001a5b001b0041fd0015e20013004632001a8900140046d500139a00180046c00013970011004baf0017b8000e0046fe0013d1000b004b6c0017f6000b00469c0017f4001c0042ad0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p354 : Good s v354 := Short.verify (d:=stride) hs stream_ok v354 [(0x11000000000000000000000000000000000000000000000,group22), (0x140c00220001b04ea00b800040000128000000604000b000000011d9c09,group24), (0x93cb89eb79060581ef31276f4c346cb800b0000000000d80070027b8788301400880800001e04c00,group25), (0xc4a76db960869000017805002a55400000000000000000382512e149793d0163d8b55727a2c76795,group26), (0x93a6009f914a4988a15b5d219bcad02d5749,group27), (0x30030a000080034004c00000000015900360058050001e700000000000000,group28), (0x2f2494e4d8b382500000000000000000000000000000000000000000000000000000000000000000,group29), (0xaec3cf2ae8ca7ad3873223648039157fa14a5255e592216811d6a6f0471477af38f7942df4f8f0a4,group30), (0xe835c8c70d2f3c938a7e88fc719383,group31), (0x580150340020000000000001b000000000000000000000000000000002e000000000000000000000,group32), (0x32060001000000000f001653732070000501c0020000740700000100010000000000002a000800,group33), (0x64001814003c000023c000060040070000181400000206c0078000080e004000a8000580005029e,group34), (0xd1400a8000000002000453e0c6802000180c800700400aec1400000e8000a800007001000203801a,group35), (0xd56ec26546002c04df8c761c000292b6120e83a0,group36), (0xea1d210ede6a3afb96bbd044031fa0a800000000002160000e5108ad00000000000060001c208008,group37), (0x48eef61ee90067e000086175ab6f91a4351156fc11e42201dda29d46dbd6aadf9860eddb01cdc966,group38), (0xba660c36f9853a2acb62831bee85a855fb388006f1d085b9722a4e10fa5eab802e02983b568980a8,group39), (0x335a63566b3777a06d87d6547eb3b09d6aaa1968934e934c11825991985a44b0e0e18c2f586f62f8,group40), (0xc8a741d1987b960cf0bdd9603dab438503da340736ea81564ece9b8039b9e7ba65f501052d38a9a1,group41), (0x92521b839d2df1a23404b4c24f5f9b37bd8b8622eb1d5e79747edc7489b571d79bd4e9b980a626e8,group42), (0xde684116fdb18529dc63cf6f9732a6196080c44300000000a09acd20734167bbd82404f02d42c9cc,group43), (0x1a5bc065bc8a580c080294e89a14a8d2b05e9522e12201b5af46365cb0ec78994cf,group44), (0xa00000000000000000000000000000000000000000000000000000000000000000,group57), (0xe804000fc03b6adc3eda44bcdf0378000f3001a0c2b80836830ebd6f0000000000000000000,group58), (0xa1140e535570c4bc93b5c6ac0c310831b7d0f9bd08fa41377541c43e55e058000000000000000000,group59), (0x780802bea0b0809e007401e6d9db9df5b1cae443b0094c0615b7742ed7c06a00b05e00a00194032d,group60), (0x3628800040000700e93cfda0200022417b813900000a00cf280a6070c00680005a28052a0a8000,group61)] (Packet.join (Packet.add 24 q3634 (Packet.add 7 q3635 (Packet.add 26 q3636 (Packet.add 13 q3637 (Packet.add 13 q3638 (Packet.add 27 q3639 (Packet.add 18 q3640 (Packet.add 9 q3633 (Packet.add 14 q3627 (Packet.add 10 q3621 (Packet.add 29 q3629 (Packet.add 6 q3623 (Packet.add 9 q3624 (Packet.add 15 q3625 (Packet.add 28 q3619 (Packet.add 5 p352 (partial_zero s))))))))))))))))) (Packet.add 24 p353 (partial_zero s))) (by decide +kernel)
lemma q3641 : Good s t3641 := Bundle.recover ready fiveMask_ok wiredM26R15S3 0 (by decide) t3641 p196 (by decide +kernel) (by decide +kernel)
lemma q3642 : Good s t3642 := Bundle.recover ready fiveMask_ok wiredM26R18S2 20 (by decide) t3642 p149 (by decide +kernel) (by decide +kernel)
lemma q3643 : Good s t3643 := shift hs t3643 1140884480 0x182f0074e50003002cc30057d7000e00286c00583a001900286500585e00130046350031a5001a0046d5003202001a0046c0003204001500469c003333001a0042ad0032ea00010046d30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3644 : Good s t3644 := Bundle.recover ready fiveMask_ok wiredM26R21S1 20 (by decide) t3644 p60 (by decide +kernel) (by decide +kernel)
lemma q3645 : Good s t3645 := Bundle.recover ready fiveMask_ok wiredM26R21S1 25 (by decide) t3645 q3644 (by decide +kernel) (by decide +kernel)
lemma q3646 : Good s t3646 := Bundle.recover ready fiveMask_ok wiredM26R21S1 30 (by decide) t3646 p62 (by decide +kernel) (by decide +kernel)
lemma q3647 : Good s t3647 := Bundle.recover ready fiveMask_ok wiredM26R21S1 35 (by decide) t3647 q3646 (by decide +kernel) (by decide +kernel)
lemma q3648 : Good s t3648 := Bundle.recover ready fiveMask_ok wiredM26R21S1 40 (by decide) t3648 p64 (by decide +kernel) (by decide +kernel)
lemma q3649 : Good s t3649 := Bundle.recover ready fiveMask_ok wiredM26R21S1 45 (by decide) t3649 q3648 (by decide +kernel) (by decide +kernel)
lemma q3650 : Good s t3650 := Bundle.recover ready fiveMask_ok wiredM26R21S1 50 (by decide) t3650 p66 (by decide +kernel) (by decide +kernel)
lemma q3651 : Good s t3651 := Bundle.recover ready fiveMask_ok wiredM26R21S1 55 (by decide) t3651 q3650 (by decide +kernel) (by decide +kernel)
lemma q3652 : Good s t3652 := Bundle.recover ready fiveMask_ok wiredM26R21S2 0 (by decide) t3652 p84 (by decide +kernel) (by decide +kernel)
lemma q3653 : Good s t3653 := Bundle.recover ready fiveMask_ok wiredM26R21S2 5 (by decide) t3653 q3652 (by decide +kernel) (by decide +kernel)
lemma q3654 : Good s t3654 := Bundle.recover ready fiveMask_ok wiredM26R21S2 10 (by decide) t3654 p91 (by decide +kernel) (by decide +kernel)
lemma q3655 : Good s t3655 := Bundle.recover ready fiveMask_ok wiredM26R21S2 15 (by decide) t3655 q3654 (by decide +kernel) (by decide +kernel)
lemma q3656 : Good s t3656 := Bundle.recover ready fiveMask_ok wiredM26R21S2 20 (by decide) t3656 p97 (by decide +kernel) (by decide +kernel)
lemma q3657 : Good s t3657 := Bundle.recover ready fiveMask_ok wiredM26R21S2 25 (by decide) t3657 q3656 (by decide +kernel) (by decide +kernel)
lemma p355 : Good s v355 := Short.verify (d:=stride) hs stream_ok v355 [(0x4ce7112ec57772bedc635984d0984476005000000000000000000000000000000000000000000000,group22), (0xbe2a7ecec4ab9d9b7a01159bb1bdce6f3c016d300916066d48b381154e50f6c5,group23), (0x1a002400028220600b8000b0000f28000000905400680073f31165419,group24), (0x4a18629243c4a8b94ddac83e32801c800200000000005000200229c38d905c00201a00000f03c00,group25), (0xc055c52e185efa0d7bc7585def73407e01a03663cf9e9b3e5e7090485ca2d236641421c1ba4ada2b,group26), (0x14b91d5c6e727e852561163e5794944ab232a,group27), (0xa00398000070004004c0000000000f700220038810001d100000000000000,group28), (0x4f1d31673cbf1c100000000000000000000000000000000000000000000000000000000000000000,group29), (0x2992bbef390bea918a5af11afeb9646a0f8540a5f11ee1897d0195e67463776fcde5d673df37147e,group30), (0x701b6863a55842173e8f18cf986902,group31), (0x980040300028000000000000e000000000000000000000000000000003c000000000000000000000,group32), (0x28080002000000000d00350ce8c050000e00000600004403003c06801e0000000000003a001800,group33), (0x6800e83a006000002750000f01400c0000d82a00001b04800000002820005c0058014d000090308,group34), (0x9a0008800000000d8012755576018000260e800f060000200900000a0000380000580b001e0f0010,group35), (0x70d80f60f4000322104f383a040100824e0881e0,group36), (0xe9d6b6a021c5046e893dbe1a0006a02800000000001d900004e209698000000000000000247c040f,group37), (0x143c8d5a8206da80000a6ebae507867e2ba47b933548946963ef5d53f684eafd30c5dabef54b0344,group38), (0x635e039d701178c7e891d8741449f0aa24b100189fb6e9f0e15a0cd63bb91641736dfc1019db00a8,group39), (0x1577324a11e58d64631b1839575a76890cc8e02134794c2680f5f85d60da16943121d71bd764b164,group40), (0xcbda683d0191e7a9b98821e203e22575803285db0a81cf26475272e5b1091b8ba9f49ba254999e8f,group41), (0x2b775300144fa6bf3805f240d8dce51551c98c70a5657e643179b89e86562c15124566e417368f90,group42), (0xeb0db379274130bef99ec304d23513905334204900000003001c2b404b8c7813110c11a808bbb9e3,group43), (0x1db386bd88e282e0411b0de48c3fa9412e19915f260982a748995ba9a1905bd5a4,group44), (0x100000000000000000000000000000000000000000000000000000000000000000,group57), (0x88260023c062faf976a3456f1a808d001dc001808a5e09b16fbbd4568000000000000000000,group58), (0x465c00b72e536fd29c58b604a73571c9790901eb9ebcd3d3094c9d555d8070000000000000000000,group59), (0xc82e0ebb4062c01d017e029615c3479c129a5705182175df895e8b0e79c08001a02c8061c1ee00f4,group60), (0x114600007800058188c8ee002c002c407c8042000006800e4028904640d5400000a603d2018000,group61)] (Packet.join (Packet.add 18 q3641 (Packet.add 13 q3642 (Packet.add 18 q3634 (Packet.add 12 q3636 (Packet.add 8 q3637 (Packet.add 25 q3638 (Packet.add 7 q3639 (Packet.add 22 q3643 (Packet.add 7 q3640 (Packet.add 22 q3633 (Packet.add 6 q3631 (Packet.add 23 q3627 (Packet.add 29 q3621 (Packet.add 1 q3629 (Packet.add 2 q3623 (Packet.add 19 q3624 (partial_zero s))))))))))))))))) (Packet.add 24 q3625 (Packet.add 28 q3619 (Packet.add 21 p352 (Packet.add 10 p353 (Packet.add 6 p354 (Packet.add 10 q3645 (Packet.add 17 q3647 (Packet.add 1 q3649 (Packet.add 19 q3651 (Packet.add 28 q3653 (Packet.add 13 q3655 (Packet.add 16 q3657 (partial_zero s)))))))))))))) (by decide +kernel)
lemma q3658 : Good s t3658 := Bundle.recover ready fiveMask_ok wiredM26R15S3 5 (by decide) t3658 p194 (by decide +kernel) (by decide +kernel)
lemma q3659 : Good s t3659 := Bundle.recover ready fiveMask_ok wiredM26R18S2 25 (by decide) t3659 p148 (by decide +kernel) (by decide +kernel)
lemma p356 : Good s v356 := Short.verify (d:=stride) hs stream_ok v356 [(0xe8d81064fa733a881d85e6565017b122c0d000000000000000000000000000000000000000000000,group22), (0xddea6e9489a3aded0da5ea5009030a51fa9a922d97874d9d62199cf339667755ec,group23), (0x3c0f002000028c0a68018000e0000d38000000f07000880038671aeb802,group24), (0xf457c40d7a55c234eca69d507b6a58a801400000000004801a000b438cd307000981600000e06400,group25), (0xa19c9b2390f9e0e756fb778ef33005cc16e91eac02ab780294dfc6a79d3416a8e46105f86b038db,group26), (0x1831cdc5b5ee28a8688b028c5ab28fd053199,group27), (0x120008a00017000e006400000000000d0036001ce700007a00000000000000,group28), (0x2445c3595260d9500000000000000000000000000000000000000000000000000000000000000000,group29), (0x3e3563e5289210f706b5e7538beee4bcbd663858f12e8a47752472e54812527abb0c47143804c513,group30), (0x38371e46e96e198cc9292aab268ad5,group31), (0x3800b02800f0000000000001b0000000000000000000000000000000038000000000000000000000,group32), (0x1a0c80150000000017002cdc56006000030100074000781900180f000700000000000004003c00,group33), (0x64005838001400002520000806c0030000d01800001200800b8000982e0004005800bb8000681c0,group34), (0x55c006000000000a00149b65d18360000e088014074008ec08000003800010000048070006098002,group35), (0x4d343c2932000f819f064db40a03bcf44c0780c0,group36), (0xc244f93f72f5b1b793c9150e0c772010000000000013c0001908bd0280000000000220000d4f6801,group37), (0x683acb67100143c00018b6f47ef6211d19b3dc733433bc0af8d72d032099da735326c1759ea2f635,group38), (0x35dc079622db40f3494adc2e440396bc8afe000e1af3ee568771234a96f0c600d98a361d481d83a3,group39), (0x40d7953f6e6874f1c335bec4e229577ad75bab746e6f889858e6a52c45b6b25a28c1655cc13f1684,group40), (0x14d0e778bc9e4367375ba556074fd74a77a3edde4422ac8446eb4a732518689f35f280b76c6da9ab,group41), (0x52cb5c0110ca12e22018635acd93a70cd6ba236d12303cc46a5766ecb1b1c15053c8b79542993994,group42), (0xaa6d126487e4b53e86ebe43ca3be560237929a5300000002007dce00092f56cb8e0c129816a9e665,group43), (0x1142ef684d4a681e09e2644d46614c56d8c8550bc77bdd2912896bebd8120ae0669,group44), (0x1300000000000000000000000000000000000000000000000000000000000000000,group57), (0xa02a005ae04b027ead036c22df0248003d8003c05a4e0a56ad8b7be78000000000000000000,group58), (0x36fc0932627bee01e8de884691237109359c6f14c11615e99e75d61f1ca0d0000000000000000000,group59), (0xc03a08a78039c00781830044314615d47749054f802ed66a35cb2d349b40bcc0c02580240077020d,group60), (0x235c8000a8000303730840f0480085c0ec017300000081fab026f062c085400020c401f6090000,group61)] (Packet.join (Packet.add 23 q3658 (Packet.add 8 q3659 (Packet.add 9 q3641 (Packet.add 14 q3634 (Packet.add 29 q3636 (Packet.add 26 q3637 (Packet.add 22 q3638 (Packet.add 14 q3639 (Packet.add 26 q3643 (Packet.add 12 q3640 (Packet.add 25 q3633 (Packet.add 23 q3631 (Packet.add 21 q3627 (Packet.add 10 q3621 (Packet.add 12 q3629 (Packet.add 30 q3623 (partial_zero s))))))))))))))))) (Packet.add 4 q3624 (Packet.add 12 q3625 (Packet.add 11 q3619 (Packet.add 2 p352 (Packet.add 6 p353 (Packet.add 23 p354 (Packet.add 19 q3645 (Packet.add 20 q3647 (Packet.add 15 q3649 (Packet.add 22 q3651 (Packet.add 15 q3653 (Packet.add 29 q3655 (Packet.add 8 q3657 (Packet.add 7 p355 (partial_zero s)))))))))))))))) (by decide +kernel)
lemma q3660 : Good s t3660 := Bundle.recover ready fiveMask_ok wiredM26R6S0 5 (by decide) t3660 p283 (by decide +kernel) (by decide +kernel)
lemma q3661 : Good s t3661 := Bundle.recover ready fiveMask_ok wiredM26R15S3 10 (by decide) t3661 q1406 (by decide +kernel) (by decide +kernel)
lemma p357 : Good s v357 := Short.verify (d:=stride) hs stream_ok v357 [(0xa62d5cc4be3b4a914588836e777a0edc405000000000000000000000000000000000000000000000,group22), (0x2549c9f2bbbc392c864c4d9f56e626f15801c508e8b376cba6482722b48af4629747,group23), (0x2819002000019b1bdc030000e8000c00000001403800e8009b34660ec03,group24), (0x2cd0c3f2579f8867d332f7569ce8b76801c000000000078005002202403b05c00281a00001a04000,group25), (0x5c4edd46f0d8c00dae132c806a24a07501bee68b97540d9cfbcc898ad66eaba3e446c87ce835a5b0,group26), (0x3a013799d9a644949fa73bb0f7958746803b,group27), (0x1b002c90001a0002001400000000010a002a00602900017680000000000000,group28), (0x1b6cb1d67784f8f00000000000000000000000000000000000000000000000000000000000000000,group29), (0x84313166fa10d6ce9a3ecea9c95f6c94060a674db18afdd0a5aecd9b2b4a45e847e8c59a0e5905eb,group30), (0xc023bb6911c96463a9da0d1b00e72b,group31), (0xe801b02000c0000000000000b000000000000000000000000000000000a000000000000000000000,group32), (0x24030014000000000e002a2e8e605800030100054000141b002207801300000000000022004c00,group33), (0x1c00181a0028000017b000120780090000c8180000070300028000c01c002000c000708000182a5,group34), (0xdf400e800000000180167823850040000003001a070002f41300000900009800004802000a02000d,group35), (0x9d9008ea2900334d3163045c008117d8f80e0300,group36), (0x4c8332bdf028136ed66e2d9a0698e0c80000000000197000138338cd000000000001a0002fb8e40b,group37), (0xbe3a0266a106fae0000d93e6b01aaee210f5c9c52e9d1a3e4b0583c15fc8afb62da0bd1d97af216b,group38), (0x13a6053990185d6609fa909fe691a3a5356f0001eb5c207984f19db43f8f94001e76484f847c8085,group39), (0xb677572d8123678891080ed325de3b622fe0e60d4c16c7cebbecbd9ce3246b0a7616d7b9393af2f1,group40), (0x99bc712936490a6bc3afe1999f3b31466e3d534c6cea55e528bee99a977cf4230f3ba1aca01a944b,group41), (0xeed6098098c350c39c05aece37f35a7bc7e6d406d74a92ac74e707edbcb8cdeda3f260f25cba7b8d,group42), (0x9da02067c9ab9a1c5818b59c8a18d8c4ca8b408b00000002c09d26d01583eca0372c1780395980b5,group43), (0x5830b744acf28180a55b5be5f36fac55186d8048c3fa0a93cf4998c8c061d31715,group44), (0x400000000000000000000000000000000000000000000000000000000000000000,group57), (0x2db60b81c005800005e8b4881e2fc6902f30033a0012052800e069778573f0000000000000000000,group58), (0x80a20f55e0ec2a71dc3ad2f477cdd7c703bf098bb986e61acc46e83f092001f48510b0bd9fa9a06f,group59), (0x823805c1202141a8821e027a89f871dd1ad2c4dcc0105e2780b172fc91e0e1c09029801e408c0342,group60), (0x70381800a06ce60bf674deb52008002001ca038906d22f038ea025a00b0068c0004cd904c20f01e0,group61)] (Packet.join (Packet.add 24 q3660 (Packet.add 7 q3661 (Packet.add 27 q3658 (Packet.add 17 q3641 (Packet.add 25 q3634 (Packet.add 27 q3637 (Packet.add 28 q3638 (Packet.add 5 q3639 (Packet.add 11 q3643 (Packet.add 6 q3640 (Packet.add 23 q3633 (Packet.add 9 q3631 (Packet.add 17 q3627 (Packet.add 21 q3621 (Packet.add 8 q3629 (Packet.add 4 q3623 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 13 q3624 (Packet.add 2 q3625 (Packet.add 2 q3619 (Packet.add 1 p349 (Packet.add 28 p351 (Packet.add 29 q3626 (Packet.add 17 p350 (Packet.add 9 p352 (Packet.add 4 p353 (Packet.add 24 p354 (Packet.add 14 q3645 (Packet.add 26 q3647 (Packet.add 4 q3649 (Packet.add 25 q3651 (Packet.add 10 q3653 (Packet.add 22 q3657 (partial_zero s))))))))))))))))) (Packet.add 14 p355 (Packet.add 12 p356 (partial_zero s))))) (by decide +kernel)
lemma q3662 : Good s t3662 := Quick.move hs ready readyGate3 t3662 p283 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3663 : Good s t3663 := shift hs t3663 1140851712 0x1e6600587b001000182f0057d7000a001c0b0057fa001800184d00583a001700186d00585e000a001f3600349f00070026f200323f0012002ce70031ac001d002d660031a80003002f740031920012002da00031cd0009002d870031ba00120027fa0031a60018002b540031a5000d0028220031db00190027e50031f90002002cc3003290001e002ce60031f4000f00286c00320200160028650032040010002f370032a90003002bd700321e000d002c380032480018002bab00333300080029750032ea000d002c0d0033b6001d0045910016ab000600414f00127c000300419a0012fc00060046740012d8001200463c00130d0017004631001a5b000900420d0015e2001b004655001a8900020042ad0013d100020046d30017f6000b004b940017f400010047250013bb0003004bb8001826000b004baa00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3664 : Good s t3664 := shift hs t3664 1140852736 0x1c0b0074e50003002ce60057d7000e002bd700583a0019002c3800585e0013004b620031a5001a0046c8003202001a0046d40032040015004b94003333001a0047250032ea0001004bb80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3665 : Good s t3665 := shift hs t3665 1140851712 0x13ed0074e500020017c10057e4001c00182f0057d70004001c0b0057fa001b00184d00583a001600186d00585e000d001f3600349f00150026f200323f000a002ce70031ac000a002f7400319200150027fa0031a600180028220031db00050027e50031f90002002cc30032900013002ce60031f4000900286c00320200180028650032040011002f370032a90014002bd700321e0002002c38003248000c002bab00333300060029750032ea000b002c0d0033b6000b0045910016ab0007004b620016fc0018004631001a5b001b00420d0015e20013004655001a8900140046c800139a00180046d4001397001100469c0017b8000e0042ad0013d1000b0046d30017f6000b004b940017f4001c0047250013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p358 : Good s v358 := Short.verify (d:=stride) hs stream_ok v358 [(0x31a47ceca4894cd9e54e58e41a1e3908c05000000000000000000000000000000000000000000000,group22), (0x5505ca6a00df4cdce4dabdd99b974af30a45cdea7819eaec9685ae3ae350d030b2893a489d,group23), (0x2804000a00015917240d000050000e48000000d054009000920ced8740b,group24), (0xa99e91d515423286693d9815b4e1d42001e00000000008800700151a0fa803800280a00000d07800,group25), (0xcdea50b6da004201013d8acc7997a022c07c5b560209730e342e584a988b305061edd843cd10b87d,group26), (0xd40e5d9eae18309ecf84973256eaa265f827,group27), (0x19002380001c0008004c00000000008a0016002d6300006a80000000000000,group28), (0x2c4b363c6288cc700000000000000000000000000000000000000000000000000000000000000000,group29), (0x6d8a946a2e2784b5e9c71aac3c8d8670ed2c952281b2fc2f2b10b45087c78a2598a39062fdd9d55e,group30), (0x10225f464264105b4e58d9cd0950a7,group31), (0x58007074004000000000000140000000000000000000000000000000008000000000000000000000,group32), (0xe0c000a0000000013000bc5a90000000083200080003405001e02000d00000000000038005400,group33), (0x1400003a001000003840001305000c8000202600000c05c00900004834002800b800c70000a014e,group34), (0xe2c00c000000000b80093e8bb302e000000e800903800bcc1900000d0000400000281d00280b0008,group35), (0xba3247374c001391674585400902de0ec60a00c0,group36), (0xa41891969b43173883a37bf8018ac078000000000019500015ece4c180000000000140002d712c0b,group37), (0x4c9d36df070272a000184ac67f14ed97361ae88661dd9826458ea6ab82fb8182cf3a2540e677e348,group38), (0x99a0094c01610b825879be9548e3742de391800956113bc60ee065a9a0735c812632d740857202c8,group39), (0x4be6733c785a7aa793590d19df75a579e808ca28b7b531a5ef47b5a1606ed9d2494b3025e440a06c,group40), (0x5d477931f3a2313eedd7e59170155d5389e593d1e59e145a867f882633426bee8ef54d521cdbc245,group41), (0x9915c48033d5d25a281e38a10ba9751cee2c9616711fe06b23eb1f6aa51ad88cc2ce0f5d349cee6d,group42), (0xecb681479a2429b35a790c1b4279b06d0407089a06845919a042ce506662bb031900011003c809ce,group43), (0x416118dd7bd48180a62f26fb9888256c1f1823650eb9c73e0db1b6d94c1aef7709,group44), (0xb00000000000000000000000000000000000000000000000000000000000000000,group57), (0x7824001f8086608dd92d9facb78193001830036097a809362649f7a88000000000000000000,group58), (0x7f8201e902e8000001c715d3ea01675fa370370645c78a864abe6183b76090000000000000000000,group59), (0x1a0078203f009103b70190c41856599fac913d38083481442b177c49a0b5c1106c80b2c03702b0,group60), (0x72800000000001747171d000003540b4818900000b8011081dc02e002d000001cc0518000000,group61)] (Packet.join (Packet.add 10 q3662 (Packet.add 21 q3663 (Packet.add 17 q3664 (Packet.add 1 q3665 (Packet.add 2 q3661 (Packet.add 3 q3636 (Packet.add 17 q3637 (Packet.add 23 q3638 (Packet.add 16 q3639 (Packet.add 8 q3643 (Packet.add 15 q3640 (Packet.add 23 q3633 (Packet.add 2 q3631 (Packet.add 21 q3629 (Packet.add 7 q3623 (Packet.add 19 q3624 (partial_zero s))))))))))))))))) (Packet.add 5 q3625 (Packet.add 21 p352 (Packet.add 10 p353 (Packet.add 29 p354 (Packet.add 13 q3645 (Packet.add 15 q3647 (Packet.add 6 q3649 (Packet.add 28 q3651 (Packet.add 14 q3653 (Packet.add 17 q3655 (Packet.add 11 q3657 (Packet.add 3 p355 (Packet.add 4 p356 (Packet.add 28 p357 (partial_zero s)))))))))))))))) (by decide +kernel)
lemma q3666 : Good s t3666 := Quick.move hs ready readyGate0 t3666 p283 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3667 : Good s t3667 := shift hs t3667 1140850720 0x14290074e500020018000057e4001c00189c0057d7000400184d0057fa001b001c7000583a00160018a000585e000d00237f00349f0015002a1f00323f000a002d540031ac000a002da0003192001500281e0031a60018002bdb0031db00050028510031f90002002ba8003290001300286c0031f40009002bea00320200180028d80032040011002bd70032a90014002bab00321e0002002975003248000c002e860033330006002c280032ea000b002c2e0033b6000b0045cd0016ab00070046740016fc0018004b70001a5b001b00469a0015e200130046d6001a89001400469c00139a00180042ad0013970011004b880017b8000e0047230013d1000b0047460017f6000b004baa0017f4001c00479a0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p359 : Good s v359 := Short.verify (d:=stride) hs stream_ok v359 [(0xd844aad157a8a53354f6cb430f7a28ec03000000000000000000000000000000000000000000000,group22), (0x41107ab596d07b92333072644f4500480a95eb7d0b2c677751d3d679168b9835e63486b9d0e,group23), (0x6c0e00000003bb912409800028000e90000000502400200719c88a2640a,group24), (0x94d6b1065dcaa34b003e6812d1aaea7000b000000000010005002e42613906000883400000c03c00,group25), (0x66bb9b81b98e4a0619e4297a4c84e0a1c16ced1b9cd7657ac3477d832d6581b6e442b36710929f77,group26), (0x1e61f61b22d1c8b57c31b9d98086c1f2b1f00,group27), (0x1d0019c000030014004800000000035d002000356f00002c80000000000000,group28), (0xe91837226656b3600000000000000000000000000000000000000000000000000000000000000000,group29), (0x836829e5fd98a85c662f96da758455e6c79f553a0a2456a3039044d287c4618d94500a9267361741,group30), (0xd821ee76d3164b339e2ca65230a599,group31), (0x6001300000400000000000017000000000000000000000000000000002a000000000000000000000,group32), (0x3808801100000000100027da1de090000d80800380001c0800220e001600000000000006006c00,group33), (0x4c00803c002000001ab0000c02c00e000098260000130240038000381000040068007e000028315,group34), (0x4b400d800000000e800e21b2bf01200012010008070008400b00000100006000006014002e058014,group35), (0x9b92f4686f003b168334055a0603aa39e4048380,group36), (0xf6d490cdc49aae4f525d15040f01401000000000002d10000035db1c000000000000c0003839d01b,group37), (0xaf0e6969a078fb0001c0bec9c65f5bcc8c30848d58fbe72cece07285913d8a6b649a2e21645bc0a,group38), (0x47b20a558c3b4a2c09acde23a660d0cf7ae080199674aed1daab5a973fae0640aa892c28302a813a,group39), (0xadaf5c15c7cae8b79580a0707ab0dada9c6be1e7dc88a4c08744f516dc70626e0b791219e52e8044,group40), (0x934704d4a39e8ae1dc1cedada541af3315694023c9ab2c9b0f366c90bccd69fd2990a17a0d2c6529,group41), (0xc66998291d434a6e0084c484ab0cfde480392270ece1b0ed55f6dbab783a25384d4b4ad1f1a0d2d,group42), (0xe6f63ae728de5d73b944133bc1915477708f6a18ab568a29003cc8d0736974a8db5c0e00277390ca,group43), (0xb29a1c802c8d63008a9d592f30f6e0f23d9da092cd1cbeba31349b639ab5202b4d,group44), (0xf00000000000000000000000000000000000000000000000000000000000000000,group57), (0x3808001800f611c479290a78be81c30034e000a06bd001819c1071578000000000000000000,group58), (0x1a400ebe8a70000002eb7f788100fa36fba88df9c2118aa23575b05d1320d0000000000000000000,group59), (0x34000f00b4c1c900ce054000000000000000006019be0a93822a6bed80c600f01ca0dd803203b5,group60), (0x1188000000000039977246000003d40ee823c00000d801ec00420748096c000017003bc028000,group61)] (Packet.join (Packet.add 9 q3666 (Packet.add 22 q3667 (Packet.add 4 q3663 (Packet.add 1 q3664 (Packet.add 6 q3665 (Packet.add 19 q3661 (Packet.add 13 q3636 (Packet.add 12 q3638 (Packet.add 5 q3639 (Packet.add 5 q3643 (Packet.add 14 q3640 (Packet.add 29 q3633 (Packet.add 8 q3631 (Packet.add 14 q3629 (Packet.add 28 q3623 (Packet.add 2 q3624 (partial_zero s))))))))))))))))) (Packet.add 12 q3625 (Packet.add 20 p352 (Packet.add 19 p353 (Packet.add 13 p354 (Packet.add 8 q3647 (Packet.add 10 q3649 (Packet.add 29 q3651 (Packet.add 27 q3653 (Packet.add 8 q3655 (Packet.add 2 q3657 (Packet.add 6 p355 (Packet.add 21 p356 (Packet.add 12 p357 (Packet.add 13 p358 (partial_zero s)))))))))))))))) (by decide +kernel)
lemma q3668 : Good s t3668 := Bundle.recover ready fiveMask_ok wiredM26R15S3 15 (by decide) t3668 p98 (by decide +kernel) (by decide +kernel)
lemma q3669 : Good s t3669 := Bundle.recover ready fiveMask_ok wiredM26R18S2 30 (by decide) t3669 p83 (by decide +kernel) (by decide +kernel)
lemma p360 : Good s v360 := Short.verify (d:=stride) hs stream_ok v360 [(0x405385285e871734aea510853e5e38e405b78e335574c897a796c300000000000000000000000000,group5), (0x2800010001e680a3800003af7800c613347ca472db1bf6565ec6b56b44a904832660ac384a,group6), (0xda0a2d6d4f11f2614ade7e92c424000000000000000000000000000e000e07000a00150000000000,group7), (0x7a406ea493ec1da578e7234bb1b49857b2299c363db298ece70eb286257a3555a52a256eb1770960,group8), (0x58000780000160280c0000000001b00020003a000014,group9), (0x3cfc77115dc232f3000000000000000000000000000,group11), (0x91aab4e49420819d0768bd58a9d4d98346cf244a63261f4c19e40040000000000000000000000000,group13), (0x30cf5e83da6e19c41861d81193c5c269f0858e12dab20e8dc03c9fd1d66b2548a7a3a9f2704f5f57,group14), (0x5920337b3d5a0c26089a29d1102d8ff5fc17b801ebdf6236aab63c09001806c00070000010000000,group15), (0x38d013cd075ba881afe01bdc8a0781f2fe4955836f934c4599b00a6136171f9419ba88f93a4393,group16), (0x514c9793614b4e3aaf49231607021e3061993c036643a7cdc72aacf8828cb4003002898edeb181e2,group17), (0x5e012e8140012a049fc0a85029701000d0890ec7f744c2ac8dbf5960561b90126ad529094b413d80,group18), (0x7980a2e0e6980170035300016d00100746d7100038019009e00000e0000007000e8000065e2052e0,group19), (0x3280f02a000009dfb29a066e5dda7aed59ad32cce141442291c3b61d0a000000,group20), (0xe800405c00002c007404003b5b44008000507900c800d00400a01e0e8019c65f325f600000000000,group21), (0x7e6413b942abde782d08180122868c2c00ae0000d00000340001c0001800b01e006c00e801c00cc0,group22), (0x9a1210c16db0b6c5a3d630acb66520b56d7e58dab04e9d1cedcebaa8c52261b8ba3cd3de7385b3a5,group23), (0x582209021230200aac000000000000000000000000000000000000000170011c0d08771469069806,group24), (0xcf873848007e6d14eae8d59cd0000000000871e4bf420f0000000000000000060a80143d81100114,group25), (0x378b27cb10d2d600000fb81e7308000000000000000000018e864e0037c22dbd140000069d80033a,group26), (0xebdf8074f817b39c6fac00f23e1a386f9f91e081aa1bcd562b3a7a9d2478bdc9ae73acc4c836068b,group27), (0x35030104207040c4c0c38767c2246050600b0c303248d80d95b18dd5fa8,group28), (0x59d57587480e00003400000000000000000000000000000000000000000000000000000000000000,group29), (0x1e1d2de50f384a48a3385f6065d75233c,group30), (0xa8000020000000003c0002f000000000000000000000000000a8000c8000000000000000000,group32), (0x800000796045ef6000000000000080003c00001e0001400000f0000093f68d80000000000000,group33), (0x3000007400001b60000020000280000740002c00c00000000004c000380000177000000380002c00,group34), (0x355ae11eb0000000000000080001b000001000000040068000241700060003200000500000,group35), (0x1640000000000000000000000000000000000000,group36), (0x2a000000000000000000000000000003c080017eb71233f783cf2b49531c1000000000000000000,group39), (0x5648,group40), (0x4c1a92f4ea5c4002e34f78e846f03e53375fa20b18e724d2c380000000000000000000000000000,group41), (0x2200000002459b98000000000000000000000000000000000000000000000000000d00360002d1,group42), (0x2200000c0001aee3bbf18006800000000,group43), (0x40000000000036000000000000040000000000000000000000000000000000000,group44), (0x1800000000000000000000000000000000000000000000000000000000000000000,group57), (0x1e001340000006da3a41da00001a00369001c00684002d69415b040000000000000000000,group58), (0x3c78000000000000023e689c1080001bf9c46d5d980e8353d0380000000000000000000000000000,group59)] (Packet.add 27 q3668 (Packet.add 4 q3669 (partial_zero s))) (by decide +kernel)
lemma q3670 : Good s t3670 := Bundle.recover ready fiveMask_ok wiredM26R21S2 30 (by decide) t3670 p360 (by decide +kernel) (by decide +kernel)
noncomputable def cells62 : List ℕ := [rawCell3968, rawCell3969, rawCell3970, rawCell3971, rawCell3972, rawCell3973, rawCell3974, rawCell3975, rawCell3976, rawCell3977, rawCell3978, rawCell3979, rawCell3980, rawCell3981, rawCell3982, rawCell3983, rawCell3984, rawCell3985, rawCell3986, rawCell3987, rawCell3988, rawCell3989, rawCell3990, rawCell3991, rawCell3992, rawCell3993, rawCell3994, rawCell3995, rawCell3996, rawCell3997, rawCell3998, rawCell3999, rawCell4000, rawCell4001, rawCell4002, rawCell4003, rawCell4004, rawCell4005, rawCell4006, rawCell4007, rawCell4008, rawCell4009, rawCell4010, rawCell4011, rawCell4012, rawCell4013, rawCell4014, rawCell4015, rawCell4016, rawCell4017, rawCell4018, rawCell4019, rawCell4020, rawCell4021, rawCell4022, rawCell4023, rawCell4024, rawCell4025, rawCell4026, rawCell4027, rawCell4028, rawCell4029, rawCell4030, rawCell4031]
noncomputable def group62 : Short.Bucket s stream stride := ⟨cells62,by decide +kernel,directPush (x:=rawCell3968) (by decide +kernel) q3619 (directPush (x:=rawCell3969) (by decide +kernel) q3620 (directPush (x:=rawCell3970) (by decide +kernel) p349 (directPush (x:=rawCell3971) (by decide +kernel) q3621 (directPush (x:=rawCell3972) (by decide +kernel) q3622 (directPush (x:=rawCell3973) (by decide +kernel) q3623 (directPush (x:=rawCell3974) (by decide +kernel) q3624 (directPush (x:=rawCell3975) (by decide +kernel) q3625 (directPush (x:=rawCell3976) (by decide +kernel) q3626 (directPush (x:=rawCell3977) (by decide +kernel) p350 (directPush (x:=rawCell3978) (by decide +kernel) q3627 (directPush (x:=rawCell3979) (by decide +kernel) q3628 (directPush (x:=rawCell3980) (by decide +kernel) q3629 (directPush (x:=rawCell3981) (by decide +kernel) p351 (directPush (x:=rawCell3982) (by decide +kernel) q3630 (directPush (x:=rawCell3983) (by decide +kernel) q3631 (directPush (x:=rawCell3984) (by decide +kernel) p352 (directPush (x:=rawCell3985) (by decide +kernel) q3632 (directPush (x:=rawCell3986) (by decide +kernel) q3633 (directPush (x:=rawCell3987) (by decide +kernel) p353 (directPush (x:=rawCell3988) (by decide +kernel) q3634 (directPush (x:=rawCell3989) (by decide +kernel) q3635 (directPush (x:=rawCell3990) (by decide +kernel) q3636 (directPush (x:=rawCell3991) (by decide +kernel) q3637 (directPush (x:=rawCell3992) (by decide +kernel) q3638 (directPush (x:=rawCell3993) (by decide +kernel) q3639 (directPush (x:=rawCell3994) (by decide +kernel) q3640 (directPush (x:=rawCell3995) (by decide +kernel) p354 (directPush (x:=rawCell3996) (by decide +kernel) q3641 (directPush (x:=rawCell3997) (by decide +kernel) q3642 (directPush (x:=rawCell3998) (by decide +kernel) q3643 (directPush (x:=rawCell3999) (by decide +kernel) q3644 (directPush (x:=rawCell4000) (by decide +kernel) q3645 (directPush (x:=rawCell4001) (by decide +kernel) q3646 (directPush (x:=rawCell4002) (by decide +kernel) q3647 (directPush (x:=rawCell4003) (by decide +kernel) q3648 (directPush (x:=rawCell4004) (by decide +kernel) q3649 (directPush (x:=rawCell4005) (by decide +kernel) q3650 (directPush (x:=rawCell4006) (by decide +kernel) q3651 (directPush (x:=rawCell4007) (by decide +kernel) q3652 (directPush (x:=rawCell4008) (by decide +kernel) q3653 (directPush (x:=rawCell4009) (by decide +kernel) q3654 (directPush (x:=rawCell4010) (by decide +kernel) q3655 (directPush (x:=rawCell4011) (by decide +kernel) q3656 (directPush (x:=rawCell4012) (by decide +kernel) q3657 (directPush (x:=rawCell4013) (by decide +kernel) p355 (directPush (x:=rawCell4014) (by decide +kernel) q3658 (directPush (x:=rawCell4015) (by decide +kernel) q3659 (directPush (x:=rawCell4016) (by decide +kernel) p356 (directPush (x:=rawCell4017) (by decide +kernel) q3660 (directPush (x:=rawCell4018) (by decide +kernel) q3661 (directPush (x:=rawCell4019) (by decide +kernel) p357 (directPush (x:=rawCell4020) (by decide +kernel) q3662 (directPush (x:=rawCell4021) (by decide +kernel) q3663 (directPush (x:=rawCell4022) (by decide +kernel) q3664 (directPush (x:=rawCell4023) (by decide +kernel) q3665 (directPush (x:=rawCell4024) (by decide +kernel) p358 (directPush (x:=rawCell4025) (by decide +kernel) q3666 (directPush (x:=rawCell4026) (by decide +kernel) q3667 (directPush (x:=rawCell4027) (by decide +kernel) p359 (directPush (x:=rawCell4028) (by decide +kernel) q3668 (directPush (x:=rawCell4029) (by decide +kernel) q3669 (directPush (x:=rawCell4030) (by decide +kernel) p360 (directPush (x:=rawCell4031) (by decide +kernel) q3670 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma p361 : Good s v361 := Short.verify (d:=stride) hs stream_ok v361 [(0x1921e9f3686f174656a4f8e027b96f3c00000000000000000000000000000000000000000000000,group22), (0xc1bd91956f04077061d1ce99cdfd1f37ae6dc848415cc197d5e6facb42a0d065eee2c49ac,group23), (0xd97590000000,group24), (0xcd0000000000000a1c158e6f9854e628000000000000000000000000000000000,group26), (0x1f800000000000000000000000000000000000000000000000000000000000000000000000000000,group35), (0x1be8166517720202c9d14e000020,group36), (0x37a000000000000000000016e0f11d00000000000000001efb0c1c,group37), (0x18002001c001e000c0000000000000000000394e5000000000000000000000000000000000,group60), (0x600120038004ae0048000000000000d801700160068000000e003c00540090000002c00310000000,group61), (0x28000e0006000008000c0036a02c1c04c1801012000003800000000d8008001400037a0000005c00,group62)] (partial_zero s) (by decide +kernel)
lemma q3671 : Good s t3671 := Bundle.recover ready fiveMask_ok wiredM26R18S2 35 (by decide) t3671 p360 (by decide +kernel) (by decide +kernel)
lemma q3672 : Good s t3672 := shift hs t3672 2181038080 0x13a50074e5000300121d0057d7000e00129900583a00190012d200585e00130016350031a5001a001751003202001a0017450032040015001be8003333001a0017b40032ea0001001c2c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3673 : Good s t3673 := shift hs t3673 2214592512 0x18210074e50003001d480057d7000e001d8600583a0019001d9c00585e0013002c8b0031a5001a002d0d003202001a002d290032040015002f32003333001a002d800032ea0001002f680033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3674 : Good s t3674 := shift hs t3674 2214625280 0x1d480074e50003002f420057d7000e002d0d00583a0019002d2900585e00130044580031a5001a0049fc003202001a0049e100320400150049d7003333001a00454d0032ea00010049dd0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p362 : Good s v362 := Short.verify (d:=stride) hs stream_ok v362 [(0xf0000000000001e0,group61)] (Packet.add 16 q3671 (Packet.add 13 q3674 (partial_zero s))) (by decide +kernel)
lemma q3675 : Good s t3675 := Bundle.recover ready fiveMask_ok wiredM26R15S3 20 (by decide) t3675 p360 (by decide +kernel) (by decide +kernel)
lemma p363 : Good s v363 := Short.verify (d:=stride) hs stream_ok v363 [(0x1c5a0000000000000000000000000000000000000000000000000000000000000000000000000000,group58), (0x19bd6916907186d013b,group59), (0x1c00000000000000000000000000000000000000000000000000000000000000000000000000000,group60)] (Packet.add 18 q3675 (partial_zero s)) (by decide +kernel)
lemma q3676 : Good s t3676 := Bundle.recover ready fiveMask_ok wiredM26R12S0 5 (by decide) t3676 p360 (by decide +kernel) (by decide +kernel)
lemma p364 : Good s v364 := Short.verify (d:=stride) hs stream_ok v364 [(0x25b80000000000000000000000000000000482a05c165f5834d08403430e2b800000000000000000,group39), (0xc29,group40), (0x20547e000000e212bc00000000000000000000000000000000000000000000000000000000000000,group42), (0x280056180000cf25f51b000f000090d06,group43), (0xa000000000000000000000000000000000000000000000000000,group44), (0x1100000000000000000000000000000000000000000000000000000000000000000,group57), (0x50160061c0014125e63d190347000b00357002400736006ab19335088000000000000000000,group58), (0xf5440980a3100000008d4669db023479aec2a17324df53c23076eb07ce4070000000000000000000,group59), (0x283400020007400b801000000000000000000000f00000000000000002400640001000e801400360,group60), (0x280000000501400000203208001c0014000c0000c180000050000,group61)] (Packet.add 11 q3676 (partial_zero s)) (by decide +kernel)
lemma q3677 : Good s t3677 := Bundle.recover ready fiveMask_ok wiredM26R9S0 10 (by decide) t3677 p360 (by decide +kernel) (by decide +kernel)
lemma q3678 : Good s t3678 := shift hs t3678 68719476736 0x33d10074e500030012d10057d7000e00141500583a001900144000585e00130011550031a5001a0011e4003202001a0012230032040015001773003333001a00135d0032ea00010017720033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3679 : Good s t3679 := shift hs t3679 68753031168 0x125f0074e500030010c40057d7000e00113b00583a001900116400585e00130014520031a5001a0014f0003202001a001547003204001500193c003333001a00156b0032ea00010019710033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
