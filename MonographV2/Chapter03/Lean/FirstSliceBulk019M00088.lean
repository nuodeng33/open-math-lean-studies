module
public import FirstSliceBulk019M00087
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
noncomputable def rawCell10811 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 5838)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9187 : ℕ := Short.expand stream stride rawCell10811
noncomputable def rawCell10812 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 3613)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9188 : ℕ := Short.expand stream stride rawCell10812
noncomputable def rawCell10813 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 7886)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9189 : ℕ := Short.expand stream stride rawCell10813
noncomputable def rawCell10814 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 5854)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9190 : ℕ := Short.expand stream stride rawCell10814
noncomputable def rawCell10815 : ℕ := by
  run_tac
    let w := short (thin 10 0xad8018c04ae1e69726b32ce8445d2aa0ba9c716b48e2ea938509cd541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9191 : ℕ := Short.expand stream stride rawCell10815
noncomputable def rawCell10816 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 7883)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9192 : ℕ := Short.expand stream stride rawCell10816
noncomputable def rawCell10817 : ℕ := by
  run_tac
    let w := short (thin 10 0x20eca18c96ae435d72847ace0d20d10b8ba1e216ae002e9bfc50b768a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9193 : ℕ := Short.expand stream stride rawCell10817
noncomputable def rawCell10818 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x1e000000000000000000000000000000000000000000000,22), (0x180000180003c709740d000028000f34000001804800b800000011d600c,24), (0xeb1ac0b8c8409f5bd29304a6762015d001d0000000000c0018000676b8dc01800580600001400c00,25), (0x2a96e9d8caeae4000203d17b6f4ce00000000000000000638ec88ab4c3c4bf8f0d5bba0a413204e4,26), (0xa2d75370e9b5923cabf3bcc9b0d3a16f0636,27), (0x16001170000d00280030000000000121001a00208f0001e280000000000000,28), (0xf231c71f97aa2900000000000000000000000000000000000000000000000000000000000000000,29), (0xdf7b52c994e517455735e0272803812326340558625a509d1ee0d0aad9e7dbab0bec34a395ed29e1,30), (0xd83bb65f4f6452654e49bf94b1e585,31), (0xc801d06c00b8000000000001b0000000000000000000000000000000010000000000000000000000,32), (0x3a0e801c000000000400355bac2048000a00400440001806002207801400000000000010006800,33), (0x3000200c0034000015d000100740068000a01a00001906c0058000b812005c00680062800088127,34), (0x3e8002800000000e8014c7a2340340000c0b000d01c00b400200000c8000500000440a002607001b,35), (0x1434ae341a0014978b013fb20602afb8f80c0380,36), (0xe503471c3100ed623cb6ec4e00032028000000000037100003a6e4c1800000000000a0001b542015,37), (0x2ce4f81dc2064070000b04fa6e1f97ee4960648b1d5f84aa5e3a387db76eaada76bdde3db59d14d9,38), (0x6084003d8c261949bb9b5e916d07dd468d3e000b755453174ab123245cc3ac0001c665bd4ece0360,39), (0x54c10799dabf00bbdc9127b7b15224ceb38035677c406f492835e1b8457b349794e2e41d2a850f93,40), (0x7a95ce0546e076a87533dcab25831b5a5930eb8bc99fd1711028d43f118b168d35f27244baadc607,41), (0x38d2de834c1c5eadd414323508835432647668445c9b4c6991885fa36c2dc222bd11b8d252f5f555,42), (0x1d1002e5836cb7e9abc30ee1eab9fcc6c4a7cd4900000000e0009a00005790d512f400280166eb54,43), (0x1de04a5f5a6f6036026593132463ab36662ad51c50792f463eb577472d16dc79c0f,44), (0x1600000000000000000000000000000000000000000000000000000000000000000,57), (0xa00008030000fa001fda6dd7a5ef10400190022400280028c003aae676b388000000000000000000,58), (0x94ca0b811a15714432bbf172831e0eae9c7595974cf8e6f52ecd5132b300a0000000000002000000,59), (0x380c0681e00240078009003c5459eb3a74d7d00230011227926e66dcbee00140006c003801e00260,60), (0x3606800060020d81114a60d0540004c007800f00396283204801900260060000240d002a010000,61), (0x1020000000da440028000400000000000000000005c1c0322d7700a02800480170000f779e018018,62), (0x7009000e0,63), (0x80000000000000e00000020130380000000d354d3c2cd00000,64), (0xb02200000000000000004021a00000000000000000000000000580001c1a01c04000000000000000,65), (0x18078000000000000000000000000000103c0000000000000000000000000000000000000,66), (0x501a06c000000000000000090100c01800000000000900060e00c0000000000000000,67), (0xd02e0000000000000000000000000000180002a000000,68), (0x100000000481100b806026700401000000000000000000000501101000000000000000000,69), (0x60440900000000000000800000003c01032000000000000000000040d016000220,70), (0xa8180901c0c02a0000c0001a00000000000,71), (0x8d6600000000040d80000000000000000000000000000002e0000050000000000000000000000000,72), (0x2000000002c01000000000000000000000000000000000000000000000000000000000616,73), (0x601da0000000000000000000000000000001c1305000000000000000000000000080000000,74), (0x2000000000000000000000000000000000000000000000000000000003c00030d0000000000,75), (0x300000000000000000000000d0000000000000000000000000000000000000000000006000000000,76), (0x7400053200000000000000000000000000000000000000320000000000000000000000001500012,77), (0x1a000000000000000003b48aeec70fb08c9db294a07d6c79600000000000000000000000000000,78), (0x31982bac000e0a0000000000000000000000000001805e60,79), (0x603000000000000000000000000000000000000040200009000000000,80), (0x60030000000000000000000000000900a00001500000000000000000000000c005400,81), (0x1dbd34f4803c0000400000000000000000100e000000000000000000000701a0000000000,82), (0x1a068000000000000000000000002240f0000000000003000000000000000000000000000,83), (0x78180000000000000000000000000bbc15000060000000000000000000000000,84), (0xf02c000000000000000000000a83600000018000,85), (0x380f0000000e0000000000000000000000000000000080400000000000000000000000000,91), (0x16000000000000000001c1b000000000000000000000001806800000000000000000,92), (0x1600000000100b8000,93), (0x8006000140001a000000000000000000000000000000000000902a0000009800000000,94), (0x1406000000280000000000000000000000000000007e0000040000b80000500000000,95), (0xc42d39b5f4a05400000000000000000,96), (0x2a500000f0000000150000000008000000000c000150000000000900000000000000,97), (0x200048000000000000000000000000000000000e820001000000000000000013382400740000000,98), (0x701d500031000000000000000700000000000000000000000000001e8000000000001b,99), (0x3930005c0000000000000000000000000000001601c003000000000,100), (0x40000000000000000000000a020003000000000000000000000000000000000000000000000000,101), (0xd015706400000000000007809000a00000000000003c00000008000000000000028020,102), (0x83c005d501482a41710dcea506206349f6e3b0d7b500060000000000,103), (0xe026d538000000050000000000000000000000000001901800000000000000000000000000003400,104), (0xf0380c3c000000000000000000000098140c84c000000000000000000000,105), (0x9b800000003780000000000000100e01c0000000000000000000024088248,106), (0x1e0000000000000000a8000000000000000200000000000000000000000000000000,109), (0x900000000000000b00000000000000d0000000000000110000000000000005000000000,110), (0x1800000000001008836000000001e0e82c000000001c0a00e0000001800000200000000000000000,111), (0xf00000000001400000000034000000001208000000000d0200e800000000802007000000000b8340,112), (0x5c0e000000001106c16000000000400000000000000000006078000000002818078000000006c00,113), (0x681900000000000000000320381a00000000000b816020000000000000000010030160000000004,114), (0x3c1c000000001003c1a000000000d0780f0000000000701400100000000001e0181600000000001,115), (0x5400000000030070380000000000000000582e060000000000401305c0000000020130180000008,116), (0x2800000000300480000000020180b000000000201e05000000000e00e0028000000002405,117), (0x1306007078000001a0141b07000000000701d07400000000641000400000000600f001c0,118), (0x8360303a0000000000000000000000001e02010000000000d00c03,119), (0xe2b5093705a98c100000000000000000000000000000000000000000000000000000000000000000,128), (0x2dab5b6647b0d08b12b81902416c11b15d7e4361c73dbf2f84e2b957c6898d5cc663646e2964c9a2,129), (0x9881565fa348eae3e2c81c612a1fb423159f295e5c33b20a71a885eef24d16a81af3c92602820d73,130), (0xc5ebc03817f405ad17673107ed236f949825039acf7a7d133e9f5f9ee90b716611eebad2f8531c8f,131), (0x720000000fcad00d028a656af1e3a9488d87a43978d05ea0b0021da8077b10cbb6409d84db8571c8,132), (0x80000000000000000000000000000630000008cedd9be8d1c6914071f0cd000007b60000e1276dc,133), (0x60c1b221058375e5d9a0e0240005a885b40000000000007800000000000000000000000480004800,134), (0xb5f06762a46e0a4f0890933163aeee9e890e3560787836d4c7ea36200f731dd1e1dc769be9d6da9b,135), (0x8320fb11bace23cb8875cb86c6d1a85ddb345b5049887cad9899d62cd9b8a132f84fd8585fd60b6a,136), (0xeb6056a745dc1d1f00eca791920c1001ba1070a3068293eb103b429b3bbd90e1a883bc63272b9e2b,137), (0xd633d40a5ac287d7a11a2dd98d88d3561d3d98bde922cd425d16acd481469190304008a59c10a992,138), (0x633956264b383cc087cf9afbad6ec51df4341043dd282ccdb47589e7d8a7605ad64e3ac7021c767c,139), (0xd48ce047150c2b08b635356ddcc49ea3bb3b3f038c98dceda2df367602fa14f2872ae71ce353504b,140), (0x31e0256302d07741d7556b235f3416a8a3e49060a1ca0e79a04901332eb1b2fd3929fe6f6ae0196f,141), (0x3caf0ac0c8b6b9d1d1375bc359152bac5918d170b98b38218a6a68e6cf90a3e05f741ecca7c9de0b,142), (0x7722e378bcbb1745f4ede54c859185ced4c4c301842d7e769ada1225107096d433d25aab8c95d993,143), (0xee407da703e2faf1edab7765b4ddcb0ce74eba1278d15ea80aaa97e2c2e37f52087a88f3071736c8,144), (0x28ec4734e749bc419425cce09deae476eaa9bf75e612af411ac8df1a72ac9df2b73a168211376c17,145), (0x4aefa0e4e72567a3ed4635460d18f88c8800aba09bd096e6776f902dc984499186d10e56f23145da,146), (0xdf2cb14c575f1afbb5d0c9464405374de8a3d20d3ca1cd332d7f7a286bd29d89c9dd681a6b44378f,147), (0x5e38fdde5d569cd80aaeb097da6eb816f271332ef0a047b0b3c8e75aa8ebe3dc4312b539992434d2,148), (0x558b5b0065d367d807a7ce3d6b489230f0e6047a7567180a32ad51ca4da733cc4e040104756200b7,149), (0x6037e490840638f426fab2a7541250ec6a5ecbd200e0f6236f568f1d5f850fa5068701ad55c4f72b,150), (0x1c00351aae1077493d808902ea8a39a6bf5e6ce9ef266a9b8c4406f54dcd5ef68abbfa0326973,151), (0x65e0061a9b7819a09a0e936c6ef28bbad67dd48868c76cb2d00659db2f64ab9082d512ee2c7f311,152), (0x5ad9094ebd2556b2db5bf4860a6340761a0d802b95174f487947b8c596dee2686f4e066c4651977d,153), (0x5902fc51d56f21be85c552038de57d2df8e413741a99e94508b91d213125a03caa20b9ab0ad8ce53,154), (0x304cb42c2792d4bc11bbe417630d183e6ecc930374b43afae66390716e8b12939933dceb1224c051,155), (0xbed547f0d8af643e16a3b17303af278760321fc7f1cf76067493e89ac99b2cb1cab7b0efb0bb065c,156), (0xf5e98e2243e585b1f8c157347ec9c8e3c8445c59a412cf3437c84930bf4d30cfd2e84553a4229b0a,157), (0xdc7cf92f26566c9f446c7de141f991f6563c208f2e3c8ad26f98b6e566e60fa6f60b8af1a527bfca,158), (0xcd9d080e0f5449b53a1dadc6a3e728aa11b333343cf6a50b75616bbbdae9a1eaab9ef24f62327b93,159), (0xce486777ba3e9cc50a218aea4897767f96f16b6c632751538444d58c7a49413b22f0e13672b92c2c,160), (0x60b3cde4389ce95c1551df398d7aea3b08bd232eb6e9a1cf2354e8cbf7462159ae8934989a73715d,161), (0x754fca265627259b6b77d8436a35cc34f7ca73c7192c9dae4259763965fdc28989fa0d17b170adf2,162), (0xef1730c1acc5f7def0301dcdebb72b28f0f90bad26b9cc4cb40b4b816ea8340649f9d8d51da4cfb7,163), (0xf263d188b0ae775f34c144db79e6485dce539c581cc50a9d4c358dbd6b62b5d273a842448ad9d8a3,164), (0x5c47219b315ebb2c7052ed9549d79496d88b9059919285450bd6541b8d324f0f7577624ab8fec3bc,165), (0x8e08730f9584cef87bc556a89f2b2a7cc53c6c589b3cec6ad9409dc1b6131ef73bbce2be8efc530c,166), (0x3b265eee48f2f52a25214ae9e662a18f11e12212bcb07f3dae764adb2e68305a8898b13bec913356,167), (0xa3aa6c88ad55650253837af4d408d9dc3847c4ac2abbb9d28fac7adb939abbf1b751a3b2cbdcf11c,168), (0x25a,169)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v1624 : ℕ := Short.expand stream stride rawCell10818
noncomputable def rawCell10819 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 5856)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9194 : ℕ := Short.expand stream stride rawCell10819
noncomputable def rawCell10820 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 3524)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9195 : ℕ := Short.expand stream stride rawCell10820
noncomputable def rawCell10821 : ℕ := by
  run_tac
    let w := short (thin 10 0x130401ae5cae6359732af2ccba6ad1aa55a7b0aaafd9569ff2a088ce01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9196 : ℕ := Short.expand stream stride rawCell10821
noncomputable def rawCell10822 : ℕ := by
  run_tac
    let w := short (thin 10 0xec4019af4ae677972c6b2ce64c5d1a5d5a354aaafc5569fb2a0bfe541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9197 : ℕ := Short.expand stream stride rawCell10822
noncomputable def rawCell10823 : ℕ := by
  run_tac
    let w := short (thin 10 0xf6c019afcae649972cef2ce7585d1c255a34baaafef569f8aa0bf6541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9198 : ℕ := Short.expand stream stride rawCell10823
noncomputable def rawCell10824 : ℕ := by
  run_tac
    let w := short (thin 10 0x13a001adfcae976972c932ccc6ead3d8d5a384aaa25b869fdea0bf1541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9199 : ℕ := Short.expand stream stride rawCell10824
noncomputable def rawCell10825 : ℕ := by
  run_tac
    let w := short (thin 28 0x8c010710014e4c0e2740093db024a532d58fa552e64af308970b7f2b4d7e5d3ac4a761b94a6cb28a5da5b324cad67795a5d7560c6eabceb0af7b1a9270954cd2ea9be055b395aa66af5504b702bfbd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9200 : ℕ := Short.expand stream stride rawCell10825
noncomputable def rawCell10826 : ℕ := by
  run_tac
    let w := short (thin 40 0x3cd020710028e4c0c2740173db014c4d29d4a6592f6cbd5e8946c7d2ca4ee54b26cb22ea97059f2b56b65c9954a25cc97c6112bd6fe5b1afcb0758946c372b4d965c4bb4a864995acef2f4baea3181d4397f14c63754a7585bbe4549376ab669b508e12a11a5d4b7c0a8272b50cd5ea5896e01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9201 : ℕ := Short.expand stream stride rawCell10826
noncomputable def rawCell10827 : ℕ := by
  run_tac
    let w := short (thin 10 0xde4019724ae334972b672ccbd2ad4d78ba2e4aaa6af568d5aa0bda541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9202 : ℕ := Short.expand stream stride rawCell10827
noncomputable def rawCell10828 : ℕ := by
  run_tac
    let w := short (thin 10 0xe4c019844ae61b9726cb2cccfead1ac55a9d416af81568e56a09abd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9203 : ℕ := Short.expand stream stride rawCell10828
noncomputable def rawCell10829 : ℕ := by
  run_tac
    let w := short (thin 28 0x320104d0014e700e1c98092980245ad2d5e0e552c6caf5eb9706112b45be5d06d14775894a9f528986e5b1b2cad33495b2642e0cfeabcc10af358a933a82ce6bc59bf6d5b398aa66bd551f02a29cad41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9204 : ℕ := Short.expand stream stride rawCell10829
noncomputable def rawCell10830 : ℕ := by
  run_tac
    let w := short (thin 40 0x2b00204d0028e700c1c9817298014b2929cb5a5919b4bd332946f072c98fa549de4b21489705a72b4b3e5c8adca258d97cbd72bcc225b0b7cb00da286eb12b53ea5c30dca836595a6692f64c85349e8a34b814c67f54a6085b98dd499d617732628a750514d78ab7eda8273150cd7aa5be0541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9205 : ℕ := Short.expand stream stride rawCell10830
noncomputable def rawCell10831 : ℕ := by
  run_tac
    let w := short (thin 10 0xe6801b174ae4fa972bb92cd4a6ad4f48ba4d3aaa731568d7aa0bd5541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9206 : ℕ := Short.expand stream stride rawCell10831
noncomputable def rawCell10832 : ℕ := by
  run_tac
    let w := short (thin 10 0xe7001af5cae7589729f52cce86ad1ae55a9e916afdb568e62a09af541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9207 : ℕ := Short.expand stream stride rawCell10832
noncomputable def rawCell10833 : ℕ := by
  run_tac
    let w := short (thin 28 0x630107d20154bc0e1ce00939a024c072d555ca50e914f1df2b0bd72b58ba5d2e61470da28a1e0509d625b27d4ad5dc95a713560e86aba94d4f35ca933d22cd34ea9ca2d5b5fbaa72b3551fb6a29cc541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9208 : ℕ := Short.expand stream stride rawCell10833
noncomputable def rawCell10834 : ℕ := by
  run_tac
    let w := short (thin 40 0x3d00207d20294bc0c1ce01739a014d3929d80e592cbcbd186286aae549e0e54bedcb257497123b2b4b4e5c99c4a21d22bc3be53d7ae5b3174b05cc2861b45343c0ac3ac4a84fa95abb92f4e26a34a88a3a7f14c7435494a6ab99fd499821765e950a7a451269d4b945a82bf750e566a5bf6d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9209 : ℕ := Short.expand stream stride rawCell10834
noncomputable def rawCell10835 : ℕ := by
  run_tac
    let w := short (thin 10 0x14bc018ef94e0da2b21e054e72ead34255a689aab28b5697eea0cacd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9210 : ℕ := Short.expand stream stride rawCell10835
noncomputable def rawCell10836 : ℕ := by
  run_tac
    let w := short (thin 35 0xc6008ce40e1f480452f036738058e6806b4e4b5603954b2f2a955caaaba4b82d394a671288748a98ef9495eb970c5d2c5730aa06d1420f0298eb12993ea55aee4ab389a8f397560cfeadcc10b32f4aa8d09561a26a89ae54e9e91569a752e516ae2fdd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9211 : ℕ := Short.expand stream stride rawCell10836
noncomputable def rawCell10837 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 7841)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9212 : ℕ := Short.expand stream stride rawCell10837
noncomputable def rawCell10838 : ℕ := by
  run_tac
    let w := short (thin 10 0xe6401ad2cae35e972b972ce5a05d1b2d5a7a5aaa697568d52a0bd8541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9213 : ℕ := Short.expand stream stride rawCell10838
noncomputable def rawCell10839 : ℕ := by
  run_tac
    let w := short (thin 10 0xa3c019b04ae35f9726bd2cd2e05d1a255a365aaa709568d2ea09aa541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9214 : ℕ := Short.expand stream stride rawCell10839
noncomputable def rawCell10840 : ℕ := by
  run_tac
    let w := short (thin 10 0xe2001ae64ae5bf9726bf2ce4f45d3e8d5a344aaaf63568e12a09a5d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9215 : ℕ := Short.expand stream stride rawCell10840
noncomputable def rawCell10841 : ℕ := by
  run_tac
    let w := short (thin 28 0x360107060149a00e1c400928f0245632d4cca554944af58d970b992b4d825d2f5ca730894a2df2896fe5b1afcad35e95a5b15624f45ba5c0af7d1a9268954cd96a99ac55b9d416735e2d1ec6a29c2541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9216 : ℕ := Short.expand stream stride rawCell10841
noncomputable def rawCell10842 : ℕ := by
  run_tac
    let w := short (thin 40 0x2990207060289a00c1c401728f01479b29cac6591a3cbd5b09466652c97a2549c1cb22b59702912b4baa5c8b74a292897cb1b2bd7325b1b04b05eb9466112b45be5c2dfca835f95a6bd2f4b62a319354396414d27a2c92e05b981d4997f1772e4288d12a11b2d4b358a833a828e6bc55bd8d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9217 : ℕ := Short.expand stream stride rawCell10842
noncomputable def rawCell10843 : ℕ := by
  run_tac
    let w := short (thin 10 0x9b801aea4ae16f9725c92ce9fc5d4cd0ba43daab3a82ea6bc50972541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9218 : ℕ := Short.expand stream stride rawCell10843
noncomputable def rawCell10844 : ℕ := by
  run_tac
    let w := short (thin 10 0x9a001ac6cae3089722df2ce5445d1a655a99a16a6b156a75050cd78a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9219 : ℕ := Short.expand stream stride rawCell10844
noncomputable def rawCell10845 : ℕ := by
  run_tac
    let w := short (thin 28 0x2a0107ac014fa40e13400926e0242ef2d4618a510814f1d22b0b1b2b57525d0ef9475eb94ac5d288c225b0b7cad2e495a76f5625445bd3f8af34ca933342cd0f6a99ae55b9e91669a7550d62a2cea0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9220 : ℕ := Short.expand stream stride rawCell10845
noncomputable def rawCell10846 : ℕ := by
  run_tac
    let w := short (thin 40 0x2b70207ac028fa40c13401726e01456929c5de591984bd14a28630c548cca549a8cb253e970ae92b45225c8a24a22102bc3a453d6365b2ea4b01df286bd72b58ba5c1844a816f95a5c92f4edea34b18a3a8914d2a22ca9fc5bc9e8a94b81772d028a6685121ed4b35ca833d228d34ea59ac541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9221 : ℕ := Short.expand stream stride rawCell10846
noncomputable def rawCell10847 : ℕ := by
  run_tac
    let w := short (thin 10 0xfa4018e914e5eb972c5d2cd44aad2b255a593aaa6b956a7a450a69d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9222 : ℕ := Short.expand stream stride rawCell10847
noncomputable def rawCell10848 : ℕ := by
  run_tac
    let w := short (thin 35 0x540089080e1eb0043e90364d00589b80695a4b51779546612a8618aaa9f4b814894a289288840a98e914958d970ba92c477caa2f5ca262e9586112985be559724ab3b7a8ea255624f45da5c0b3968168ac956164ea89a654e99a15687b52cd72ae4f48a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9223 : ℕ := Short.expand stream stride rawCell10848
noncomputable def rawCell10849 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 7841)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9224 : ℕ := Short.expand stream stride rawCell10849
noncomputable def rawCell10850 : ℕ := by
  run_tac
    let w := short (thin 10 0xe0801ca2cae360972b4b2cea245d1b555a858aaa689568d96a0bd2d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9225 : ℕ := Short.expand stream stride rawCell10850
noncomputable def rawCell10851 : ℕ := by
  run_tac
    let w := short (thin 10 0xe0c01c944ae5cc9726c12ce58c5d3e255a36aaaafa3568d12a09b2d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9226 : ℕ := Short.expand stream stride rawCell10851
noncomputable def rawCell10852 : ℕ := by
  run_tac
    let w := short (thin 28 0x65010a68014f580e1c18093820245b52d4528a530294f2102b12512b65165d0e914758d94aba92897325b1b04ad5a595b1c356258c5bd448af7c4a926d554e162a99a655b99a16687b551f46a29a2541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9227 : ℕ := Short.expand stream stride rawCell10852
noncomputable def rawCell10853 : ℕ := by
  run_tac
    let w := short (thin 40 0x3e1020a68028f580c1c1817382014a5729cb6a593cccbd56d2862945496c254b054b20552b0a7d2b4ad65c9654a26052bc42053e4a25b4a2cb01d2286b1b2b57525c2e64a836095ab4b2f6386a32765434cda8d2c62caa245b9935499641765af508daaa142c54b34ca8333428d0f6a5be8d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9228 : ℕ := Short.expand stream stride rawCell10853
noncomputable def rawCell10854 : ℕ := by
  run_tac
    let w := short (thin 10 0xf580190814e58d972ba92cd402ad2c3d5a57caaa69956a66850a1ed41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9229 : ℕ := Short.expand stream stride rawCell10854
noncomputable def rawCell10855 : ℕ := by
  run_tac
    let w := short (thin 35 0xca008db40e29a0043d6036706058e0806a95cb52da954f332a8528aa82a9582b594a595289814a990814992897128b2c4748aa2c6ca25d4958b99298d8255ad2cab8e1a8ea01560c9aadcb20b32d7aa8b0f5615f2a8be254e36aa970b152cd32ae4cd0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9230 : ℕ := Short.expand stream stride rawCell10855
noncomputable def rawCell10856 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 7847)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9231 : ℕ := Short.expand stream stride rawCell10856
noncomputable def rawCell10857 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 8043)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9232 : ℕ := Short.expand stream stride rawCell10857
noncomputable def rawCell10858 : ℕ := by
  run_tac
    let w := short (thin 10 0x14d001b0294e92897328b2cd626ad4bed5a95baaaf89568daaa0c2c541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9233 : ℕ := Short.expand stream stride rawCell10858
noncomputable def rawCell10859 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 7850)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9234 : ℕ := Short.expand stream stride rawCell10859
noncomputable def rawCell10860 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 7852)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9235 : ℕ := Short.expand stream stride rawCell10860
noncomputable def rawCell10861 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 8043)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9236 : ℕ := Short.expand stream stride rawCell10861
noncomputable def rawCell10862 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 5854)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9237 : ℕ := Short.expand stream stride rawCell10862
noncomputable def rawCell10863 : ℕ := by
  run_tac
    let w := short (thin 10 0xda801957cae313972b212ccc72ad4b90ba2eaaaa69b568cb2a0be6d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9238 : ℕ := Short.expand stream stride rawCell10863
noncomputable def rawCell10864 : ℕ := by
  run_tac
    let w := short (thin 10 0xa44018b74ae32a9726272ce65c5d4bf8ba97216a6ed568d36a0996541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9239 : ℕ := Short.expand stream stride rawCell10864
noncomputable def rawCell10865 : ℕ := by
  run_tac
    let w := short (thin 10 0xe88019754ae5ad9726552ccc0aad181d5a97f16af91568ddaa09a6d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9240 : ℕ := Short.expand stream stride rawCell10865
noncomputable def rawCell10866 : ℕ := by
  run_tac
    let w := short (thin 28 0x370104e40149780e1d10092910245972d4cda5515acaf1489705d52b45ba5d169ca72cf94a2b72896b65b1954ad31395a5f9560c0aabccb8af303a932fe2ce5c85998dd5b9d61673262d1f22a29bb541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9241 : ℕ := Short.expand stream stride rawCell10866
noncomputable def rawCell10867 : ℕ := by
  run_tac
    let w := short (thin 40 0x2cf0204e40289780c1d1017291014ac129cb2e593f1cbd34794666d2c97b6549d1cb23039705332b56665c99dca22b597c2912bcbaa5b0b74b02d394659f2b456e5c2d6ca832a95a6272f4bf2a3175d4399814c60554a65c5bbc5d49340ab663b50a5fc514b90ab31ba833ac28e64c55be4541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9242 : ℕ := Short.expand stream stride rawCell10867
noncomputable def rawCell10868 : ℕ := by
  run_tac
    let w := short (thin 10 0x990018a24ae15b9725a92ccd7ead25c0ba96816b3ac2ea64c50974d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9243 : ℕ := Short.expand stream stride rawCell10868
noncomputable def rawCell10869 : ℕ := by
  run_tac
    let w := short (thin 10 0x978018a44ae2cf9722b72ccb4aad49e8ba4b816a63756a75850cc98a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9244 : ℕ := Short.expand stream stride rawCell10869
noncomputable def rawCell10870 : ℕ := by
  run_tac
    let w := short (thin 28 0x27010484014ce40e12f0092640242812d565e5529f4af5749702912b45125d48eca72d394a671288b3e5b0adcad2d495a4e7560b4aab9afd4f93d1529702ce5a05999fd5b9821665e9550c6ea2ceb0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9245 : ℕ := Short.expand stream stride rawCell10870
noncomputable def rawCell10871 : ℕ := by
  run_tac
    let w := short (thin 40 0x2a0020484028ce40c12f0172640143fd29c502592db4bd330946b2f2c8cda549ac4b22a0970d692b4a665c984ca253e97cae92bc5225b0a24b091d9465a72b4ce25c167ca815b95a5a92f49cea34990a395414c5a5548d7eab9815499971766395092e0514b40ab33fa8330428cbd2a598dd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9246 : ℕ := Short.expand stream stride rawCell10871
noncomputable def rawCell10872 : ℕ := by
  run_tac
    let w := short (thin 10 0xce401aba4ae2d39726712ce08aad4a88baa7f16a67f56a6085097a541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9247 : ℕ := Short.expand stream stride rawCell10872
noncomputable def rawCell10873 : ℕ := by
  run_tac
    let w := short (thin 35 0x4e008d200e1210043390364bc058990068ff4b5140954b6d2a965e5a9504b829994a6132894fa59aba4a91489702892c64765a169ca233895859f29856e5596a4ab273a8f045560c0aadccb8b331caa92a22e29fc58c9e8ae4b81572d02accfeae4c10a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9248 : ℕ := Short.expand stream stride rawCell10873
noncomputable def rawCell10874 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 7841)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9249 : ℕ := Short.expand stream stride rawCell10874
noncomputable def rawCell10875 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 5799)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9250 : ℕ := Short.expand stream stride rawCell10875
noncomputable def rawCell10876 : ℕ := by
  run_tac
    let w := short (thin 10 0x998019654ae16e97255f2ce5505d4b20ba2d7aab2fe2ea5c850975541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9251 : ℕ := Short.expand stream stride rawCell10876
noncomputable def rawCell10877 : ℕ := by
  run_tac
    let w := short (thin 10 0x9c80195acae2ea9722dd2ce4c85d19355a96416a60756a5fc50cb90a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9252 : ℕ := Short.expand stream stride rawCell10877
noncomputable def rawCell10878 : ℕ := by
  run_tac
    let w := short (thin 28 0x2b0106da0149080e13900926602429d2d4cc25502a94f53e97056b2b4b2a5d2ba4a714894a289288baa5b0b74ad2af95ae6d5624c85bcaa0af326a932c82ccb5ea9c9e8bb4b81672d02d0c0ea2cbf8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9253 : ℕ := Short.expand stream stride rawCell10878
noncomputable def rawCell10879 : ℕ := by
  run_tac
    let w := short (thin 40 0x2ae0206da0289080c1390172660145c729c53a592decbd7999466612c8d1e549c0cb25739705412b4c0e5c974ca20552bca7d2bcad65b1654b05749462912b45125c1754a816e95a55f2f5cdaa316c543312a8d2642ca5505b975d499981765e550a5905116bd4b93d14297028e5a055981d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9254 : ℕ := Short.expand stream stride rawCell10879
noncomputable def rawCell10880 : ℕ := by
  run_tac
    let w := short (thin 10 0x90801a9f4ae1489722892cce26ad4b18baa8916b27a2e92e050cb40a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9255 : ℕ := Short.expand stream stride rawCell10880
noncomputable def rawCell10881 : ℕ := by
  run_tac
    let w := short (thin 35 0x56008d380e1b68042420364e405899806971cb514e954b7b2a8cc25aab9cb830394a5d3288154a9a9f4a92b59705952c55d25a0a44a21449585d52985ba55957cab736a8e713560baeadccc0b32f2aa92c62e2a245899354e9641565af52e4f45e25c0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9256 : ℕ := Short.expand stream stride rawCell10881
noncomputable def rawCell10882 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 7847)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9257 : ℕ := Short.expand stream stride rawCell10882
noncomputable def rawCell10883 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 5807)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9258 : ℕ := Short.expand stream stride rawCell10883
noncomputable def rawCell10884 : ℕ := by
  run_tac
    let w := short (thin 10 0xdb40182a94e2b59725952ccedead27655a4cdaaa64d56a5905096bd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9259 : ℕ := Short.expand stream stride rawCell10884
noncomputable def rawCell10885 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 7850)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9260 : ℕ := Short.expand stream stride rawCell10885
noncomputable def rawCell10886 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 7852)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9261 : ℕ := Short.expand stream stride rawCell10886
noncomputable def rawCell10887 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 8043)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9262 : ℕ := Short.expand stream stride rawCell10887
noncomputable def rawCell10888 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 5812)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9263 : ℕ := Short.expand stream stride rawCell10888
noncomputable def rawCell10889 : ℕ := by
  run_tac
    let w := short (thin 10 0xec801974cae33b972b312ccd3aad4cc0ba2f2aaa681568c76a0bcbd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9264 : ℕ := Short.expand stream stride rawCell10889
noncomputable def rawCell10890 : ℕ := by
  run_tac
    let w := short (thin 28 0x7d01069c014d200e1e50093b20248772d56da552b9caf2a09706072b4ba65d35a4a729994a6132896665b19dcad59895b111560c7eab9a754f2eba933302ccbcaa998155b997166639551e2ea29a0541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9265 : ℕ := Short.expand stream stride rawCell10890
noncomputable def rawCell10891 : ℕ := by
  run_tac
    let w := short (thin 40 0x3e702069c028d200c1e50173b20152ef29d0ee5913795d5bd946b6d2c9f8e54c0acb251b970e612b69e25cd46ca257397c5412bcc0e5b174cb06b49465332b4c265c2ccca833b95ab312f6222a317e543308a8c63f548d3aabbe0d493abab6fbb50a6605117954b302a8332e28cc72a5bc5d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9266 : ℕ := Short.expand stream stride rawCell10891
noncomputable def rawCell10892 : ℕ := by
  run_tac
    let w := short (thin 10 0xd20019504ae2999726132cde52ad4990ba95416a60556a65c5098e541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9267 : ℕ := Short.expand stream stride rawCell10892
noncomputable def rawCell10893 : ℕ := by
  run_tac
    let w := short (thin 35 0xfa0096900e1a7004348036794058ec806cbbcb543b9544de5296da5aa8dcb8a7894b51b2895ce599504a93039705d32c5ad25a14cca2309958b33298cee55acc4ab888a8ef29561f06ad9d5d537ddaa92642e255058975d4e9981565e552cc0aae4cb8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9268 : ℕ := Short.expand stream stride rawCell10893
noncomputable def rawCell10894 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 5819)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9269 : ℕ := Short.expand stream stride rawCell10894
noncomputable def rawCell10895 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 5820)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9270 : ℕ := Short.expand stream stride rawCell10895
noncomputable def rawCell10896 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 5821)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9271 : ℕ := Short.expand stream stride rawCell10896
noncomputable def rawCell10897 : ℕ := by
  run_tac
    let w := short (thin 10 0xd3801ab9cae3039725d32cc9cead16c55a312aaa5d756a66050979541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9272 : ℕ := Short.expand stream stride rawCell10897
noncomputable def rawCell10898 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 5823)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9273 : ℕ := Short.expand stream stride rawCell10898
noncomputable def rawCell10899 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 5824)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9274 : ℕ := Short.expand stream stride rawCell10899
noncomputable def rawCell10900 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 5825)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9275 : ℕ := Short.expand stream stride rawCell10900
noncomputable def rawCell10901 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 5826)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9276 : ℕ := Short.expand stream stride rawCell10901
noncomputable def rawCell10902 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 5827)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9277 : ℕ := Short.expand stream stride rawCell10902
noncomputable def rawCell10903 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 3605)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9278 : ℕ := Short.expand stream stride rawCell10903
noncomputable def rawCell10904 : ℕ := by
  run_tac
    let w := short (thin 10 0x169001a8dcaea7897351b2ce6cead17e55a308aaaf83568eaea0beed41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9279 : ℕ := Short.expand stream stride rawCell10904
noncomputable def rawCell10905 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 5830)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9280 : ℕ := Short.expand stream stride rawCell10905
noncomputable def rawCell10906 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 5831)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9281 : ℕ := Short.expand stream stride rawCell10906
noncomputable def rawCell10907 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 5832)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9282 : ℕ := Short.expand stream stride rawCell10907
noncomputable def rawCell10908 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 5833)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9283 : ℕ := Short.expand stream stride rawCell10908
noncomputable def rawCell10909 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 5834)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9284 : ℕ := Short.expand stream stride rawCell10909
noncomputable def rawCell10910 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 5835)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9285 : ℕ := Short.expand stream stride rawCell10910
noncomputable def rawCell10911 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 5836)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9286 : ℕ := Short.expand stream stride rawCell10911
noncomputable def rawCell10912 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 5837)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9287 : ℕ := Short.expand stream stride rawCell10912
noncomputable def rawCell10913 : ℕ := by
  run_tac
    let w := short (thin 10 0xdbd01a49eae4efd72c7faccb785d1888ba7dd16af742e9f48508a8d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9288 : ℕ := Short.expand stream stride rawCell10913
noncomputable def rawCell10914 : ℕ := by
  run_tac
    let w := short (thin 10 0x25e0a195c6ae4e9d729d1ace4b20d1b00ba32a16af602e9eb050bdd0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9289 : ℕ := Short.expand stream stride rawCell10914
noncomputable def rawCell10915 : ℕ := by
  run_tac
    let w := short (thin 10 0x2668a1977eae4ddd729d3ace54a0d19e8ba36016af4a2e9ec050bd60a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9290 : ℕ := Short.expand stream stride rawCell10915
noncomputable def rawCell10916 : ℕ := by
  run_tac
    let w := short (thin 10 0xd9101a4feae61bd729bbaccbf85d3b90ba33d16a1f7569e9450bd80a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9291 : ℕ := Short.expand stream stride rawCell10916
noncomputable def rawCell10917 : ℕ := by
  run_tac
    let w := short (thin 28 0x3e12912145163a0ae1b220999a2a43ebad51ff552456af27fd7093fab4bbf5d257ea74c7d4a591a8986f5b26eead4e9d5a5682e0bf85bca940f77215267a2ccd8059baa8bb3411666e42d03eea2bd28a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9292 : ℕ := Short.expand stream stride rawCell10917
noncomputable def rawCell10918 : ℕ := by
  run_tac
    let w := short (thin 40 0x2d842121452a3a0ac1b221799a294de681c7d7592256bd488d468ffac984754a6e6b21ecd70419ab521b5c940ea248ad7c4ffabd27f5b177eb04afd4698fab4b235c30dea84ddd5a9d3af4ad05315c0a38d380c5fc2ca54a0bbd20a934f176656288cf4511b00ab75514268228cdc85587dd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9293 : ℕ := Short.expand stream stride rawCell10918
noncomputable def rawCell10919 : ℕ := by
  run_tac
    let w := short (thin 10 0x24f8a192deae2e1d72979acca405d477c1a33316a6aa2e8ba050be18a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9294 : ℕ := Short.expand stream stride rawCell10919
noncomputable def rawCell10920 : ℕ := by
  run_tac
    let w := short (thin 10 0x13d8a1d1ba0e303d725c3ace3ea0d47541a8ef82a6e42e8d54509740a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9295 : ℕ := Short.expand stream stride rawCell10920
noncomputable def rawCell10921 : ℕ := by
  run_tac
    let w := short (thin 10 0x126ca1d2f20e2c8d72607ace4860d4a841a8ea82a6822e8dc8509aa8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9296 : ℕ := Short.expand stream stride rawCell10921
noncomputable def rawCell10922 : ℕ := by
  run_tac
    let w := short (thin 10 0x23a0a193feae4c7d72591acc97c5d15e0ba95082aeaa2e8d04509b90a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9297 : ℕ := Short.expand stream stride rawCell10922
noncomputable def rawCell10923 : ℕ := by
  run_tac
    let w := short (thin 28 0xa369507da516314ae47414949b2a51ee85528755134eaf23fd704ffab69790d256ea74afd4a585a8931f5b1646ad303d5b0b906097c5bc90c0f2bc1532a104e3aa09bd68bb34216669a2d1d54529a08a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9298 : ℕ := Short.expand stream stride rawCell10923
noncomputable def rawCell10924 : ℕ := by
  run_tac
    let w := short (thin 40 0x9122a07da52a314ac47415749b29457681e3dd0910aebd26fd46943ac91ff5495feb2948430401ab48335cd02202269d7c47fabc9ff5b52f2104add4695fab4b0b5c263ea82c8d5a607af617203427c0340b80c4be2ca4860b97f0a995283725900a5420147540b7ad14268428cd3455baa8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9299 : ℕ := Short.expand stream stride rawCell10924
noncomputable def rawCell10925 : ℕ := by
  run_tac
    let w := short (thin 10 0x259ca193f6ae2cad7290faccbcc5d471c1a2f816a69a2e8c4850ba28a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9300 : ℕ := Short.expand stream stride rawCell10925
noncomputable def rawCell10926 : ℕ := by
  run_tac
    let w := short (thin 10 0x1398a1d14a0e2c2d72595ace2f20d492c1a8e382a6842e8d34509890a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9301 : ℕ := Short.expand stream stride rawCell10926
noncomputable def rawCell10927 : ℕ := by
  run_tac
    let w := short (thin 10 0x2314a191feae4afd72585acc9805d17a0ba92582af5a2e8d08509a68a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9302 : ℕ := Short.expand stream stride rawCell10927
noncomputable def rawCell10928 : ℕ := by
  run_tac
    let w := short (thin 28 0x9d29508525163e0ae4629494e62a52d8855323551626af280d7047fab68a50d25eea74add4a55ba892bf5b1616ad2cad5b0270609805bc5e40f2f415324b04e38e09bd18bb3661666ac2d1eb4529a10a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9303 : ℕ := Short.expand stream stride rawCell10928
noncomputable def rawCell10929 : ℕ := by
  run_tac
    let w := short (thin 40 0x9022a085252a3e0ac4629574e629458a81e5b10910b6bd270d46991ac9287549536b2939430481ab48035ccf4a022c4d7c501abc8ff5b514a104bdd4695bab4ab75c257ea82c2d5a595af604e03436c0345b80c4c02ca2f20b92f8a99218371f500a49601471c0b7a31426cc28cd5855bd68a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9304 : ℕ := Short.expand stream stride rawCell10929
noncomputable def rawCell10930 : ℕ := by
  run_tac
    let w := short (thin 10 0x25d8a1953eae2add72957accc1c5d494c1a29316a6cc2e8d5850bc50a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9305 : ℕ := Short.expand stream stride rawCell10930
noncomputable def rawCell10931 : ℕ := by
  run_tac
    let w := short (thin 10 0x23e0a19406ae4add7255baccb505d18a0ba92982af462e8d98509ab0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9306 : ℕ := Short.expand stream stride rawCell10931
noncomputable def rawCell10932 : ℕ := by
  run_tac
    let w := short (thin 28 0x38329119c514aa90e47c1499762a5376855913552506af4bfd70501ab4a9f5d3166a74bdd4a99fa892b75b156ead4abd5a4082e0b505b9838af31415325304ca4c59bba0bb373166f162d1e8c529b30a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9307 : ℕ := Short.expand stream stride rawCell10932
noncomputable def rawCell10933 : ℕ := by
  run_tac
    let w := short (thin 40 0x2f742119c528aa90c47c15797629465081e6ed0921e6bd4acd46c89ac932354a626b21b7d708a3ab49035c9226a24a0d7c97fabca035b153eb062cd4697bab533f5c256ea82add5a957af481053452c0389380c5a82c8c1c5b9300a98bc8365e628a4a6011498ab7741426e628de2c55bd18a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9308 : ℕ := Short.expand stream stride rawCell10933
noncomputable def rawCell10934 : ℕ := by
  run_tac
    let w := short (thin 10 0xaa901a5feae4bdd7299facdca05d17f8ba33a16aee82e8dcc50bc58a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9309 : ℕ := Short.expand stream stride rawCell10934
noncomputable def rawCell10935 : ℕ := by
  run_tac
    let w := short (thin 35 0x70650a1a0ae4671442aa4371f055a5d8a69942159bb414879aa99135a8dbeb8240d4a489a8928359a5fea9280d7054fac58b35a25eea24cfd5895ba98ab755a55eab20414ee502e09805dc5e4132f31685fe2e0ce85898a0ae9298165262addd05e1b98a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9310 : ℕ := Short.expand stream stride rawCell10935
noncomputable def rawCell10936 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 355)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9311 : ℕ := Short.expand stream stride rawCell10936
noncomputable def rawCell10937 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 1190)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9312 : ℕ := Short.expand stream stride rawCell10937
noncomputable def rawCell10938 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 1191)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9313 : ℕ := Short.expand stream stride rawCell10938
noncomputable def rawCell10939 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 1199)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9314 : ℕ := Short.expand stream stride rawCell10939
noncomputable def rawCell10940 : ℕ := by
  run_tac
    let w := short (thin 10 0x26c4a1a546ae2d6d72927ace23a0d1860ba7b516a6542e8c4450bee8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9315 : ℕ := Short.expand stream stride rawCell10940
noncomputable def rawCell10941 : ℕ := by
  run_tac
    let w := short (thin 10 0x1400a195eeae2b8d725adacd19a0d16f8ba30c16a6c02e8ca8509888a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9316 : ℕ := Short.expand stream stride rawCell10941
noncomputable def rawCell10942 : ℕ := by
  run_tac
    let w := short (thin 10 0x1228a1949eae2efd72571acd02e0d1ae8ba2df16a67a2e8d80509950a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9317 : ℕ := Short.expand stream stride rawCell10942
noncomputable def rawCell10943 : ℕ := by
  run_tac
    let w := short (thin 10 0x2428a1a456ae49fd725dface13e0d3c60ba35d16aee42e8cf4509b00a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9318 : ℕ := Short.expand stream stride rawCell10943
noncomputable def rawCell10944 : ℕ := by
  run_tac
    let w := short (thin 28 0x9b5951108514fb4ae48514948a2a528a8549bf5524aeaf269d70915ab4a4f5d11fea727fd4b4bc80927f5b177ead2b8d5a4b22e213e0ba05c0f78c1526ba2ccb7c5995e0bb9508271d5051dc85299e8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9319 : ℕ := Short.expand stream stride rawCell10944
noncomputable def rawCell10945 : ℕ := by
  run_tac
    let w := short (thin 40 0x9232a1108528fb4ac48515748a29451681e515090f36bd473d464dfac9223549576b2205d712908347b35cce8a02495d7c4d3abd22b5b149eb023fd464ffab69790c24fea82efd5a571af4964531650a38ad80d09f04902e0b95c0a98d38371ab008d745116f8ab2bc1432a100e3aa05bb90a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9320 : ℕ := Short.expand stream stride rawCell10945
noncomputable def rawCell10946 : ℕ := by
  run_tac
    let w := short (thin 10 0x10c8a19326aea374324b7ace2220d47741a28b16b1d506a3be009998a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9321 : ℕ := Short.expand stream stride rawCell10946
noncomputable def rawCell10947 : ℕ := by
  run_tac
    let w := short (thin 10 0xca1d2da0ea5e43346e84d16e0d48dc1a8ee82b2a106a3aa00c77c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9322 : ℕ := Short.expand stream stride rawCell10947
noncomputable def rawCell10948 : ℕ := by
  run_tac
    let w := short (thin 10 0xfb4a1934eae27fd734bc84e1b60d1560ba91b82a5782ea54200c75401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9323 : ℕ := Short.expand stream stride rawCell10948
noncomputable def rawCell10949 : ℕ := by
  run_tac
    let w := short (thin 28 0x5d59507e85150a4ae1f69490032a4aae8549c35513e6af2c4d704d3ab696d0d1406a723fd4b4528089ff5b52f20da3741b11f0621b60ba2dc0f2ac15323704e3ba0997a0bb9258271c7050af052ca8401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9324 : ℕ := Short.expand stream stride rawCell10949
noncomputable def rawCell10950 : ℕ := by
  run_tac
    let w := short (thin 40 0x48e2a07e85290a4ac1f695700329510251d55d094d421d26ad464e1ac89bf54d2aa1293c4312728365210cb0720227cd7c589abc9a75b52da10280d4647fab68a50c13fea8a5e41b46e87623e0343940341b80d0db04916e0bc27c0940b8368cd00a46e0147740b2f414324b00e38e0595e0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9325 : ℕ := Short.expand stream stride rawCell10950
noncomputable def rawCell10951 : ℕ := by
  run_tac
    let w := short (thin 10 0x1044a193c6aea294324fdace24e0d48541a2c216b24b06a38e0097c0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9326 : ℕ := Short.expand stream stride rawCell10951
noncomputable def rawCell10952 : ℕ := by
  run_tac
    let w := short (thin 10 0x10a4a19626ae23fd7345284e2960d1518ba90a82a5e82ea49600c71c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9327 : ℕ := Short.expand stream stride rawCell10952
noncomputable def rawCell10953 : ℕ := by
  run_tac
    let w := short (thin 28 0x9c8951172516338ae2149494112a4b668552b35523eeaf4a0d70589ab49e35d25fea7280d4a54fa888ff5b514a0d27ed5a4802e22960bc49c0f2a315321504cb085998a0bb9298265262d0bd052c92c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9328 : ℕ := Short.expand stream stride rawCell10953
noncomputable def rawCell10954 : ℕ := by
  run_tac
    let w := short (thin 40 0x91f2a117252a338ac2149574112951ca51d6cd090f96bd4bed46959ac89c3549256b2189d7036fab64e50cc9b20247dd7c941abcb135b13c6b04bfd46501ab4a9f5c11fea8a2941a4fdaf49005343740388280d14b04a24e0bc36c0945b83711100a42a011610ab31414325300ca4c5597a0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9329 : ℕ := Short.expand stream stride rawCell10954
noncomputable def rawCell10955 : ℕ := by
  run_tac
    let w := short (thin 10 0x2338a1a506ae280d7254facca305d1308ba2bd16a6282ea4a6009498a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9330 : ℕ := Short.expand stream stride rawCell10955
private noncomputable def wireM88R18S0 : ℕ × ℕ := ⟨(v825 + ((t5022 + ((t4974 + ((t4982 + ((t4987 + ((t4994 + ((t4995 + ((t4996 + ((t4998 + ((t4999 + ((t5000 + ((t5001 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t9187 + ((t9237 + ((t9250 + ((t9258 + ((t9263 + ((t9269 + ((t9270 + ((t9271 + ((t9273 + ((t9274 + ((t9275 + ((t9276 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM88R18S0 : Bundle.Follows s 1073741824 wireM88R18S0.1 wireM88R18S0.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM88R18S1 : ℕ × ℕ := ⟨(t5002 + ((t5005 + ((t5006 + ((t5007 + ((t5008 + ((t5009 + ((t5010 + ((t5011 + ((t5012 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t9277 + ((t9280 + ((t9281 + ((t9282 + ((t9283 + ((t9284 + ((t9285 + ((t9286 + ((t9287 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM88R18S1 : Bundle.Follows s 1073741824 wireM88R18S1.1 wireM88R18S1.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM88R24S0 : ℕ × ℕ := ⟨(t3308 + ((t3219 + ((t3300 + (0 <<< 5)) <<< 5)) <<< 5)), (t9188 + ((t9195 + ((t9278 + (0 <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM88R24S0 : Bundle.Follows s 1099511627776 wireM88R24S0.1 wireM88R24S0.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM88R9S0 : ℕ × ℕ := ⟨(t6342 + ((t6297 + ((t6303 + ((t6306 + ((t6308 + ((t6495 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t9189 + ((t9224 + ((t9231 + ((t9234 + ((t9235 + ((t9236 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM88R9S0 : Bundle.Follows s 32768 wireM88R9S0.1 wireM88R9S0.2 :=
  Bundle.follow readyGate9 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM88R12S0 : ℕ × ℕ := ⟨(t6339 + ((t6297 + ((t6303 + ((t6306 + ((t6308 + ((t6495 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t9192 + ((t9249 + ((t9257 + ((t9260 + ((t9261 + ((t9262 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM88R12S0 : Bundle.Follows s 1048576 wireM88R12S0.1 wireM88R12S0.2 :=
  Bundle.follow readyGate12 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM88R6S0 : ℕ × ℕ := ⟨(t6297 + ((t6495 + ((t283 + ((t1055 + ((t1056 + ((v136 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t9212 + ((t9232 + ((t9311 + ((t9312 + ((t9313 + ((t9314 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM88R6S0 : Bundle.Follows s 1024 wireM88R6S0.1 wireM88R6S0.2 :=
  Bundle.follow readyGate6 (by decide +kernel) (by decide +kernel)

lemma q9187 : Good s t9187 := Bundle.recover ready fiveMask_ok wiredM88R18S0 0 (by decide) t9187 p825 (by decide +kernel) (by decide +kernel)
lemma q9188 : Good s t9188 := Bundle.recover ready fiveMask_ok wiredM88R24S0 0 (by decide) t9188 q3308 (by decide +kernel) (by decide +kernel)
lemma q9189 : Good s t9189 := Bundle.recover ready fiveMask_ok wiredM88R9S0 0 (by decide) t9189 q6342 (by decide +kernel) (by decide +kernel)
lemma q9190 : Good s t9190 := Quick.move hs ready readyGate21 t9190 q5022 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9191 : Good s t9191 := shift hs t9191 36318244503554 0x2b60074e50003000c4c0057d7000e000cb200583a0019000e2500585e00130055a00031a5001a0050e3003202001a00555600320400150055d6003333001a0055dd0032ea00010059f50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def cells168 : List ℕ := [rawCell10752, rawCell10753, rawCell10754, rawCell10755, rawCell10756, rawCell10757, rawCell10758, rawCell10759, rawCell10760, rawCell10761, rawCell10762, rawCell10763, rawCell10764, rawCell10765, rawCell10766, rawCell10767, rawCell10768, rawCell10769, rawCell10770, rawCell10771, rawCell10772, rawCell10773, rawCell10774, rawCell10775, rawCell10776, rawCell10777, rawCell10778, rawCell10779, rawCell10780, rawCell10781, rawCell10782, rawCell10783, rawCell10784, rawCell10785, rawCell10786, rawCell10787, rawCell10788, rawCell10789, rawCell10790, rawCell10791, rawCell10792, rawCell10793, rawCell10794, rawCell10795, rawCell10796, rawCell10797, rawCell10798, rawCell10799, rawCell10800, rawCell10801, rawCell10802, rawCell10803, rawCell10804, rawCell10805, rawCell10806, rawCell10807, rawCell10808, rawCell10809, rawCell10810, rawCell10811, rawCell10812, rawCell10813, rawCell10814, rawCell10815]
noncomputable def group168 : Short.Bucket s stream stride := ⟨cells168,by decide +kernel,directPush (x:=rawCell10752) (by decide +kernel) q9129 (directPush (x:=rawCell10753) (by decide +kernel) q9130 (directPush (x:=rawCell10754) (by decide +kernel) q9131 (directPush (x:=rawCell10755) (by decide +kernel) q9132 (directPush (x:=rawCell10756) (by decide +kernel) q9133 (directPush (x:=rawCell10757) (by decide +kernel) q9134 (directPush (x:=rawCell10758) (by decide +kernel) q9135 (directPush (x:=rawCell10759) (by decide +kernel) q9136 (directPush (x:=rawCell10760) (by decide +kernel) q9137 (directPush (x:=rawCell10761) (by decide +kernel) q9138 (directPush (x:=rawCell10762) (by decide +kernel) q9139 (directPush (x:=rawCell10763) (by decide +kernel) q9140 (directPush (x:=rawCell10764) (by decide +kernel) q9141 (directPush (x:=rawCell10765) (by decide +kernel) q9142 (directPush (x:=rawCell10766) (by decide +kernel) q9143 (directPush (x:=rawCell10767) (by decide +kernel) q9144 (directPush (x:=rawCell10768) (by decide +kernel) q9145 (directPush (x:=rawCell10769) (by decide +kernel) q9146 (directPush (x:=rawCell10770) (by decide +kernel) q9147 (directPush (x:=rawCell10771) (by decide +kernel) q9148 (directPush (x:=rawCell10772) (by decide +kernel) q9149 (directPush (x:=rawCell10773) (by decide +kernel) q9150 (directPush (x:=rawCell10774) (by decide +kernel) q9151 (directPush (x:=rawCell10775) (by decide +kernel) q9152 (directPush (x:=rawCell10776) (by decide +kernel) q9153 (directPush (x:=rawCell10777) (by decide +kernel) q9154 (directPush (x:=rawCell10778) (by decide +kernel) q9155 (directPush (x:=rawCell10779) (by decide +kernel) q9156 (directPush (x:=rawCell10780) (by decide +kernel) q9157 (directPush (x:=rawCell10781) (by decide +kernel) q9158 (directPush (x:=rawCell10782) (by decide +kernel) q9159 (directPush (x:=rawCell10783) (by decide +kernel) q9160 (directPush (x:=rawCell10784) (by decide +kernel) q9161 (directPush (x:=rawCell10785) (by decide +kernel) q9162 (directPush (x:=rawCell10786) (by decide +kernel) q9163 (directPush (x:=rawCell10787) (by decide +kernel) q9164 (directPush (x:=rawCell10788) (by decide +kernel) q9165 (directPush (x:=rawCell10789) (by decide +kernel) q9166 (directPush (x:=rawCell10790) (by decide +kernel) q9167 (directPush (x:=rawCell10791) (by decide +kernel) q9168 (directPush (x:=rawCell10792) (by decide +kernel) q9169 (directPush (x:=rawCell10793) (by decide +kernel) q9170 (directPush (x:=rawCell10794) (by decide +kernel) q9171 (directPush (x:=rawCell10795) (by decide +kernel) q9172 (directPush (x:=rawCell10796) (by decide +kernel) q9173 (directPush (x:=rawCell10797) (by decide +kernel) q9174 (directPush (x:=rawCell10798) (by decide +kernel) q9175 (directPush (x:=rawCell10799) (by decide +kernel) q9176 (directPush (x:=rawCell10800) (by decide +kernel) q9177 (directPush (x:=rawCell10801) (by decide +kernel) q9178 (directPush (x:=rawCell10802) (by decide +kernel) q9179 (directPush (x:=rawCell10803) (by decide +kernel) q9180 (directPush (x:=rawCell10804) (by decide +kernel) q9181 (directPush (x:=rawCell10805) (by decide +kernel) q9182 (directPush (x:=rawCell10806) (by decide +kernel) q9183 (directPush (x:=rawCell10807) (by decide +kernel) q9184 (directPush (x:=rawCell10808) (by decide +kernel) q9185 (directPush (x:=rawCell10809) (by decide +kernel) q9186 (directPush (x:=rawCell10810) (by decide +kernel) p1623 (directPush (x:=rawCell10811) (by decide +kernel) q9187 (directPush (x:=rawCell10812) (by decide +kernel) q9188 (directPush (x:=rawCell10813) (by decide +kernel) q9189 (directPush (x:=rawCell10814) (by decide +kernel) q9190 (directPush (x:=rawCell10815) (by decide +kernel) q9191 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q9192 : Good s t9192 := Bundle.recover ready fiveMask_ok wiredM88R12S0 0 (by decide) t9192 q6339 (by decide +kernel) (by decide +kernel)
lemma q9193 : Good s t9193 := shift hs t9193 1073741859 0x1dd20074e50003002cc00057d7000e002f6300583a0019002f5100585e00130048f80031a5001a004da6003202001a004d71003204001500528f003333001a00528e0032ea000100527c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p1624 : Good s v1624 := Short.verify (d:=stride) hs stream_ok v1624 [(0x1e000000000000000000000000000000000000000000000,group22), (0x180000180003c709740d000028000f34000001804800b800000011d600c,group24), (0xeb1ac0b8c8409f5bd29304a6762015d001d0000000000c0018000676b8dc01800580600001400c00,group25), (0x2a96e9d8caeae4000203d17b6f4ce00000000000000000638ec88ab4c3c4bf8f0d5bba0a413204e4,group26), (0xa2d75370e9b5923cabf3bcc9b0d3a16f0636,group27), (0x16001170000d00280030000000000121001a00208f0001e280000000000000,group28), (0xf231c71f97aa2900000000000000000000000000000000000000000000000000000000000000000,group29), (0xdf7b52c994e517455735e0272803812326340558625a509d1ee0d0aad9e7dbab0bec34a395ed29e1,group30), (0xd83bb65f4f6452654e49bf94b1e585,group31), (0xc801d06c00b8000000000001b0000000000000000000000000000000010000000000000000000000,group32), (0x3a0e801c000000000400355bac2048000a00400440001806002207801400000000000010006800,group33), (0x3000200c0034000015d000100740068000a01a00001906c0058000b812005c00680062800088127,group34), (0x3e8002800000000e8014c7a2340340000c0b000d01c00b400200000c8000500000440a002607001b,group35), (0x1434ae341a0014978b013fb20602afb8f80c0380,group36), (0xe503471c3100ed623cb6ec4e00032028000000000037100003a6e4c1800000000000a0001b542015,group37), (0x2ce4f81dc2064070000b04fa6e1f97ee4960648b1d5f84aa5e3a387db76eaada76bdde3db59d14d9,group38), (0x6084003d8c261949bb9b5e916d07dd468d3e000b755453174ab123245cc3ac0001c665bd4ece0360,group39), (0x54c10799dabf00bbdc9127b7b15224ceb38035677c406f492835e1b8457b349794e2e41d2a850f93,group40), (0x7a95ce0546e076a87533dcab25831b5a5930eb8bc99fd1711028d43f118b168d35f27244baadc607,group41), (0x38d2de834c1c5eadd414323508835432647668445c9b4c6991885fa36c2dc222bd11b8d252f5f555,group42), (0x1d1002e5836cb7e9abc30ee1eab9fcc6c4a7cd4900000000e0009a00005790d512f400280166eb54,group43), (0x1de04a5f5a6f6036026593132463ab36662ad51c50792f463eb577472d16dc79c0f,group44), (0x1600000000000000000000000000000000000000000000000000000000000000000,group57), (0xa00008030000fa001fda6dd7a5ef10400190022400280028c003aae676b388000000000000000000,group58), (0x94ca0b811a15714432bbf172831e0eae9c7595974cf8e6f52ecd5132b300a0000000000002000000,group59), (0x380c0681e00240078009003c5459eb3a74d7d00230011227926e66dcbee00140006c003801e00260,group60), (0x3606800060020d81114a60d0540004c007800f00396283204801900260060000240d002a010000,group61), (0x1020000000da440028000400000000000000000005c1c0322d7700a02800480170000f779e018018,group62), (0x7009000e0,group63), (0x80000000000000e00000020130380000000d354d3c2cd00000,group64), (0xb02200000000000000004021a00000000000000000000000000580001c1a01c04000000000000000,group65), (0x18078000000000000000000000000000103c0000000000000000000000000000000000000,group66), (0x501a06c000000000000000090100c01800000000000900060e00c0000000000000000,group67), (0xd02e0000000000000000000000000000180002a000000,group68), (0x100000000481100b806026700401000000000000000000000501101000000000000000000,group69), (0x60440900000000000000800000003c01032000000000000000000040d016000220,group70), (0xa8180901c0c02a0000c0001a00000000000,group71), (0x8d6600000000040d80000000000000000000000000000002e0000050000000000000000000000000,group72), (0x2000000002c01000000000000000000000000000000000000000000000000000000000616,group73), (0x601da0000000000000000000000000000001c1305000000000000000000000000080000000,group74), (0x2000000000000000000000000000000000000000000000000000000003c00030d0000000000,group75), (0x300000000000000000000000d0000000000000000000000000000000000000000000006000000000,group76), (0x7400053200000000000000000000000000000000000000320000000000000000000000001500012,group77), (0x1a000000000000000003b48aeec70fb08c9db294a07d6c79600000000000000000000000000000,group78), (0x31982bac000e0a0000000000000000000000000001805e60,group79), (0x603000000000000000000000000000000000000040200009000000000,group80), (0x60030000000000000000000000000900a00001500000000000000000000000c005400,group81), (0x1dbd34f4803c0000400000000000000000100e000000000000000000000701a0000000000,group82), (0x1a068000000000000000000000002240f0000000000003000000000000000000000000000,group83), (0x78180000000000000000000000000bbc15000060000000000000000000000000,group84), (0xf02c000000000000000000000a83600000018000,group85), (0x380f0000000e0000000000000000000000000000000080400000000000000000000000000,group91), (0x16000000000000000001c1b000000000000000000000001806800000000000000000,group92), (0x1600000000100b8000,group93), (0x8006000140001a000000000000000000000000000000000000902a0000009800000000,group94), (0x1406000000280000000000000000000000000000007e0000040000b80000500000000,group95), (0xc42d39b5f4a05400000000000000000,group96), (0x2a500000f0000000150000000008000000000c000150000000000900000000000000,group97), (0x200048000000000000000000000000000000000e820001000000000000000013382400740000000,group98), (0x701d500031000000000000000700000000000000000000000000001e8000000000001b,group99), (0x3930005c0000000000000000000000000000001601c003000000000,group100), (0x40000000000000000000000a020003000000000000000000000000000000000000000000000000,group101), (0xd015706400000000000007809000a00000000000003c00000008000000000000028020,group102), (0x83c005d501482a41710dcea506206349f6e3b0d7b500060000000000,group103), (0xe026d538000000050000000000000000000000000001901800000000000000000000000000003400,group104), (0xf0380c3c000000000000000000000098140c84c000000000000000000000,group105), (0x9b800000003780000000000000100e01c0000000000000000000024088248,group106), (0x1e0000000000000000a8000000000000000200000000000000000000000000000000,group109), (0x900000000000000b00000000000000d0000000000000110000000000000005000000000,group110), (0x1800000000001008836000000001e0e82c000000001c0a00e0000001800000200000000000000000,group111), (0xf00000000001400000000034000000001208000000000d0200e800000000802007000000000b8340,group112), (0x5c0e000000001106c16000000000400000000000000000006078000000002818078000000006c00,group113), (0x681900000000000000000320381a00000000000b816020000000000000000010030160000000004,group114), (0x3c1c000000001003c1a000000000d0780f0000000000701400100000000001e0181600000000001,group115), (0x5400000000030070380000000000000000582e060000000000401305c0000000020130180000008,group116), (0x2800000000300480000000020180b000000000201e05000000000e00e0028000000002405,group117), (0x1306007078000001a0141b07000000000701d07400000000641000400000000600f001c0,group118), (0x8360303a0000000000000000000000001e02010000000000d00c03,group119), (0xe2b5093705a98c100000000000000000000000000000000000000000000000000000000000000000,group128), (0x2dab5b6647b0d08b12b81902416c11b15d7e4361c73dbf2f84e2b957c6898d5cc663646e2964c9a2,group129), (0x9881565fa348eae3e2c81c612a1fb423159f295e5c33b20a71a885eef24d16a81af3c92602820d73,group130), (0xc5ebc03817f405ad17673107ed236f949825039acf7a7d133e9f5f9ee90b716611eebad2f8531c8f,group131), (0x720000000fcad00d028a656af1e3a9488d87a43978d05ea0b0021da8077b10cbb6409d84db8571c8,group132), (0x80000000000000000000000000000630000008cedd9be8d1c6914071f0cd000007b60000e1276dc,group133), (0x60c1b221058375e5d9a0e0240005a885b40000000000007800000000000000000000000480004800,group134), (0xb5f06762a46e0a4f0890933163aeee9e890e3560787836d4c7ea36200f731dd1e1dc769be9d6da9b,group135), (0x8320fb11bace23cb8875cb86c6d1a85ddb345b5049887cad9899d62cd9b8a132f84fd8585fd60b6a,group136), (0xeb6056a745dc1d1f00eca791920c1001ba1070a3068293eb103b429b3bbd90e1a883bc63272b9e2b,group137), (0xd633d40a5ac287d7a11a2dd98d88d3561d3d98bde922cd425d16acd481469190304008a59c10a992,group138), (0x633956264b383cc087cf9afbad6ec51df4341043dd282ccdb47589e7d8a7605ad64e3ac7021c767c,group139), (0xd48ce047150c2b08b635356ddcc49ea3bb3b3f038c98dceda2df367602fa14f2872ae71ce353504b,group140), (0x31e0256302d07741d7556b235f3416a8a3e49060a1ca0e79a04901332eb1b2fd3929fe6f6ae0196f,group141), (0x3caf0ac0c8b6b9d1d1375bc359152bac5918d170b98b38218a6a68e6cf90a3e05f741ecca7c9de0b,group142), (0x7722e378bcbb1745f4ede54c859185ced4c4c301842d7e769ada1225107096d433d25aab8c95d993,group143), (0xee407da703e2faf1edab7765b4ddcb0ce74eba1278d15ea80aaa97e2c2e37f52087a88f3071736c8,group144), (0x28ec4734e749bc419425cce09deae476eaa9bf75e612af411ac8df1a72ac9df2b73a168211376c17,group145), (0x4aefa0e4e72567a3ed4635460d18f88c8800aba09bd096e6776f902dc984499186d10e56f23145da,group146), (0xdf2cb14c575f1afbb5d0c9464405374de8a3d20d3ca1cd332d7f7a286bd29d89c9dd681a6b44378f,group147), (0x5e38fdde5d569cd80aaeb097da6eb816f271332ef0a047b0b3c8e75aa8ebe3dc4312b539992434d2,group148), (0x558b5b0065d367d807a7ce3d6b489230f0e6047a7567180a32ad51ca4da733cc4e040104756200b7,group149), (0x6037e490840638f426fab2a7541250ec6a5ecbd200e0f6236f568f1d5f850fa5068701ad55c4f72b,group150), (0x1c00351aae1077493d808902ea8a39a6bf5e6ce9ef266a9b8c4406f54dcd5ef68abbfa0326973,group151), (0x65e0061a9b7819a09a0e936c6ef28bbad67dd48868c76cb2d00659db2f64ab9082d512ee2c7f311,group152), (0x5ad9094ebd2556b2db5bf4860a6340761a0d802b95174f487947b8c596dee2686f4e066c4651977d,group153), (0x5902fc51d56f21be85c552038de57d2df8e413741a99e94508b91d213125a03caa20b9ab0ad8ce53,group154), (0x304cb42c2792d4bc11bbe417630d183e6ecc930374b43afae66390716e8b12939933dceb1224c051,group155), (0xbed547f0d8af643e16a3b17303af278760321fc7f1cf76067493e89ac99b2cb1cab7b0efb0bb065c,group156), (0xf5e98e2243e585b1f8c157347ec9c8e3c8445c59a412cf3437c84930bf4d30cfd2e84553a4229b0a,group157), (0xdc7cf92f26566c9f446c7de141f991f6563c208f2e3c8ad26f98b6e566e60fa6f60b8af1a527bfca,group158), (0xcd9d080e0f5449b53a1dadc6a3e728aa11b333343cf6a50b75616bbbdae9a1eaab9ef24f62327b93,group159), (0xce486777ba3e9cc50a218aea4897767f96f16b6c632751538444d58c7a49413b22f0e13672b92c2c,group160), (0x60b3cde4389ce95c1551df398d7aea3b08bd232eb6e9a1cf2354e8cbf7462159ae8934989a73715d,group161), (0x754fca265627259b6b77d8436a35cc34f7ca73c7192c9dae4259763965fdc28989fa0d17b170adf2,group162), (0xef1730c1acc5f7def0301dcdebb72b28f0f90bad26b9cc4cb40b4b816ea8340649f9d8d51da4cfb7,group163), (0xf263d188b0ae775f34c144db79e6485dce539c581cc50a9d4c358dbd6b62b5d273a842448ad9d8a3,group164), (0x5c47219b315ebb2c7052ed9549d79496d88b9059919285450bd6541b8d324f0f7577624ab8fec3bc,group165), (0x8e08730f9584cef87bc556a89f2b2a7cc53c6c589b3cec6ad9409dc1b6131ef73bbce2be8efc530c,group166), (0x3b265eee48f2f52a25214ae9e662a18f11e12212bcb07f3dae764adb2e68305a8898b13bec913356,group167), (0xa3aa6c88ad55650253837af4d408d9dc3847c4ac2abbb9d28fac7adb939abbf1b751a3b2cbdcf11c,group168)] (Packet.add 26 q9192 (Packet.add 18 q9193 (partial_zero s))) (by decide +kernel)
lemma q9194 : Good s t9194 := Quick.move hs ready readyGate15 t9194 p832 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9195 : Good s t9195 := Bundle.recover ready fiveMask_ok wiredM88R24S0 5 (by decide) t9195 q3219 (by decide +kernel) (by decide +kernel)
lemma q9196 : Good s t9196 := shift hs t9196 36284957458435 0x4c10074e500030010970057d7000e00110100583a001900142300585e00130059440031a5001a0059af003202001a005e0b0032040015005e47003333001a005e570032ea000100623f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9197 : Good s t9197 := shift hs t9197 36284957458466 0x3b10074e50003000e2a0057d7000e00114300583a001900110100585e00130055220031a5001a0059a6003202001a0059af0032040015005e3d003333001a005e470032ea0001005e570033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9198 : Good s t9198 := shift hs t9198 36284957458497 0x3db0074e50003000e2b0057d7000e00111500583a001900114300585e00130055650031a5001a0059df003202001a0059a60032040015005e52003333001a005e3d0032ea0001005e470033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9199 : Good s t9199 := shift hs t9199 36284957458528 0x4e80074e5000300108b0057d7000e00144200583a001900111500585e00130059760031a5001a005e0c003202001a0059df0032040015006253003333001a005e520032ea0001005e3d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9200 : Good s t9200 := shift hs t9200 36284957458496 0x8c0074e500080003880057d700050003930057fa001c0004e800583a00090003db00585e0012000ff500323f001500110a003192000a001098003290000f000dd40031f4001800108b003202000d000e2b003204001a0012240032a900070010e700321e0005000e31003248000200144200333300160011150032ea000d0011430033b6000d0059460016ab00180059760012d8001700556500130d000f005e0c0017b800090059df0013d100130059a60017f60013005e1b0017f4001b0059f00013bb00130059b2001826001400625300235e0005005e52001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9201 : Good s t9201 := shift hs t9201 36284957458496 0x3cd00587b00100003880057d7000a0003930057fa00180004e800583a00170003db00585e000a0010f200349f0007000ff500323f00120010b90031ac001d0010b40031a8000300110a00319200120014070031cd00090011190031ba0012000db60031a60018000d9b0031a5000d0010790031db0019000df60031f90002001098003290001e000dd40031f4000f00108b0032020016000e2b00320400100012240032a900030010e700321e000d000e31003248001800144200333300080011150032ea000d0011430033b6001d0059460016ab000600595e00127c000300550e0012fc00060059760012d8001200556500130d0017005e23001a5b00090059d10015e2001b0059a8001a8900020059df0013d100020059a60017f6000b005e1b0017f400010059f00013bb00030059b2001826000b00625300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9202 : Good s t9202 := shift hs t9202 36284957459458 0x3790074e50003000db00057d7000e000e0000583a001900107f00585e001300594f0031a5001a00553e003202001a00593f00320400150059b2003333001a0059b10032ea0001005e0f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9203 : Good s t9203 := shift hs t9203 36284957459520 0x3930074e50003000dd40057d7000e0010e700583a0019000e3100585e001300599a0031a5001a0059b3003202001a0055630032040015005e1b003333001a0059f00032ea00010059b20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9204 : Good s t9204 := shift hs t9204 36284957459488 0x320074e500080002680057d7000500039c0057fa001c00039300583a000900029800585e0012000da200323f001500124f003192000a001059003290000f0010b70031f40018000dd4003202000d000c3b003204001a0016710032a9000700122400321e0005000fc600324800020010e70033330016000e310032ea000d000e000033b6000d0054c10016ab001800599a0012d8001700551100130d000f0059b30017b800090055630013d1001300553e0017f60013005e480017f4001b0059f30013bb00130059b90018260014005e1b00235e00050059f0001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9205 : Good s t9205 := shift hs t9205 36284957459488 0x2b000587b00100002680057d7000a00039c0057fa001800039300583a001700029800585e000a00106000349f0007000da200323f0012000e020031ac001d000dfe0031a8000300124f003192001200110a0031cd0009000e880031ba0012000c140031a60018000d9f0031a5000d000d9b0031db0019000c270031f90002001059003290001e0010b70031f4000f000dd40032020016000c3b00320400100016710032a9000300122400321e000d000fc600324800180010e70033330008000e310032ea000d000e000033b6001d0054c10016ab00060054cc00127c00030050470012fc000600599a0012d8001200551100130d0017005976001a5b00090055650015e2001b005522001a8900020055630013d1000200553e0017f6000b005e480017f400010059f30013bb00030059b9001826000b005e1b00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9206 : Good s t9206 := shift hs t9206 36284957460481 0x39a0074e500030010fa0057d7000e000fc600583a00190010a800585e0013005b840031a5001a005578003202001a005b2e00320400150059f3003333001a0059b90032ea0001005e050033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9207 : Good s t9207 := shift hs t9207 36284957460512 0x39c0074e500030010b70057d7000e00122400583a0019000fc600585e00130059fc0031a5001a0059b7003202001a0055780032040015005e48003333001a0059f30032ea00010059b90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9208 : Good s t9208 := shift hs t9208 36284957460480 0x630074e500080003e90057d7000500052f0057fa001c00039c00583a000900039a00585e00120010cf00323f0015001aee003192000a001769003290000f0017760031f400180010b7003202000d0010fa003204001a001b630032a9000700167100321e000500168700324800020012240033330016000fc60032ea000d0010a80033b6000d0059e40016ab00180059fc0012d80017005b8400130d000f0059b70017b800090055780013d10013005b2e0017f60013005fa00017f4001b005c560013bb0013005fb40018260014005e4800235e00050059f3001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9209 : Good s t9209 := shift hs t9209 36284957460480 0x3d000587b00100003e90057d7000a00052f0057fa001800039c00583a001700039a00585e000a00116800349f00070010cf00323f00120010630031ac001d00171d0031a80003001aee003192001200124f0031cd00090012a70031ba00120010400031a600180013e90031a5000d000d9f0031db0019000e040031f90002001769003290001e0017760031f4000f0010b700320200160010fa0032040010001b630032a9000300167100321e000d00168700324800180012240033330008000fc60032ea000d0010a80033b6001d0059e40016ab00060054e000127c000300560e0012fc00060059fc0012d80012005b8400130d001700599a001a5b00090055110015e2001b00594f001a8900020055780013d10002005b2e0017f6000b005fa00017f40001005c560013bb0003005fb4001826000b005e4800235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9210 : Good s t9210 := shift hs t9210 36284957461504 0x52f0074e500030017760057d7000e00167100583a001900168700585e00130060260031a5001a005cdf003202001a005ce40032040015005fa0003333001a005c560032ea0001005fb40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9211 : Good s t9211 := shift hs t9211 36284957460480 0x630074e500020003390057e4001c0003e90057d7000400052f0057fa001b00039c00583a001600039a00585e000d00116800349f00150010cf00323f000a0010630031ac000a001aee00319200150010400031a60018000d9f0031db0005000e040031f9000200176900329000130017760031f400090010b700320200180010fa0032040011001b630032a9001400167100321e0002001687003248000c0012240033330006000fc60032ea000b0010a80033b6000b0059e40016ab00070060260016fc001800599a001a5b001b0055110015e2001300594f001a890014005cdf00139a0018005ce400139700110059b70017b8000e0055780013d1000b005b2e0017f6000b005fa00017f4001c005c560013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9212 : Good s t9212 := Bundle.recover ready fiveMask_ok wiredM88R6S0 0 (by decide) t9212 q6297 (by decide +kernel) (by decide +kernel)
lemma q9213 : Good s t9213 := shift hs t9213 36284957491202 0x3990074e500030010710057d7000e000e2a00583a001900109700585e00130054f70031a5001a0059c0003202001a005e0000320400150059a6003333001a0059af0032ea0001005e0b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9214 : Good s t9214 := shift hs t9214 36284957491233 0x28f0074e50003000e2c0057d7000e000e2b00583a0019000e2a00585e00130050470031a5001a00599f003202001a0059c000320400150059df003333001a0059a60032ea00010059af0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9215 : Good s t9215 := shift hs t9215 36284957491264 0x3880074e500030010980057d7000e00108b00583a0019000e2b00585e00130054cc0031a5001a005e2c003202001a00599f0032040015005e0c003333001a0059df0032ea00010059a60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9216 : Good s t9216 := shift hs t9216 36284957491232 0x360074e500080003830057d700050002680057fa001c00038800583a000900028f00585e0012000d7d00323f0015000dfe003192000a0013f4003290000f0010590031f40018001098003202000d000e2c003204001a0010b70032a90007000dd400321e0005000c3b003248000200108b0033330016000e2b0032ea000d000e2a0033b6000d0059330016ab00180054cc0012d8001700504700130d000f005e2c0017b8000900599f0013d100130059c00017f600130059b30017f4001b0055630013bb001300553e0018260014005e0c00235e00050059df001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9217 : Good s t9217 := shift hs t9217 36284957491232 0x29900587b00100003830057d7000a0002680057fa001800038800583a001700028f00585e000a000e9900349f0007000d7d00323f0012000e130031ac001d00107c0031a80003000dfe00319200120010b40031cd0009000e4f0031ba0012000d810031a60018000c140031a5000d000db60031db0019000c3a0031f900020013f4003290001e0010590031f4000f0010980032020016000e2c00320400100010b70032a90003000dd400321e000d000c3b003248001800108b0033330008000e2b0032ea000d000e2a0033b6001d0059330016ab000600598100127c00030054f30012fc00060054cc0012d8001200504700130d001700595e001a5b000900550e0015e2001b005501001a89000200599f0013d100020059c00017f6000b0059b30017f400010055630013bb000300553e001826000b005e0c00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9218 : Good s t9218 := shift hs t9218 36284957492225 0x26e0074e500030010a00057d7000e000c3b00583a0019000db000585e001300560e0031a5001a005529003202001a005a980032040015005563003333001a00553e0032ea000100593f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9219 : Good s t9219 := shift hs t9219 36284957492256 0x2680074e500030010590057d7000e000dd400583a0019000c3b00585e00130054e00031a5001a0059a7003202001a00552900320400150059b3003333001a0055630032ea000100553e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9220 : Good s t9220 := shift hs t9220 36284957492224 0x2a0074e500080003d60057d700050003e90057fa001c00026800583a000900026e00585e0012000c4300323f001500171d003192000a0017a7003290000f0017690031f40018001059003202000d0010a0003204001a0017760032a900070010b700321e00050010fa0032480002000dd40033330016000c3b0032ea000d000db00033b6000d005a120016ab00180054e00012d8001700560e00130d000f0059a70017b800090055290013d10013005a980017f600130059b70017f4001b0055780013bb0013005b2e00182600140059b300235e0005005563001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9221 : Good s t9221 := shift hs t9221 36284957492224 0x2b700587b00100003d60057d7000a0003e90057fa001800026800583a001700026e00585e000a000d8000349f0007000c4300323f0012000dfc0031ac001d0016e10031a8000300171d0031920012000dfe0031cd0009000e1d0031ba001200100a0031a600180010400031a5000d000c140031db0019000c100031f900020017a7003290001e0017690031f4000f00105900320200160010a000320400100017760032a900030010b700321e000d0010fa0032480018000dd40033330008000c3b0032ea000d000db00033b6001d005a120016ab00060054f200127c00030056180012fc00060054e00012d8001200560e00130d00170054cc001a5b00090050470015e2001b0054f7001a8900020055290013d10002005a980017f6000b0059b70017f400010055780013bb0003005b2e001826000b0059b300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9222 : Good s t9222 := shift hs t9222 36284957493248 0x3e90074e500030017690057d7000e0010b700583a00190010fa00585e0013005b6d0031a5001a005bbf003202001a005bee00320400150059b7003333001a0055780032ea0001005b2e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9223 : Good s t9223 := shift hs t9223 36284957492224 0x2a0074e500020002420057e4001c0003d60057d700040003e90057fa001b00026800583a001600026e00585e000d000d8000349f0015000c4300323f000a000dfc0031ac000a00171d003192001500100a0031a60018000c140031db0005000c100031f900020017a700329000130017690031f4000900105900320200180010a000320400110017760032a900140010b700321e00020010fa003248000c000dd40033330006000c3b0032ea000b000db00033b6000b005a120016ab0007005b6d0016fc00180054cc001a5b001b0050470015e200130054f7001a890014005bbf00139a0018005bee00139700110059a70017b8000e0055290013d1000b005a980017f6000b0059b70017f4001c0055780013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9224 : Good s t9224 := Bundle.recover ready fiveMask_ok wiredM88R9S0 5 (by decide) t9224 q6297 (by decide +kernel) (by decide +kernel)
lemma q9225 : Good s t9225 := shift hs t9225 36284957523969 0x3820074e500030014110057d7000e000e2c00583a001900107100585e00130056180031a5001a0059c5003202001a005eb3003204001500599f003333001a0059c00032ea0001005e000033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9226 : Good s t9226 := shift hs t9226 36284957524000 0x3830074e500030013f40057d7000e00109800583a0019000e2c00585e00130054f20031a5001a005e1f003202001a0059c50032040015005e2c003333001a00599f0032ea00010059c00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9227 : Good s t9227 := shift hs t9227 36284957523968 0x650074e500080005340057d700050003d60057fa001c00038300583a000900038200585e0012000da600323f00150016e1003192000a001b9c003290000f0017a70031f400180013f4003202000d001411003204001a0017690032a9000700105900321e00050010a000324800020010980033330016000e2c0032ea000d0010710033b6000d005f3c0016ab00180054f20012d8001700561800130d000f005e1f0017b800090059c50013d10013005eb30017f600130059a70017f4001b0055290013bb0013005a980018260014005e2c00235e000500599f001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9228 : Good s t9228 := shift hs t9228 36284957523968 0x3e100587b00100005340057d7000a0003d60057fa001800038300583a001700038200585e000a000ff700349f0007000da600323f00120012650031ac001d001b040031a800030016e1003192001200107c0031cd00090010d60031ba00120015ec0031a6001800100a0031a5000d000d810031db0019000d960031f90002001b9c003290001e0017a70031f4000f0013f4003202001600141100320400100017690032a9000300105900321e000d0010a000324800180010980033330008000e2c0032ea000d0010710033b6001d005f3c0016ab0006005b4700127c0003005b280012fc00060054f20012d8001200561800130d0017005981001a5b00090054f30015e2001b005932001a8900020059c50013d10002005eb30017f6000b0059a70017f400010055290013bb0003005a98001826000b005e2c00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9229 : Good s t9229 := shift hs t9229 36284957524992 0x3d60074e500030017a70057d7000e00105900583a00190010a000585e0013005b5b0031a5001a005be2003202001a005bd700320400150059a7003333001a0055290032ea0001005a980033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9230 : Good s t9230 := shift hs t9230 36284957523968 0x650074e5000200036d0057e4001c0005340057d700040003d60057fa001b00038300583a001600038200585e000d000ff700349f0015000da600323f000a0012650031ac000a0016e100319200150015ec0031a60018000d810031db0005000d960031f90002001b9c00329000130017a70031f400090013f4003202001800141100320400110017690032a9001400105900321e00020010a0003248000c0010980033330006000e2c0032ea000b0010710033b6000b005f3c0016ab0007005b5b0016fc0018005981001a5b001b0054f30015e20013005932001a890014005be200139a0018005bd70013970011005e1f0017b8000e0059c50013d1000b005eb30017f6000b0059a70017f4001c0055290013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9231 : Good s t9231 := Bundle.recover ready fiveMask_ok wiredM88R9S0 10 (by decide) t9231 q6303 (by decide +kernel) (by decide +kernel)
lemma q9232 : Good s t9232 := Bundle.recover ready fiveMask_ok wiredM88R6S0 5 (by decide) t9232 q6495 (by decide +kernel) (by decide +kernel)
lemma q9233 : Good s t9233 := shift hs t9233 36284957556736 0x5340074e50003001b9c0057d7000e0013f400583a001900141100585e0013005be40031a5001a005fd8003202001a005fb60032040015005e1f003333001a0059c50032ea0001005eb30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9234 : Good s t9234 := Bundle.recover ready fiveMask_ok wiredM88R9S0 15 (by decide) t9234 q6306 (by decide +kernel) (by decide +kernel)
lemma q9235 : Good s t9235 := Bundle.recover ready fiveMask_ok wiredM88R9S0 20 (by decide) t9235 q6308 (by decide +kernel) (by decide +kernel)
lemma q9236 : Good s t9236 := Bundle.recover ready fiveMask_ok wiredM88R9S0 25 (by decide) t9236 q6495 (by decide +kernel) (by decide +kernel)
lemma q9237 : Good s t9237 := Bundle.recover ready fiveMask_ok wiredM88R18S0 5 (by decide) t9237 q5022 (by decide +kernel) (by decide +kernel)
lemma q9238 : Good s t9238 := shift hs t9238 36284958507010 0x36a0074e50003000d7b0057d7000e000ddf00583a001900105c00585e00130059770031a5001a005501003202001a00594500320400150059a8003333001a0059870032ea0001005e280033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9239 : Good s t9239 := shift hs t9239 36284958507041 0x2910074e50003000c3a0057d7000e000df600583a0019000ddf00585e00130055260031a5001a00550e003202001a00550100320400150059d1003333001a0059a80032ea00010059870033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9240 : Good s t9240 := shift hs t9240 36284958507072 0x3a20074e50003000db60057d7000e00107900583a0019000df600585e001300595d0031a5001a00595e003202001a00550e0032040015005e23003333001a0059d10032ea00010059a80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9241 : Good s t9241 := shift hs t9241 36284958507040 0x370074e500080002720057d7000500025e0057fa001c0003a200583a000900029100585e0012000d9700323f0015000e02003192000a000d81003290000f000c140031f40018000db6003202000d000c3a003204001a000d9f0032a90007000d9b00321e0005000c2700324800020010790033330016000df60032ea000d000ddf0033b6000d0059570016ab001800595d0012d8001700552600130d000f00595e0017b8000900550e0013d100130055010017f600130059760017f4001b0055650013bb00130055220018260014005e2300235e00050059d1001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9242 : Good s t9242 := shift hs t9242 36284958507040 0x2cf00587b00100002720057d7000a00025e0057fa00180003a200583a001700029100585e000a00102c00349f0007000d9700323f00120012af0031ac001d000e130031a80003000e0200319200120010b90031cd0009000e6f0031ba0012000dcf0031a60018000d650031a5000d0010650031db0019000e070031f90002000d81003290001e000c140031f4000f000db60032020016000c3a0032040010000d9f0032a90003000d9b00321e000d000c2700324800180010790033330008000df60032ea000d000ddf0033b6001d0059570016ab000600594600127c00030055270012fc000600595d0012d8001200552600130d0017005de6001a5b000900599b0015e2001b005978001a89000200550e0013d100020055010017f6000b0059760017f400010055650013bb0003005522001826000b005e2300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9243 : Good s t9243 := shift hs t9243 36284958508033 0x2640074e50003000c100057d7000e000c2700583a0019000da000585e00130059ba0031a5001a005047003202001a0054f70032040015005565003333001a0055220032ea00010059440033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9244 : Good s t9244 := shift hs t9244 36284958508064 0x25e0074e50003000c140057d7000e000d9b00583a0019000c2700585e001300592d0031a5001a0054cc003202001a0050470032040015005976003333001a0055650032ea00010055220033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9245 : Good s t9245 := shift hs t9245 36284958508032 0x270074e500080002420057d700050003390057fa001c00025e00583a000900026400585e0012000c0c00323f0015001063003192000a00100a003290000f0010400031f40018000c14003202000d000c10003204001a0013e90032a90007000d9f00321e0005000e040032480002000d9b0033330016000c270032ea000d000da00033b6000d0058ce0016ab001800592d0012d800170059ba00130d000f0054cc0017b800090050470013d100130054f70017f6001300599a0017f4001b0055110013bb001300594f001826001400597600235e0005005565001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9246 : Good s t9246 := shift hs t9246 36284958508032 0x2a000587b00100002420057d7000a0003390057fa001800025e00583a001700026400585e000a000cca00349f0007000c0c00323f00120010820031ac001d000dfc0031a800030010630031920012000e020031cd0009000e240031ba0012000d6c0031a600180011800031a5000d000d650031db0019000dd50031f9000200100a003290001e0010400031f4000f000c140032020016000c1000320400100013e90032a90003000d9f00321e000d000e040032480018000d9b0033330008000c270032ea000d000da00033b6001d0058ce0016ab00060054c100127c00030054e30012fc000600592d0012d800120059ba00130d001700595d001a5b00090055260015e2001b005977001a8900020050470013d100020054f70017f6000b00599a0017f400010055110013bb000300594f001826000b00597600235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9247 : Good s t9247 := shift hs t9247 36284958509056 0x3390074e500030010400057d7000e000d9f00583a0019000e0400585e0013005e7d0031a5001a0054e0003202001a00560e003204001500599a003333001a0055110032ea000100594f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9248 : Good s t9248 := shift hs t9248 36284958508032 0x270074e500020003480057e4001c0002420057d700040003390057fa001b00025e00583a001600026400585e000d000cca00349f0015000c0c00323f000a0010820031ac000a0010630031920015000d6c0031a60018000d650031db0005000dd50031f9000200100a00329000130010400031f40009000c140032020018000c1000320400110013e90032a90014000d9f00321e0002000e04003248000c000d9b0033330006000c270032ea000b000da00033b6000b0058ce0016ab0007005e7d0016fc001800595d001a5b001b0055260015e20013005977001a8900140054e000139a001800560e00139700110054cc0017b8000e0050470013d1000b0054f70017f6000b00599a0017f4001c0055110013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9249 : Good s t9249 := Bundle.recover ready fiveMask_ok wiredM88R12S0 5 (by decide) t9249 q6297 (by decide +kernel) (by decide +kernel)
lemma q9250 : Good s t9250 := Bundle.recover ready fiveMask_ok wiredM88R18S0 10 (by decide) t9250 q4974 (by decide +kernel) (by decide +kernel)
lemma q9251 : Good s t9251 := shift hs t9251 36284958539777 0x2660074e50003000d960057d7000e000c3a00583a0019000d7b00585e00130054e30031a5001a0054f3003202001a005932003204001500550e003333001a0055010032ea00010059450033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9252 : Good s t9252 := shift hs t9252 36284958539808 0x2720074e50003000d810057d7000e000db600583a0019000c3a00585e00130054c10031a5001a005981003202001a0054f3003204001500595e003333001a00550e0032ea00010055010033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9253 : Good s t9253 := shift hs t9253 36284958539776 0x2b0074e5000800036d0057d700050002420057fa001c00027200583a000900026600585e0012000c1a00323f0015000dfc003192000a0015ec003290000f00100a0031f40018000d81003202000d000d96003204001a0010400032a90007000c1400321e0005000c100032480002000db60033330016000c3a0032ea000d000d7b0033b6000d005d910016ab00180054c10012d800170054e300130d000f0059810017b800090054f30013d100130059320017f600130054cc0017f4001b0050470013bb00130054f7001826001400595e00235e000500550e001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9254 : Good s t9254 := shift hs t9254 36284958539776 0x2ae00587b001000036d0057d7000a0002420057fa001800027200583a001700026600585e000a000daf00349f0007000c1a00323f00120010890031ac001d0012650031a80003000dfc0031920012000e130031cd0009000e4d0031ba001200103f0031a60018000d6c0031a5000d000dcf0031db0019000db50031f900020015ec003290001e00100a0031f4000f000d810032020016000d9600320400100010400032a90003000c1400321e000d000c100032480018000db60033330008000c3a0032ea000d000d7b0033b6001d005d910016ab000600593300127c000300596d0012fc00060054c10012d800120054e300130d0017005946001a5b00090055270015e2001b00594d001a8900020054f30013d100020059320017f6000b0054cc0017f400010050470013bb00030054f7001826000b00595e00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def cells169 : List ℕ := [rawCell10816, rawCell10817, rawCell10818, rawCell10819, rawCell10820, rawCell10821, rawCell10822, rawCell10823, rawCell10824, rawCell10825, rawCell10826, rawCell10827, rawCell10828, rawCell10829, rawCell10830, rawCell10831, rawCell10832, rawCell10833, rawCell10834, rawCell10835, rawCell10836, rawCell10837, rawCell10838, rawCell10839, rawCell10840, rawCell10841, rawCell10842, rawCell10843, rawCell10844, rawCell10845, rawCell10846, rawCell10847, rawCell10848, rawCell10849, rawCell10850, rawCell10851, rawCell10852, rawCell10853, rawCell10854, rawCell10855, rawCell10856, rawCell10857, rawCell10858, rawCell10859, rawCell10860, rawCell10861, rawCell10862, rawCell10863, rawCell10864, rawCell10865, rawCell10866, rawCell10867, rawCell10868, rawCell10869, rawCell10870, rawCell10871, rawCell10872, rawCell10873, rawCell10874, rawCell10875, rawCell10876, rawCell10877, rawCell10878, rawCell10879]
noncomputable def group169 : Short.Bucket s stream stride := ⟨cells169,by decide +kernel,directPush (x:=rawCell10816) (by decide +kernel) q9192 (directPush (x:=rawCell10817) (by decide +kernel) q9193 (directPush (x:=rawCell10818) (by decide +kernel) p1624 (directPush (x:=rawCell10819) (by decide +kernel) q9194 (directPush (x:=rawCell10820) (by decide +kernel) q9195 (directPush (x:=rawCell10821) (by decide +kernel) q9196 (directPush (x:=rawCell10822) (by decide +kernel) q9197 (directPush (x:=rawCell10823) (by decide +kernel) q9198 (directPush (x:=rawCell10824) (by decide +kernel) q9199 (directPush (x:=rawCell10825) (by decide +kernel) q9200 (directPush (x:=rawCell10826) (by decide +kernel) q9201 (directPush (x:=rawCell10827) (by decide +kernel) q9202 (directPush (x:=rawCell10828) (by decide +kernel) q9203 (directPush (x:=rawCell10829) (by decide +kernel) q9204 (directPush (x:=rawCell10830) (by decide +kernel) q9205 (directPush (x:=rawCell10831) (by decide +kernel) q9206 (directPush (x:=rawCell10832) (by decide +kernel) q9207 (directPush (x:=rawCell10833) (by decide +kernel) q9208 (directPush (x:=rawCell10834) (by decide +kernel) q9209 (directPush (x:=rawCell10835) (by decide +kernel) q9210 (directPush (x:=rawCell10836) (by decide +kernel) q9211 (directPush (x:=rawCell10837) (by decide +kernel) q9212 (directPush (x:=rawCell10838) (by decide +kernel) q9213 (directPush (x:=rawCell10839) (by decide +kernel) q9214 (directPush (x:=rawCell10840) (by decide +kernel) q9215 (directPush (x:=rawCell10841) (by decide +kernel) q9216 (directPush (x:=rawCell10842) (by decide +kernel) q9217 (directPush (x:=rawCell10843) (by decide +kernel) q9218 (directPush (x:=rawCell10844) (by decide +kernel) q9219 (directPush (x:=rawCell10845) (by decide +kernel) q9220 (directPush (x:=rawCell10846) (by decide +kernel) q9221 (directPush (x:=rawCell10847) (by decide +kernel) q9222 (directPush (x:=rawCell10848) (by decide +kernel) q9223 (directPush (x:=rawCell10849) (by decide +kernel) q9224 (directPush (x:=rawCell10850) (by decide +kernel) q9225 (directPush (x:=rawCell10851) (by decide +kernel) q9226 (directPush (x:=rawCell10852) (by decide +kernel) q9227 (directPush (x:=rawCell10853) (by decide +kernel) q9228 (directPush (x:=rawCell10854) (by decide +kernel) q9229 (directPush (x:=rawCell10855) (by decide +kernel) q9230 (directPush (x:=rawCell10856) (by decide +kernel) q9231 (directPush (x:=rawCell10857) (by decide +kernel) q9232 (directPush (x:=rawCell10858) (by decide +kernel) q9233 (directPush (x:=rawCell10859) (by decide +kernel) q9234 (directPush (x:=rawCell10860) (by decide +kernel) q9235 (directPush (x:=rawCell10861) (by decide +kernel) q9236 (directPush (x:=rawCell10862) (by decide +kernel) q9237 (directPush (x:=rawCell10863) (by decide +kernel) q9238 (directPush (x:=rawCell10864) (by decide +kernel) q9239 (directPush (x:=rawCell10865) (by decide +kernel) q9240 (directPush (x:=rawCell10866) (by decide +kernel) q9241 (directPush (x:=rawCell10867) (by decide +kernel) q9242 (directPush (x:=rawCell10868) (by decide +kernel) q9243 (directPush (x:=rawCell10869) (by decide +kernel) q9244 (directPush (x:=rawCell10870) (by decide +kernel) q9245 (directPush (x:=rawCell10871) (by decide +kernel) q9246 (directPush (x:=rawCell10872) (by decide +kernel) q9247 (directPush (x:=rawCell10873) (by decide +kernel) q9248 (directPush (x:=rawCell10874) (by decide +kernel) q9249 (directPush (x:=rawCell10875) (by decide +kernel) q9250 (directPush (x:=rawCell10876) (by decide +kernel) q9251 (directPush (x:=rawCell10877) (by decide +kernel) q9252 (directPush (x:=rawCell10878) (by decide +kernel) q9253 (directPush (x:=rawCell10879) (by decide +kernel) q9254 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q9255 : Good s t9255 := shift hs t9255 36284958540800 0x2420074e5000300100a0057d7000e000c1400583a0019000c1000585e00130059e40031a5001a0054f2003202001a00561800320400150054cc003333001a0050470032ea00010054f70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9256 : Good s t9256 := shift hs t9256 36284958539776 0x2b0074e5000200034e0057e4001c00036d0057d700040002420057fa001b00027200583a001600026600585e000d000daf00349f0015000c1a00323f000a0010890031ac000a000dfc003192001500103f0031a60018000dcf0031db0005000db50031f900020015ec003290001300100a0031f40009000d810032020018000d9600320400110010400032a90014000c1400321e0002000c10003248000c000db60033330006000c3a0032ea000b000d7b0033b6000b005d910016ab00070059e40016fc0018005946001a5b001b0055270015e2001300594d001a8900140054f200139a001800561800139700110059810017b8000e0054f30013d1000b0059320017f6000b0054cc0017f4001c0050470013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9257 : Good s t9257 := Bundle.recover ready fiveMask_ok wiredM88R12S0 10 (by decide) t9257 q6303 (by decide +kernel) (by decide +kernel)
lemma q9258 : Good s t9258 := Bundle.recover ready fiveMask_ok wiredM88R18S0 15 (by decide) t9258 q4982 (by decide +kernel) (by decide +kernel)
lemma q9259 : Good s t9259 := shift hs t9259 36284958572544 0x36d0074e500030015ec0057d7000e000d8100583a0019000d9600585e0013005a120031a5001a005b47003202001a005b280032040015005981003333001a0054f30032ea00010059320033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9260 : Good s t9260 := Bundle.recover ready fiveMask_ok wiredM88R12S0 15 (by decide) t9260 q6306 (by decide +kernel) (by decide +kernel)
lemma q9261 : Good s t9261 := Bundle.recover ready fiveMask_ok wiredM88R12S0 20 (by decide) t9261 q6308 (by decide +kernel) (by decide +kernel)
lemma q9262 : Good s t9262 := Bundle.recover ready fiveMask_ok wiredM88R12S0 25 (by decide) t9262 q6495 (by decide +kernel) (by decide +kernel)
lemma q9263 : Good s t9263 := Bundle.recover ready fiveMask_ok wiredM88R18S0 20 (by decide) t9263 q4987 (by decide +kernel) (by decide +kernel)
lemma q9264 : Good s t9264 := shift hs t9264 36284959555585 0x3b20074e50003000db50057d7000e000e0700583a001900106400585e00130059a90031a5001a005527003202001a00594d003204001500599b003333001a0059780032ea0001005df20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9265 : Good s t9265 := shift hs t9265 36284959555584 0x7d0074e5000800034e0057d700050003480057fa001c0003ca00583a00090003b200585e0012000f0700323f0015001082003192000a00103f003290000f000d6c0031f40018000dcf003202000d000db5003204001a0011800032a90007000d6500321e0005000dd500324800020010650033330016000e070032ea000d0010640033b6000d005ee30016ab001800597a0012d800170059a900130d000f0059460017b800090055270013d1001300594d0017f6001300595d0017f4001b0055260013bb00130059770018260014005de600235e000500599b001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9266 : Good s t9266 := shift hs t9266 36284959555584 0x3e700587b001000034e0057d7000a0003480057fa00180003ca00583a00170003b200585e000a00144300349f0007000f0700323f00120018060031ac001d0010890031a8000300108200319200120012af0031cd00090012e10031ba0012000fe70031a600180011fc0031a5000d0015440031db00190015590031f9000200103f003290001e000d6c0031f4000f000dcf0032020016000db500320400100011800032a90003000d6500321e000d000dd500324800180010650033330008000e070032ea000d0010640033b6001d005ee30016ab000600595700127c00030059630012fc000600597a0012d800120059a900130d0017005e1c001a5b0009005a060015e2001b005e38001a8900020055270013d1000200594d0017f6000b00595d0017f400010055260013bb0003005977001826000b005de600235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9267 : Good s t9267 := shift hs t9267 36284959556608 0x3480074e50003000d6c0057d7000e000d6500583a0019000dd500585e0013005def0031a5001a0054c1003202001a0054e3003204001500595d003333001a0055260032ea00010059770033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9268 : Good s t9268 := shift hs t9268 36284959555584 0x7d0074e500020005a40057e4001c00034e0057d700040003480057fa001b0003ca00583a00160003b200585e000d00144300349f0015000f0700323f000a0018060031ac000a0010820031920015000fe70031a600180015440031db00050015590031f9000200103f0032900013000d6c0031f40009000dcf0032020018000db500320400110011800032a90014000d6500321e0002000dd5003248000c0010650033330006000e070032ea000b0010640033b6000b005ee30016ab0007005def0016fc0018005e1c001a5b001b005a060015e20013005e38001a8900140054c100139a00180054e300139700110059460017b8000e0055270013d1000b00594d0017f6000b00595d0017f4001c0055260013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9269 : Good s t9269 := Bundle.recover ready fiveMask_ok wiredM88R18S0 25 (by decide) t9269 q4994 (by decide +kernel) (by decide +kernel)
lemma q9270 : Good s t9270 := Bundle.recover ready fiveMask_ok wiredM88R18S0 30 (by decide) t9270 q4995 (by decide +kernel) (by decide +kernel)
lemma q9271 : Good s t9271 := Bundle.recover ready fiveMask_ok wiredM88R18S0 35 (by decide) t9271 q4996 (by decide +kernel) (by decide +kernel)
lemma q9272 : Good s t9272 := shift hs t9272 36284959588352 0x34e0074e5000300103f0057d7000e000dcf00583a0019000db500585e00130058ce0031a5001a005933003202001a00596d0032040015005946003333001a0055270032ea000100594d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9273 : Good s t9273 := Bundle.recover ready fiveMask_ok wiredM88R18S0 40 (by decide) t9273 q4998 (by decide +kernel) (by decide +kernel)
lemma q9274 : Good s t9274 := Bundle.recover ready fiveMask_ok wiredM88R18S0 45 (by decide) t9274 q4999 (by decide +kernel) (by decide +kernel)
lemma q9275 : Good s t9275 := Bundle.recover ready fiveMask_ok wiredM88R18S0 50 (by decide) t9275 q5000 (by decide +kernel) (by decide +kernel)
lemma q9276 : Good s t9276 := Bundle.recover ready fiveMask_ok wiredM88R18S0 55 (by decide) t9276 q5001 (by decide +kernel) (by decide +kernel)
lemma q9277 : Good s t9277 := Bundle.recover ready fiveMask_ok wiredM88R18S1 0 (by decide) t9277 q5002 (by decide +kernel) (by decide +kernel)
lemma q9278 : Good s t9278 := Bundle.recover ready fiveMask_ok wiredM88R24S0 10 (by decide) t9278 q3300 (by decide +kernel) (by decide +kernel)
lemma q9279 : Good s t9279 := shift hs t9279 36284960604160 0x5a40074e50003000fe70057d7000e00154400583a001900155900585e001300600e0031a5001a005957003202001a0059630032040015005e1c003333001a005a060032ea0001005e380033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9280 : Good s t9280 := Bundle.recover ready fiveMask_ok wiredM88R18S1 5 (by decide) t9280 q5005 (by decide +kernel) (by decide +kernel)
lemma q9281 : Good s t9281 := Bundle.recover ready fiveMask_ok wiredM88R18S1 10 (by decide) t9281 q5006 (by decide +kernel) (by decide +kernel)
lemma q9282 : Good s t9282 := Bundle.recover ready fiveMask_ok wiredM88R18S1 15 (by decide) t9282 q5007 (by decide +kernel) (by decide +kernel)
lemma q9283 : Good s t9283 := Bundle.recover ready fiveMask_ok wiredM88R18S1 20 (by decide) t9283 q5008 (by decide +kernel) (by decide +kernel)
lemma q9284 : Good s t9284 := Bundle.recover ready fiveMask_ok wiredM88R18S1 25 (by decide) t9284 q5009 (by decide +kernel) (by decide +kernel)
lemma q9285 : Good s t9285 := Bundle.recover ready fiveMask_ok wiredM88R18S1 30 (by decide) t9285 q5010 (by decide +kernel) (by decide +kernel)
lemma q9286 : Good s t9286 := Bundle.recover ready fiveMask_ok wiredM88R18S1 35 (by decide) t9286 q5011 (by decide +kernel) (by decide +kernel)
lemma q9287 : Good s t9287 := Bundle.recover ready fiveMask_ok wiredM88R18S1 40 (by decide) t9287 q5012 (by decide +kernel) (by decide +kernel)
lemma q9288 : Good s t9288 := shift hs t9288 33554436 0x23d10074e50003002fc10057d7000e00301d00583a001900316d00585e0013004e6d0031a5001a004ea0003202001a00536c0032040015005349003333001a0053610032ea00010057ac0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9289 : Good s t9289 := shift hs t9289 33554498 0x1f0f0074e50003002de60057d7000e00301700583a001900301600585e00130049f00031a5001a004eef003202001a004eb9003204001500533f003333001a00533b0032ea00010053490033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9290 : Good s t9290 := shift hs t9290 33554529 0x1f310074e50003002e1d0057d7000e00300b00583a001900301700585e0013004a160031a5001a004ecc003202001a004eef0032040015005334003333001a00533f0032ea000100533b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9291 : Good s t9291 := shift hs t9291 33554560 0x23c60074e50003002fcd0057d7000e00314900583a001900300b00585e0013004e8d0031a5001a005301003202001a004ecc0032040015005756003333001a0053340032ea000100533f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9292 : Good s t9292 := shift hs t9292 33554528 0x19780074e50008001ea10057d70005001e7f0057fa001c0023c600583a0009001f3100585e0012002d2300323f0015002fad003192000a002fb8003290000f002dad0031f40018002fcd003202000d002e1d003204001a002fdd0032a90007002ff500321e0005002df60032480002003149003333001600300b0032ea000d0030170033b6000d004e430016ab0018004e8d0012d80017004a1600130d000f0053010017b80009004ecc0013d10013004eef0017f600130052e40017f4001b004ed00013bb0013004f01001826001400575600235e0005005334001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9293 : Good s t9293 := shift hs t9293 33554528 0x233a00587b0010001ea10057d7000a001e7f0057fa00180023c600583a0017001f3100585e000a00275500349f0007002d2300323f0012002f780031ac001d002fb60031a80003002fad003192001200313f0031cd000900300a0031ba0012002d1a0031a60018002d3a0031a5000d002fb40031db0019002daf0031f90002002fb8003290001e002dad0031f4000f002fcd0032020016002e1d0032040010002fdd0032a90003002ff500321e000d002df60032480018003149003333000800300b0032ea000d0030170033b6001d004e430016ab0006004e4700127c00030049970012fc0006004e8d0012d80012004a1600130d0017005333001a5b0009004ede0015e2001b004eba001a890002004ecc0013d10002004eef0017f6000b0052e40017f40001004ed00013bb0003004f01001826000b00575600235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9294 : Good s t9294 := shift hs t9294 33555459 0x1ed50074e50003002d890057d7000e002e0f00583a0019002fea00585e0013004e1f0031a5001a0049b3003202001a004ec20032040015004ee4003333001a004e770032ea00010053520033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9295 : Good s t9295 := shift hs t9295 33555490 0x1a8d0074e50003002a990057d7000e002e3100583a0019002e0f00585e00130049be0031a5001a0049ae003202001a0049b30032040015004f01003333001a004ee40032ea0001004e770033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9296 : Good s t9296 := shift hs t9296 33555521 0x1a320074e50003002ac00057d7000e002df600583a0019002e3100585e00130049e50031a5001a004a14003202001a0049ae0032040015004ed0003333001a004f010032ea0001004ee40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9297 : Good s t9297 := shift hs t9297 33555552 0x1e7f0074e50003002dad0057d7000e002ff500583a0019002df600585e0013004dee0031a5001a004e4b003202001a004a1400320400150052e4003333001a004ed00032ea0001004f010033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9298 : Good s t9298 := shift hs t9298 33555520 0x15020074e500080019840057d70005001e5c0057fa001c001e7f00583a0009001a3200585e001200295900323f0015002fcf003192000a002d97003290000f002d6d0031f40018002dad003202000d002ac0003204001a002fdb0032a90007002fdd00321e0005002df00032480002002ff50033330016002df60032ea000d002e310033b6000d0049200016ab0018004dee0012d800170049e500130d000f004e4b0017b80009004a140013d100130049ae0017f6001300533c0017f4001b004ed10013bb0013004edc00182600140052e400235e0005004ed0001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9299 : Good s t9299 := shift hs t9299 33555520 0x1ea900587b00100019840057d7000a001e5c0057fa0018001e7f00583a0017001a3200585e000a00231d00349f000700295900323f0012002d430031ac001d002d9d0031a80003002fcf0031920012002fad0031cd0009002ded0031ba00120029aa0031a60018002d2e0031a5000d002d3a0031db0019002a660031f90002002d97003290001e002d6d0031f4000f002dad0032020016002ac00032040010002fdb0032a90003002fdd00321e000d002df00032480018002ff50033330008002df60032ea000d002e310033b6001d0049200016ab000600491300127c00030044cf0012fc0006004dee0012d800120049e500130d0017004e8d001a5b0009004a160015e2001b0049f0001a890002004a140013d100020049ae0017f6000b00533c0017f40001004ed10013bb0003004edc001826000b0052e400235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9300 : Good s t9300 := shift hs t9300 33556482 0x1efe0074e50003002dac0057d7000e002df800583a0019002fb500585e0013004e820031a5001a0049a7003202001a004e870032040015004edc003333001a004ea10032ea00010052d40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9301 : Good s t9301 := shift hs t9301 33556513 0x1a7d0074e50003002a8b0057d7000e002df000583a0019002df800585e00130049800031a5001a0049e9003202001a0049a70032040015004ed1003333001a004edc0032ea0001004ea10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9302 : Good s t9302 := shift hs t9302 33556544 0x1e5c0074e50003002d6d0057d7000e002fdd00583a0019002df000585e0013004def0031a5001a004e83003202001a0049e9003204001500533c003333001a004ed10032ea0001004edc0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9303 : Good s t9303 := shift hs t9303 33556512 0x149e0074e500080019c00057d70005001e8f0057fa001c001e5c00583a0009001a7d00585e00120029ce00323f0015002ff6003192000a002df2003290000f002dae0031f40018002d6d003202000d002a8b003204001a002feb0032a90007002fdb00321e0005002ddb0032480002002fdd0033330016002df00032ea000d002df80033b6000d0048d70016ab0018004def0012d8001700498000130d000f004e830017b800090049e90013d100130049a70017f600130053320017f4001b004ef50013bb0013004ee5001826001400533c00235e0005004ed1001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9304 : Good s t9304 := shift hs t9304 33556512 0x1e9900587b00100019c00057d7000a001e8f0057fa0018001e5c00583a0017001a7d00585e000a00232700349f00070029ce00323f0012002d440031ac001d002d9e0031a80003002ff60031920012002fcf0031cd0009002dd40031ba001200299b0031a60018002d6e0031a5000d002d2e0031db0019002a4b0031f90002002df2003290001e002dae0031f4000f002d6d0032020016002a8b0032040010002feb0032a90003002fdb00321e000d002ddb0032480018002fdd0033330008002df00032ea000d002df80033b6001d0048d70016ab000600493100127c000300451f0012fc0006004def0012d8001200498000130d0017004dee001a5b00090049e50015e2001b0049be001a8900020049e90013d100020049a70017f6000b0053320017f40001004ef50013bb0003004ee5001826000b00533c00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9305 : Good s t9305 := shift hs t9305 33557505 0x1f0d0074e50003002dd50057d7000e002ddb00583a0019002fd900585e0013004e960031a5001a0049ed003202001a004e220032040015004ef5003333001a004ee50032ea00010053190033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9306 : Good s t9306 := shift hs t9306 33557536 0x1e8f0074e50003002dae0057d7000e002fdb00583a0019002ddb00585e0013004e630031a5001a004ea3003202001a0049ed0032040015005332003333001a004ef50032ea0001004ee50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9307 : Good s t9307 := shift hs t9307 33557504 0x191a0074e50008001e650057d7000500230c0057fa001c001e8f00583a0009001f0d00585e0012002a1d00323f0015003172003192000a002fce003290000f002fed0031f40018002dae003202000d002dd5003204001a00315a0032a90007002feb00321e0005002ffd0032480002002fdb0033330016002ddb0032ea000d002fd90033b6000d004d930016ab0018004e630012d80017004e9600130d000f004ea30017b800090049ed0013d10013004e220017f600130053030017f4001b004f020013bb001300531a001826001400533200235e0005004ef5001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9308 : Good s t9308 := shift hs t9308 33557504 0x235900587b0010001e650057d7000a00230c0057fa0018001e8f00583a0017001f0d00585e000a00238a00349f0007002a1d00323f0012002f6a0031ac001d002fda0031a800030031720031920012002ff60031cd0009002ff20031ba0012002ce50031a60018002f7f0031a5000d002d6e0031db0019002d720031f90002002fce003290001e002fed0031f4000f002dae0032020016002dd5003204001000315a0032a90003002feb00321e000d002ffd0032480018002fdb0033330008002ddb0032ea000d002fd90033b6001d004d930016ab000600496900127c00030049570012fc0006004e630012d80012004e9600130d0017004def001a5b00090049800015e2001b004e82001a8900020049ed0013d10002004e220017f6000b0053030017f40001004f020013bb000300531a001826000b00533200235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9309 : Good s t9309 := shift hs t9309 33558528 0x230c0074e50003002fed0057d7000e002feb00583a0019002ffd00585e00130052b70031a5001a004e8e003202001a004ec90032040015005303003333001a004f020032ea000100531a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9310 : Good s t9310 := shift hs t9310 33557504 0x191a0074e50002001dff0057e4001c001e650057d7000400230c0057fa001b001e8f00583a0016001f0d00585e000d00238a00349f0015002a1d00323f000a002f6a0031ac000a0031720031920015002ce50031a60018002d6e0031db0005002d720031f90002002fce0032900013002fed0031f40009002dae0032020018002dd5003204001100315a0032a90014002feb00321e0002002ffd003248000c002fdb0033330006002ddb0032ea000b002fd90033b6000b004d930016ab00070052b70016fc0018004def001a5b001b0049800015e20013004e82001a890014004e8e00139a0018004ec90013970011004ea30017b8000e0049ed0013d1000b004e220017f6000b0053030017f4001c004f020013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9311 : Good s t9311 := Bundle.recover ready fiveMask_ok wiredM88R6S0 10 (by decide) t9311 q283 (by decide +kernel) (by decide +kernel)
lemma q9312 : Good s t9312 := Bundle.recover ready fiveMask_ok wiredM88R6S0 15 (by decide) t9312 q1055 (by decide +kernel) (by decide +kernel)
lemma q9313 : Good s t9313 := Bundle.recover ready fiveMask_ok wiredM88R6S0 20 (by decide) t9313 q1056 (by decide +kernel) (by decide +kernel)
lemma q9314 : Good s t9314 := Bundle.recover ready fiveMask_ok wiredM88R6S0 25 (by decide) t9314 p136 (by decide +kernel) (by decide +kernel)
lemma q9315 : Good s t9315 := shift hs t9315 33587203 0x1f480074e50003002fd60057d7000e002e0400583a0019002fc100585e00130049520031a5001a004e9b003202001a0053440032040015004eb9003333001a004ea00032ea000100536c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9316 : Good s t9316 := shift hs t9316 33587234 0x1a970074e50003002deb0057d7000e002de600583a0019002e0400585e001300452a0031a5001a004e6e003202001a004e9b0032040015004eef003333001a004eb90032ea0001004ea00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9317 : Good s t9317 := shift hs t9317 33587265 0x1a210074e50003002dc10057d7000e002e1d00583a0019002de600585e00130044cf0031a5001a004eec003202001a004e6e0032040015004ecc003333001a004eef0032ea0001004eb90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9318 : Good s t9318 := shift hs t9318 33587296 0x1ea10074e50003002fb80057d7000e002fcd00583a0019002e1d00585e00130049130031a5001a00531b003202001a004eec0032040015005301003333001a004ecc0032ea0001004eef0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def cells170 : List ℕ := [rawCell10880, rawCell10881, rawCell10882, rawCell10883, rawCell10884, rawCell10885, rawCell10886, rawCell10887, rawCell10888, rawCell10889, rawCell10890, rawCell10891, rawCell10892, rawCell10893, rawCell10894, rawCell10895, rawCell10896, rawCell10897, rawCell10898, rawCell10899, rawCell10900, rawCell10901, rawCell10902, rawCell10903, rawCell10904, rawCell10905, rawCell10906, rawCell10907, rawCell10908, rawCell10909, rawCell10910, rawCell10911, rawCell10912, rawCell10913, rawCell10914, rawCell10915, rawCell10916, rawCell10917, rawCell10918, rawCell10919, rawCell10920, rawCell10921, rawCell10922, rawCell10923, rawCell10924, rawCell10925, rawCell10926, rawCell10927, rawCell10928, rawCell10929, rawCell10930, rawCell10931, rawCell10932, rawCell10933, rawCell10934, rawCell10935, rawCell10936, rawCell10937, rawCell10938, rawCell10939, rawCell10940, rawCell10941, rawCell10942, rawCell10943]
noncomputable def group170 : Short.Bucket s stream stride := ⟨cells170,by decide +kernel,directPush (x:=rawCell10880) (by decide +kernel) q9255 (directPush (x:=rawCell10881) (by decide +kernel) q9256 (directPush (x:=rawCell10882) (by decide +kernel) q9257 (directPush (x:=rawCell10883) (by decide +kernel) q9258 (directPush (x:=rawCell10884) (by decide +kernel) q9259 (directPush (x:=rawCell10885) (by decide +kernel) q9260 (directPush (x:=rawCell10886) (by decide +kernel) q9261 (directPush (x:=rawCell10887) (by decide +kernel) q9262 (directPush (x:=rawCell10888) (by decide +kernel) q9263 (directPush (x:=rawCell10889) (by decide +kernel) q9264 (directPush (x:=rawCell10890) (by decide +kernel) q9265 (directPush (x:=rawCell10891) (by decide +kernel) q9266 (directPush (x:=rawCell10892) (by decide +kernel) q9267 (directPush (x:=rawCell10893) (by decide +kernel) q9268 (directPush (x:=rawCell10894) (by decide +kernel) q9269 (directPush (x:=rawCell10895) (by decide +kernel) q9270 (directPush (x:=rawCell10896) (by decide +kernel) q9271 (directPush (x:=rawCell10897) (by decide +kernel) q9272 (directPush (x:=rawCell10898) (by decide +kernel) q9273 (directPush (x:=rawCell10899) (by decide +kernel) q9274 (directPush (x:=rawCell10900) (by decide +kernel) q9275 (directPush (x:=rawCell10901) (by decide +kernel) q9276 (directPush (x:=rawCell10902) (by decide +kernel) q9277 (directPush (x:=rawCell10903) (by decide +kernel) q9278 (directPush (x:=rawCell10904) (by decide +kernel) q9279 (directPush (x:=rawCell10905) (by decide +kernel) q9280 (directPush (x:=rawCell10906) (by decide +kernel) q9281 (directPush (x:=rawCell10907) (by decide +kernel) q9282 (directPush (x:=rawCell10908) (by decide +kernel) q9283 (directPush (x:=rawCell10909) (by decide +kernel) q9284 (directPush (x:=rawCell10910) (by decide +kernel) q9285 (directPush (x:=rawCell10911) (by decide +kernel) q9286 (directPush (x:=rawCell10912) (by decide +kernel) q9287 (directPush (x:=rawCell10913) (by decide +kernel) q9288 (directPush (x:=rawCell10914) (by decide +kernel) q9289 (directPush (x:=rawCell10915) (by decide +kernel) q9290 (directPush (x:=rawCell10916) (by decide +kernel) q9291 (directPush (x:=rawCell10917) (by decide +kernel) q9292 (directPush (x:=rawCell10918) (by decide +kernel) q9293 (directPush (x:=rawCell10919) (by decide +kernel) q9294 (directPush (x:=rawCell10920) (by decide +kernel) q9295 (directPush (x:=rawCell10921) (by decide +kernel) q9296 (directPush (x:=rawCell10922) (by decide +kernel) q9297 (directPush (x:=rawCell10923) (by decide +kernel) q9298 (directPush (x:=rawCell10924) (by decide +kernel) q9299 (directPush (x:=rawCell10925) (by decide +kernel) q9300 (directPush (x:=rawCell10926) (by decide +kernel) q9301 (directPush (x:=rawCell10927) (by decide +kernel) q9302 (directPush (x:=rawCell10928) (by decide +kernel) q9303 (directPush (x:=rawCell10929) (by decide +kernel) q9304 (directPush (x:=rawCell10930) (by decide +kernel) q9305 (directPush (x:=rawCell10931) (by decide +kernel) q9306 (directPush (x:=rawCell10932) (by decide +kernel) q9307 (directPush (x:=rawCell10933) (by decide +kernel) q9308 (directPush (x:=rawCell10934) (by decide +kernel) q9309 (directPush (x:=rawCell10935) (by decide +kernel) q9310 (directPush (x:=rawCell10936) (by decide +kernel) q9311 (directPush (x:=rawCell10937) (by decide +kernel) q9312 (directPush (x:=rawCell10938) (by decide +kernel) q9313 (directPush (x:=rawCell10939) (by decide +kernel) q9314 (directPush (x:=rawCell10940) (by decide +kernel) q9315 (directPush (x:=rawCell10941) (by decide +kernel) q9316 (directPush (x:=rawCell10942) (by decide +kernel) q9317 (directPush (x:=rawCell10943) (by decide +kernel) q9318 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q9319 : Good s t9319 := shift hs t9319 33587264 0x14810074e50008001e1b0057d700050019840057fa001c001ea100583a0009001a2100585e00120029a700323f0015002d9d003192000a002fc3003290000f002d970031f40018002fb8003202000d002dc1003204001a002d6d0032a90007002dad00321e0005002ac00032480002002fcd0033330016002e1d0032ea000d002de60033b6000d004de80016ab00180049130012d800170044cf00130d000f00531b0017b80009004eec0013d10013004e6e0017f60013004e4b0017f4001b004a140013bb00130049ae001826001400530100235e0005004ecc001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9320 : Good s t9320 := shift hs t9320 33587264 0x1eba00587b0010001e1b0057d7000a0019840057fa0018001ea100583a0017001a2100585e000a0022ed00349f00070029a700323f0012002d140031ac001d002fa10031a80003002d9d0031920012002fb60031cd0009002ddc0031ba0012002d330031a600180029aa0031a5000d002d1a0031db0019002a330031f90002002fc3003290001e002d970031f4000f002fb80032020016002dc10032040010002d6d0032a90003002dad00321e000d002ac00032480018002fcd0033330008002e1d0032ea000d002de60033b6001d004de80016ab0006004e5900127c00030049710012fc00060049130012d800120044cf00130d0017004e47001a5b00090049970015e2001b004999001a890002004eec0013d10002004e6e0017f6000b004e4b0017f40001004a140013bb00030049ae001826000b00530100235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9321 : Good s t9321 := shift hs t9321 33588226 0x19c90074e50003002d920057d7000e002a9900583a0019002d8900585e001300494c0031a5001a0049b2003202001a004e1a00320400150049ae003333001a0049b30032ea0001004ec20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9322 : Good s t9322 := shift hs t9322 33588257 0x159a0074e50003002abd0057d7000e002ac000583a0019002a9900585e001300451f0031a5001a0049df003202001a0049b20032040015004a14003333001a0049ae0032ea00010049b30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9323 : Good s t9323 := shift hs t9323 33588288 0x19840074e50003002d970057d7000e002dad00583a0019002ac000585e00130049310031a5001a004e3b003202001a0049df0032040015004e4b003333001a004a140032ea00010049ae0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9324 : Good s t9324 := shift hs t9324 33588256 0x10a10074e5000800198b0057d700050019c00057fa001c00198400583a000900159a00585e00120025b900323f0015002d9e003192000a002daa003290000f002df20031f40018002d97003202000d002abd003204001a002dae0032a90007002d6d00321e0005002a8b0032480002002dad0033330016002ac00032ea000d002a990033b6000d0049530016ab00180049310012d8001700451f00130d000f004e3b0017b800090049df0013d100130049b20017f60013004e830017f4001b0049e90013bb00130049a70018260014004e4b00235e0005004a14001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9325 : Good s t9325 := shift hs t9325 33588256 0x1a2500587b001000198b0057d7000a0019c00057fa001800198400583a001700159a00585e000a001e1800349f00070025b900323f0012002a0a0031ac001d002d980031a80003002d9e0031920012002d9d0031cd0009002ab70031ba001200299e0031a6001800299b0031a5000d0029aa0031db00190026700031f90002002daa003290001e002df20031f4000f002d970032020016002abd0032040010002dae0032a90003002d6d00321e000d002a8b0032480018002dad0033330008002ac00032ea000d002a990033b6001d0049530016ab000600493600127c00030044df0012fc00060049310012d8001200451f00130d0017004913001a5b00090044cf0015e2001b00452a001a8900020049df0013d100020049b20017f6000b004e830017f400010049e90013bb00030049a7001826000b004e4b00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9326 : Good s t9326 := shift hs t9326 33589249 0x19a80074e50003002da60057d7000e002a8b00583a0019002dac00585e00130049570031a5001a0049ce003202001a004e5100320400150049e9003333001a0049a70032ea0001004e870033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9327 : Good s t9327 := shift hs t9327 33589280 0x19c00074e50003002df20057d7000e002d6d00583a0019002a8b00585e00130049690031a5001a004e32003202001a0049ce0032040015004e83003333001a0049e90032ea00010049a70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9328 : Good s t9328 := shift hs t9328 33589248 0x14940074e50008001e500057d70005001e650057fa001c0019c000583a00090019a800585e001200261500323f0015002fda003192000a002fab003290000f002fce0031f40018002df2003202000d002da6003204001a002fed0032a90007002dae00321e0005002dd50032480002002d6d0033330016002a8b0032ea000d002dac0033b6000d004dcf0016ab00180049690012d8001700495700130d000f004e320017b800090049ce0013d10013004e510017f60013004ea30017f4001b0049ed0013bb0013004e220018260014004e8300235e00050049e9001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9329 : Good s t9329 := shift hs t9329 33589248 0x1eb600587b0010001e500057d7000a001e650057fa00180019c000583a00170019a800585e000a001e7c00349f000700261500323f0012002d200031ac001d002fec0031a80003002fda0031920012002d9e0031cd0009002d780031ba0012002cb70031a60018002ce50031a5000d00299b0031db00190029980031f90002002fab003290001e002fce0031f4000f002df20032020016002da60032040010002fed0032a90003002dae00321e000d002dd50032480018002d6d0033330008002a8b0032ea000d002dac0033b6001d004dcf0016ab000600493200127c00030049460012fc00060049690012d8001200495700130d0017004931001a5b000900451f0015e2001b00494c001a8900020049ce0013d10002004e510017f6000b004ea30017f400010049ed0013bb0003004e22001826000b004e8300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9330 : Good s t9330 := shift hs t9330 33590272 0x1e650074e50003002fce0057d7000e002dae00583a0019002dd500585e0013004e1b0031a5001a004df0003202001a004e4c0032040015004ea3003333001a0049ed0032ea0001004e220033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
