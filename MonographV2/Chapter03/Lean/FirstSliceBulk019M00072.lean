module
public import FirstSliceBulk019M00071
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
noncomputable def rawCell8609 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 5889)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t6992 : ℕ := Short.expand stream stride rawCell8609
noncomputable def rawCell8610 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 1824)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t6993 : ℕ := Short.expand stream stride rawCell8610
noncomputable def rawCell8611 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xf8080100f0000000000000000000000000,13), (0xa8000282e00000000000000000000000000000000000000000000000000000000000000000000000,14), (0x48cc5c43d2b04031f3174d6c7b8e082336ce24c01f348e1416e8d808001507400034000012000000,15), (0x14000440005c00001e0400000001d0581951653a8b1dadc1b03d099b6bc52df40ec751b0e903f08,16), (0x72fd456e0c661c27556d5c2d0b61623183701b4018cc56ad652192990000708000016000000000e0,17), (0x5c001001d0004007020040a8024000034e967c4d9c3e152f9e4e11593752f07cc001ce8ef4a8a25,18), (0x74004000002000000000000000000000000000006000c801c003c004ef10012c00120,19), (0x34006000000000000098005b610f0775db393388eec5355115b22ee2d94929889a14bc680,20), (0x4c00000400000700000d000603860010000000007800003a0000000000000000000000000078000,21), (0xc9a60d47556b7c3b688e21873e46ab8680c03800034e0000200032b0002000001003400000000000,22), (0x5958f33222b96094da4c3df342cac8367c5c6377531c36062664a9efb60f3cdc9c1886c9faae8e0,23), (0x1002002200033a3f5406000010000090000000507000200963b53a12814,24), (0x6d1504a15ebd77e38b4c04bb2b6ed18000a0000000000d800f00102c267305800002400000500000,25), (0x32244d165d4f7000195438629b2ae003004ddb8ce8493c143965501638bc7b17b45d1b092aa79f24,26), (0x6ed82c1ba8601c95da76e57f42a8e86a58061903e56a228bd971e12cc73bf711d510ba97608f94,27), (0x72b72dad48484ac9852e000840001200180048000000000393001a00400100308000056135305035,28), (0xea8e0c188433ab30016f9b288f3dae0a99d345273925298ad0583bc7aaa1ef6908d42a178bdbd237,29), (0x5d1b90c78bc9f2a76c519bd3663c815221d7bee885423705e7a99bb2ec5a7e42ef23c2c19f0b87db,30), (0xd258f857ad1b7852d69bcb24ad0a6ae5b1e073ba0c248cd531e028b6e48503b8a3b93d842b7e5cb7,31), (0x3800303800a026d8b8f80009000000197339ae0c722fb06b5b61240011a005f6902053622f578ce2,32), (0x2805800f0000000003002c0b51c0b0000182e0044000600f00000d800800000003cf0010006000,33), (0x6000e034003000000cb000140600068000c82200000006c0068000d8380040005000af0000980a0,34), (0x988004000000000080131739d48000003203000700400a88010000020000100000580b001201001b,35), (0x58877310fb00183d9dcaed580a81e053240203c0,36), (0x5b8aca1331063bb9b831e6fc0b80a0d000000000002200001ed8f6f080000000000080003072d40b,37), (0xaa9104abb9034000001307871bb02209fc0c20903a1eb7f0af804972c8fe7ebcc4d3d60509be4916,38), (0x3b2200075092b800f0e2e6175ce8d3066c0d000df6d196ab19d57bbe7aeb420006a68bc3aed80060,39), (0x1f345a009315a20660b1e4049699cac8a9ef002e78099386837dd3647187ef13de3b53ea626ee41e,40), (0x7ac6893e46a4fa61c9ef5973865590a0f90e7610596c7018467cc8debd1ceb9caf633ec4e2d7b7de,41), (0xc6f0cd0106d40ec6e003f75c3a60d3daa5c9d03a5caac8d7a86703e54b667dc85158f382e7766b73,42), (0x255777b0f3a491eec23d909c3bcaeb8da8b9c66400000002000161c0014da9572a90007001120058,43), (0x5ce2359c335794b2186537b39e0160151d94728a72e1920fb85af477122779cf49413567706a2368,44), (0xbbb3e3a7d7d45b607615dc8247230de1fcf804037d1175d38692ced7b7afb21f4dab87ae3676e778,45), (0x9c85acd02ab418588911db5b2a7397a2248741511a357000b85db5055e83dd64f1945e43f2d85d2d,46), (0x73de78d978e01a08381102583e38fc72efc36542a193c14d8c9f2aff6dd7605fcef1a16ba6a9af4c,47), (0x24b2c46efbd168e9086dbec7439f10f4d7d07c41d6077a5bd7d74297ab23f1a0,48), (0x2848d00000000000000000000000000000000000000000000000000000000000000000,57), (0x58000a8300004c001655a417d8902e50010001e90006002a8005c772b0ead8000000000000000000,58), (0x43020a80aa3b90004db2df34e30397d5f06d075b5bab4001c139a3769c006000000000000c000000,59), (0x40040880200100080000001019ba5993f1e5e663c001ee44fa5dec924b0006c0007800e001300280,60), (0x801800088040a83c8008260440006400b800200197981e038012000800540005c1c0028050000,61), (0xd82a0000008e5c0004000640905c0700c18024110641a0687e7181a02400a80030001ca37400801e,62), (0x1000128c1121a000c078140a02204753c3800b002c0aa06538013001402f800000000640500120,63), (0x1e6487c9c619fab84f06000000000070040000000001402660000ac0000001800422649f74307000,64), (0xe03602020000000000006835401c0000100000000038018360c3420040062a40200000ab185ea24e,65), (0x8200d8001044180444000a1d53ab20001d05c1c5e77eba40b3998fa00cde4140d024026800,66), (0xb0000003600041103c004836000000c000c024120440203c000000100020103c000000046a000000,67), (0xca09723f86b01ca048064aec0901b9000006822074ded21dcd29a20ea8440dba7998a00036000080,68), (0x640000380000000581300fc0e82f80641d034000000000000002400140f05c05000000000006000,69), (0xdc240000000001a038140300000000000040000000060e8200a00000000000000001e0b80c0a0360,70), (0x380d0134fd8409000607acf32001a002008a0000140060060a82a0580e0a0180182a000002a8dc3,71), (0x4cb000000b00280d00800341105c080740d0080b07720038200000900120037a9c93d1e800a03410,72), (0x180000300099c000c1e0400082914b1d8029b04702656a565f58a0d808c2d00604001a000000ebe,73), (0xa034007011c01200240a01b9ead20093a7100c00e80140640a00380c4c00b03a0700160181e0001d,74), (0x78019c9c002ecbe0fa65002206a0acb0240f01b500018024130680000260780460701304002,75), (0x4800000000003a000000000180140000000000000802700000000000740e00000000000000000000,76), (0x7417061c00000000000000002807e07004880000000000280c00000000000000000000000804409,77), (0x400e0000000000000000079fc1b89df37567bf4313a99f2d47603800000000000000009000000000,78), (0x5b0152c003a0e81400000000000002c0000000000d05a80,79), (0x180000000000000000000260483c000000000000000000000000000000400180902e05000000000,80), (0x581105400000000000080c0000000d80a04001200000003538466000000002e00480b,81), (0x3c8306f3780a02810000000000000000001018024000000000000000000581004c0000000,82), (0x3a0c818000000000000000000000350130681900000002e00000000000000000000000000,83), (0x101000c0000000000000000000000f7012050080000000000000000000000000,84), (0xd802030000000000000000000883000940000000,85), (0x260200e000380000000000000000000000000000000683a04000000000000000000000000,91), (0x241a078000000000000000000000d05814000000000000000,92), (0x583a00000080180000000000000000000000000000000000000000000000002e0000000010010000,93), (0x780d07800580e0582a03830000000000000000000000002ab077dc57bb0e70a09800070140b0000,94), (0x360d48b401c000780e01c0404c0d05406078060780906d8110000d82001800007000e806e,95), (0x240070060f013e04d4393f3c0440702c1401c02024020440b8b9840a40e01000000000000000000,96), (0x40320f74040781300c00a01c00001c00017073dbdc5ba6efa0040020281704808150080601101c13,97), (0x70001004000000000000000004817d8060b80e0f02c000c150032010080501c0380e00681400000,98), (0xa4a0a40240a81bd0026b018800000d04402f0280000000000003c0e03c1a05004700100180f04005,99), (0x781bd2a5471881503c1905b80f2b60014050000006c071820b1648ae4f002b417038006020000002,100), (0x440d00000000000000000000d01800540e000000000000000015e7c0ca23034f7179ac7157cc6a0,101), (0x3010068000b038b055ce180000180004413002f0780000000000140c0000a80000034000000c81e0,102), (0x28000003f73b53bc066f6e5c7ad2c05d65b4687668fc32d7b000c15c0000000,103), (0x580f39dca6000002481188320a141b91d14e02000000200ed100000b814018320800e00000002433,104), (0x30c0000140500e088060682e0421a2000000380206c0506e604008035f41b8000001403014090320,105), (0x401a06b4a03d5c2f3c1d701ed0001900100b8100202e0c83c0ad8f30000088080501409010058229,106), (0x1d807220,107), (0x100000381902935000000000b01813caec0000000740b04238480000000000000000000000000000,109), (0x42811b01c73c800000c05814fe800000320e006994c000006098020090000026f06c1019c784255c,110), (0x680c00000bb13aebae336000003b7180f10b00000363d87617000000640b05593ab0000001b03145,111), (0x38000000000500f00000001000000000200d02e00000098000703c00000060280b02c00000060220,112), (0x3001014000000e01c1206c000001b000000000000000000130200a000000741306c150000005800,113), (0x2c0d000000001d00000003a0600007000000000d03208016000000000000000f0401504c000000d,114), (0x6006024000000d05c0e02c000001c0381807000000004802006c050000000280000009000000008,115), (0x20180000000260e002000000001e000000a8180a02200000005c0604818000000080c0440a00011,116), (0x900000034000000000405808000000382406826000000e8140a812000000183800780c000000441d,117), (0xd0000e0200e004170000e024100540b00000068120180e000000280604008000000040400140,118), (0x360680002828090180d00000000000000000000000905c08008000501b07807,119), (0x10000000000001024000000000000400300000000000441a000000000000000000000100a,120), (0x320000000000000000000000000000000000000000000000000000000000000000000000000000,124), (0x36000000000000000000000000000000000000000000000000000,125), (0x40000e8000000000001000000000000000b000190000000000000000000000000003c000000,126), (0x3c000004001c0002000034000000000007000190000c00004000070001e00000000003000000000,127), (0x817ab8b00000000c3ccc88000710ef845fa4f00cbdca1e7416001207010078200f58000340003000,128), (0xd400c12a88814d89d1f6aa800000a23ecf07a668eb6d7dc4e6f59da89cad28b3b2c560ea51820499,129), (0x6a43ed6e55e123d12a9c00ae04b299d9d5051a5b51d24b562f6f689e054784795ee88557ad72c5b2,130), (0x29b857c99c80b76857baea1041ed5bd20e44e2b8a1cbd5df6a2e169ae57af728ce10e07cad88c514,131), (0xf0e7e5000c86f6d7aaace4dd794cc6c37c53e8b0e608ac15113e45e9c2697f1e23dfd1261dea5c79,132), (0x81d9700016a8013e0f8002ac7dbba98d5568777eeafa35c800d000003b307e629,133), (0x517c4006d00220346800a419062a0d8018302a000280,134)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v1617 : ℕ := Short.expand stream stride rawCell8611
noncomputable def rawCell8612 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5856)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t6994 : ℕ := Short.expand stream stride rawCell8612
noncomputable def rawCell8613 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 958)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t6995 : ℕ := Short.expand stream stride rawCell8613
noncomputable def rawCell8614 : ℕ := by
  run_tac
    let w := short (thin 10 0x18b001a974ae88d9730332cc3505d3198ba63816a11b568192a0822d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t6996 : ℕ := Short.expand stream stride rawCell8614
noncomputable def rawCell8615 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d8001bcb4ae0f92b311b2cd6305d55d0ba63316a94d568236a0832541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t6997 : ℕ := Short.expand stream stride rawCell8615
noncomputable def rawCell8616 : ℕ := by
  run_tac
    let w := short (thin 10 0x17a001ae84ae95c972c672cdb745d3370ba1fc16a14b569b3450b690a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t6998 : ℕ := Short.expand stream stride rawCell8616
noncomputable def rawCell8617 : ℕ := by
  run_tac
    let w := short (thin 10 0x15d801c5ecae796972a5d2cc58c5d04055a74416b5742e98cc50b1c0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t6999 : ℕ := Short.expand stream stride rawCell8617
noncomputable def rawCell8618 : ℕ := by
  run_tac
    let w := short (thin 10 0x183801ad1cae8c2972cb72cdf005d2c10ba0c316b51e2e979050aeb8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7000 : ℕ := Short.expand stream stride rawCell8618
noncomputable def rawCell8619 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x3f803800000000000000000000000,15), (0x1400048000000000100000800000000000000000000000000000000000000000000000000000000,16), (0xc5de7d7b6ea7299a1e7009d7a792c7bdfd3d4695040a5a624ad268d780007f800003800000000060,17), (0x4400f000c002a00202003200a3000001faa30805856ab1c197050d01214874643444b6e89951122,18), (0x400d800007800000000000000000000000000003c003800a003a007883001c200020,19), (0x3a006c00000000000050004e2582e5480c0962f1a83f281edf91e05cce66c1a831d46efc0,20), (0x7000001c00000700000d0003248a004c00000000640000080000000600000000000000000050000,21), (0x3800029a000200000930022000008000e002c0000000,22), (0xd4a6ea224d06a8c7a03c255f2a0f21c294b23899757c000000000000000000000000000000000000,27), (0x93b6e14b403d5a2d8c400000000000000000000000000000000000000000003a00000507b3540ee5,28), (0xfe3675b407477c9f5e4cf1e69a3df3daba7c5ef39e1f038301a09f638b8590,29), (0x8e42edf8573960223e635d1eff7b35c27b70fad27aad0874c1000000000000000000000000000000,31), (0x3472af40000400000058caf6d6bb4c5483754a543800040004538695cd92da868527,32), (0x2430000000000,33), (0xe9afe432c5c1d2000000000000000000000000000000000000000000000000000000000000000000,44), (0xd52c2b25b6ed1a90bdfd339300ef1920555a3df6af5f0bf6fc5fb02f5eeae518df2b90779814a251,45), (0xa1d4c2637189b309a10126e087b7b064d9c2b13b767788ecf5f088219db5bbe12591dcbf53433806,46), (0x44c8648f49b34cf4434eb67285c9c9ad5645d8b0e6d905a1bc946af5a59d370161d887d27772f407,47), (0x27ca0b79a57474de56906768caa8476b80b7f2657428a833a01,48), (0x45a0000000000000000000000000000000000000000000000000000000000000000000,57), (0x450b7999d94d803ade3c000000000000000000000000000000000000000000800000000000000000,64), (0x200000000000000000000000000000000000007f11707774,65), (0x3c0000000000000000000000000000000000000b6edd1b39230903aebd7b90109a4000000000000,68), (0x2c00000000000000000000000000000000010000000000000000000000000014000000000000000,69), (0x48000000000000000000000000000800000000000000000000000098000,70), (0x7400000000000000000d0000b00000000000000,71), (0x320000000000000000000000000000000000000000000000000000000000000,72), (0x2c000000000000000000000000000000000000000000000000000000000,73), (0x2e000000000000000000000000000000000008000000000000000000000001400000,74), (0x180000000000000,75), (0x440000000000000000000000000000000700000000000000000000,76), (0x10000000000000000000001814a03414b80000000000000500000000000000000000000000800,77), (0xd0000000000000000000000000000000000000000000000000002600000000000000005000000000,78), (0x2400000000000003c0000000000000000,79), (0x2400000000000000000000000006000000000000000000000000000000000000001200000000000,80), (0x64000000000000f68000000000000c000000000001c60e2c0000000000000000,81), (0xc80000000000000000000000006800000000000000000000000500000000,82), (0x300000000000000000000000000006c0000000000000000000000000000000000000,83), (0x70000000000000000000000000000050000000000000000000000000000,84), (0x28000000000000000000000008580000000,85), (0x32000000000000000000000000000000000000000002800000000000000000000000,91), (0x1000000000000000000000000001b000000000000000,92), (0x500000000000000,94), (0x1800000000000000000000000000000000000000000000000000000000000000,95), (0x80000000000000000000000000006c000000000000000000000000000,97), (0x2e0000000000000000000000000000000000000000f000000000000000000000000000000,98), (0x2000000000000001c00000000000000000000000000000000000000000,99), (0x43e371e324380000000000000000000001100000000000000000000000000000000000002c000000,100), (0xd00000000000000000000000000001b00000000000000004c43c720057af653f8088407e8135,101), (0xb83806000000000000d48800000c000000000012580000000000000f000000000001400000000000,102), (0xe000000000000000000000000000000000000000000000000000c780000000,103), (0x1ef00000000000000000000000000000000000002540000000000000000000000000002fb,104), (0xc240000000000000000000000000e800000000000000000000000000000d78000000000000000000,105), (0x150000000000000000000000000001ab0000000000000000000000000,106), (0x400000000000000b80000000000000002a0000000000000000280000000000000000000000000000,109), (0x640000000000000600000000000000700000000000000700000000000000000000000,110), (0xa0000000000000000b00000000000000580000000000000880000000000000018000000000000,111), (0x1300000000000000000000000000000000000000800000000000002c00000000000,112), (0x140000000000000640000000000000000000000000000000a00000000000001d0000000000,113), (0x10000000000000000500000000000000000c0000000000000000000000540000000,114), (0x3000000000000001800000000000005c0000000000000001b0000000000000005000000000,115), (0x500000000000000000000000a000000000000012000000000000001200000000000000700000,116), (0x58000000000000000000001c00000000000001c00000000000002600000000000000180000000000,117), (0x1000000000000001800000000000000700000000000001600000000000001e000000000000000,118), (0xe80000000000000000000000000000008000000000000,119), (0x3e09e7593000000000000000000000000000000000000000000000,134)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v1618 : ℕ := Short.expand stream stride rawCell8619
noncomputable def rawCell8620 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5838)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7001 : ℕ := Short.expand stream stride rawCell8620
noncomputable def rawCell8621 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 952)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7002 : ℕ := Short.expand stream stride rawCell8621
noncomputable def rawCell8622 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x12c08800000000000000000000000,15), (0x640006c0002c00001a0003000000000000000000000000000000000000000000000000000000000,16), (0x29a06c8326b23b5328702b4260759ba9678254c3119b214d488f8caf0000c38000034000000002a0,17), (0x30003800400180042c00660b848000020f39ab69d375891119b16c134b993ea558eb0f435d64f17,18), (0x1c0020000004000000000000000000000000000054006000e00280058810012400040,19), (0x3c0050000000000000b800ccb7698270862543b43577b06cb4dbca1ba84a913125fdac3c0,20), (0x6400001200000f00000b801bb8020020000000002c00001a0000000500000000000000000070000,21), (0x7000010e0002e00000a001a000002001800780000000,22), (0x5d38590716b4c7b9556d41e17999c7ada17baa0ee9c6000000000000000000000000000000000000,27), (0x72263d6a0e2b68db8da00000000000000000000000000000000000000000003800000652e1c5c9c6,28), (0x1aead24c21ae8df703938e5a2d27179229c30e6ad00047a0ea648d35c40f9bd,29), (0xe25ccb4202aea4f218d72ae287b74b50d5a469274581ef1ad7000000000000000000000000000000,31), (0x27a9554d0006000000511139905cb8e5b9d411c1ca00440006a6d4540e044c36718f,32), (0x1af0000000000,33), (0x43a4448b05b4c4000000000000000000000000000000000000000000000000000000000000000000,44), (0x2b5114e46ee231ba1e447416b4a5edd0dfc4e896c4ee86976e942e83957a5be46c5cb9764fc6ba46,45), (0xa978e99a56dd8f08aa6dca537da58e3cc53ec06292f81de8f0cb53a57ae60425a9e914ab182db8d8,46), (0xd24c6a9d8e2b15487b0bce599f702a43ac0ab43de804f91f939224f2c165996cc916bbf7a0e28cfe,47), (0x129f42a1b011da7d69412a044861d228b5f17c10edce6aacea9d,48), (0x4004000000000000000000000000000000000000000000000000000000000000000000,57), (0x14213be08e7930d1825b000000000000000000000000000000000000000001800000000000000000,64), (0x2e0000000000000000000000000000000000005a81692814,65), (0x4cc00000000000000000000000000000000000007c9b861a27cc3650817701ebdf4c000000000000,68), (0x80000000000000000000000000000000000800000000000000000000000001d000000000000000,69), (0x2c000000000000000000000000000500000000000000000000000030000,70), (0x480000000000000000020000c80000000000000,71), (0xa0000000000000000000000000000000000000000000000000000000000000,72), (0x18000000000000000000000000000000000000000000000000000000000,73), (0x26000000000000000000000000000000000018000000000000000000000001100000,74), (0x380000000000000,75), (0x640000000000000000000000000000001200000000000000000000,76), (0x1400000000000000000000c02050081e980000000000000080000000000000000000000005800,77), (0x90000000000000000000000000000000000000000000000000000000000000000000000000000000,78), (0x220000000000000040000000000000000,79), (0x780000000000000000000000001c000000000000000000000000000000000000002800000000000,80), (0x30000000000000ce4000000000000c000000000003421ad80000000000000000,81), (0xa000000000000000000000000014000000000000000000000005c0000000,82), (0x4000000000000000000000000000780000000000000000000000000000000000000,83), (0x8000000000000000000000000000018000000000000000000000000000,84), (0x9000000000000000000000000a880000000,85), (0x2e00000000000000000000000000000000000000000d800000000000000000000000,91), (0x28000000000000000000000000005000000000000000,92), (0xb00000000000000,94), (0x6000000000000000000000000000000000000000000000000000000000000000,95), (0x1800000000000000000000000000078000000000000000000000000000,97), (0x2e00000000000000000000000000000000000000013000000000000000000000001300000,98), (0x35e00000000000001600000000000000000000000000000000000000000,99), (0x1cc880a58b080000000000000000000000d000000000000000000000000000000000000004000000,100), (0x700000000000000000000000000001d00000000000000003b519bdbe8096cbef665f1b3e6db6,101), (0x80a0300000000000017680000640000000000078000000000000006800000000003c00000000000,102), (0x220000000000000000000000000000000000000000000000000009680000000,103), (0x1290000000000000000000000000000000000000050000000000000000000000000000325,104), (0x2b4000000000000000000000000349000000000000000000000000000008e8000000000000000000,105), (0x660000000000000000000000000000800000000000000000000000000,106), (0xf00000000000000c0000000000000000140000000000000000e80000000000000000000000000000,109), (0xc0000000000000080000000000000180000000000000080000000000000000000000,110), (0x18000000000000000000000000000000020000000000000090000000000000004c000000000000,111), (0x300000000000000000000003a00000000000000800000000000002800000000000,112), (0x30000000000000074000000000000000000000000000000180000000000000030000000000,113), (0x4000000000000000900000000000000003a0000000000000000000000100000000,114), (0x600000000000000200000000000000440000000000000000f0000000000000000800000000,115), (0x1600000000000000000000001e000000000000030000000000000000f00000000000001600000,116), (0x90000000000000000000002400000000000002e000000000000020000000000000000f0000000000,117), (0xf00000000000000b00000000000000400000000000000700000000000000f000000000000000,118), (0x300000000000000000000000000000058000000000000,119), (0x3268513c4c1c0000000000000000000000000000000000000000000000,134)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v1619 : ℕ := Short.expand stream stride rawCell8622
noncomputable def rawCell8623 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 8201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7003 : ℕ := Short.expand stream stride rawCell8623
noncomputable def rawCell8624 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6665)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7004 : ℕ := Short.expand stream stride rawCell8624
noncomputable def rawCell8625 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4634)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7005 : ℕ := Short.expand stream stride rawCell8625
noncomputable def rawCell8626 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6667)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7006 : ℕ := Short.expand stream stride rawCell8626
noncomputable def rawCell8627 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6669)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7007 : ℕ := Short.expand stream stride rawCell8627
noncomputable def rawCell8628 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6671)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7008 : ℕ := Short.expand stream stride rawCell8628
noncomputable def rawCell8629 : ℕ := by
  run_tac
    let w := short (thin 10 0xc8401991cae4ac972a912cc002ad3000ba62316a02d569ae05081a541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7009 : ℕ := Short.expand stream stride rawCell8629
noncomputable def rawCell8630 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4638)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7010 : ℕ := Short.expand stream stride rawCell8630
noncomputable def rawCell8631 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4640)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7011 : ℕ := Short.expand stream stride rawCell8631
noncomputable def rawCell8632 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4642)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7012 : ℕ := Short.expand stream stride rawCell8632
noncomputable def rawCell8633 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4644)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7013 : ℕ := Short.expand stream stride rawCell8633
noncomputable def rawCell8634 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6673)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7014 : ℕ := Short.expand stream stride rawCell8634
noncomputable def rawCell8635 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4646)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7015 : ℕ := Short.expand stream stride rawCell8635
noncomputable def rawCell8636 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4648)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7016 : ℕ := Short.expand stream stride rawCell8636
noncomputable def rawCell8637 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6675)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7017 : ℕ := Short.expand stream stride rawCell8637
noncomputable def rawCell8638 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6689)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7018 : ℕ := Short.expand stream stride rawCell8638
noncomputable def rawCell8639 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4650)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7019 : ℕ := Short.expand stream stride rawCell8639
noncomputable def rawCell8640 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4652)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7020 : ℕ := Short.expand stream stride rawCell8640
noncomputable def rawCell8641 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4654)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7021 : ℕ := Short.expand stream stride rawCell8641
noncomputable def rawCell8642 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4664)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7022 : ℕ := Short.expand stream stride rawCell8642
noncomputable def rawCell8643 : ℕ := by
  run_tac
    let w := short (thin 10 0x152001cbf4ae97297242e54e27c5d42c0ba1caaaa36f56876ea0addd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7023 : ℕ := Short.expand stream stride rawCell8643
noncomputable def rawCell8644 : ℕ := by
  run_tac
    let w := short (thin 10 0x157001c7dcae17a2b32e52ce2585d0df55a85816ab195686dea08edd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7024 : ℕ := Short.expand stream stride rawCell8644
noncomputable def rawCell8645 : ℕ := by
  run_tac
    let w := short (thin 28 0xd1010a7c0154d80e2ae0095480241f2854eed0550f14f5e72b11f72b65fa5d4d0147a2c94b4692885e8ab4b94ad21729a31d5622585bc4f8af1bea930b02cc72aa98ff55b8ee1663b9551632a28dbd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7025 : ℕ := Short.expand stream stride rawCell8645
noncomputable def rawCell8646 : ℕ := by
  run_tac
    let w := short (thin 40 0x97a020a7c0294d80c2ae017548014c8251c3e5091eaa1d4ba406776848c0104a6d2129fa9712cf2b690a5cd334a2a1e2bcbce53e3ee5b4bf4b09a02874592b68d25c0bd14897295a42e57463aa342d0a385514d12c2ca27c5b8d554988417632750a160510e554b1fea831dc28c772a5ac6541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7026 : ℕ := Short.expand stream stride rawCell8646
noncomputable def rawCell8647 : ℕ := by
  run_tac
    let w := short (thin 10 0x14d801af394ea2c9734692ccb7ead4f50baa2c16a3fd56a3b8508ee541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7027 : ℕ := Short.expand stream stride rawCell8647
noncomputable def rawCell8648 : ℕ := by
  run_tac
    let w := short (thin 35 0x1a200955c0e29f004536036ab805952006b209550f94147aa828eed0acfd4b8a4294b4cd28a878a9af39498fb9712fd2c6680aa5164a2a349582f451a5ca5590b94b18ea8e5bf5606aaadc420b3193aa93d42e28b0588df54e85815639552c7faae4770a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7028 : ℕ := Short.expand stream stride rawCell8648
noncomputable def rawCell8649 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6696)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7029 : ℕ := Short.expand stream stride rawCell8649
noncomputable def rawCell8650 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6699)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7030 : ℕ := Short.expand stream stride rawCell8650
noncomputable def rawCell8651 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6701)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7031 : ℕ := Short.expand stream stride rawCell8651
noncomputable def rawCell8652 : ℕ := by
  run_tac
    let w := short (thin 10 0x14f801d0f14e8fb9732fd2ce7d45d153d5a304aaa37d56a160508e5541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7032 : ℕ := Short.expand stream stride rawCell8652
noncomputable def rawCell8653 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6704)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7033 : ℕ := Short.expand stream stride rawCell8653
noncomputable def rawCell8654 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6721)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7034 : ℕ := Short.expand stream stride rawCell8654
noncomputable def rawCell8655 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6723)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7035 : ℕ := Short.expand stream stride rawCell8655
noncomputable def rawCell8656 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6725)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7036 : ℕ := Short.expand stream stride rawCell8656
noncomputable def rawCell8657 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6727)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7037 : ℕ := Short.expand stream stride rawCell8657
noncomputable def rawCell8658 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6729)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7038 : ℕ := Short.expand stream stride rawCell8658
noncomputable def rawCell8659 : ℕ := by
  run_tac
    let w := short (thin 10 0x155c01cfd4aea429734cd2cc662ad42d0ba85516a35556a210508c9d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7039 : ℕ := Short.expand stream stride rawCell8659
noncomputable def rawCell8660 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6746)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7040 : ℕ := Short.expand stream stride rawCell8660
noncomputable def rawCell8661 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6748)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7041 : ℕ := Short.expand stream stride rawCell8661
noncomputable def rawCell8662 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6750)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7042 : ℕ := Short.expand stream stride rawCell8662
noncomputable def rawCell8663 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6752)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7043 : ℕ := Short.expand stream stride rawCell8663
noncomputable def rawCell8664 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6754)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7044 : ℕ := Short.expand stream stride rawCell8664
noncomputable def rawCell8665 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6769)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7045 : ℕ := Short.expand stream stride rawCell8665
noncomputable def rawCell8666 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6771)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7046 : ℕ := Short.expand stream stride rawCell8666
noncomputable def rawCell8667 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6775)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7047 : ℕ := Short.expand stream stride rawCell8667
noncomputable def rawCell8668 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6777)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7048 : ℕ := Short.expand stream stride rawCell8668
noncomputable def rawCell8669 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6791)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7049 : ℕ := Short.expand stream stride rawCell8669
noncomputable def rawCell8670 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6793)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7050 : ℕ := Short.expand stream stride rawCell8670
noncomputable def rawCell8671 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6795)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7051 : ℕ := Short.expand stream stride rawCell8671
noncomputable def rawCell8672 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6797)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7052 : ℕ := Short.expand stream stride rawCell8672
noncomputable def rawCell8673 : ℕ := by
  run_tac
    let w := short (thin 10 0xaa0019634ae2ec972a592cd3bc5d2858ba99516b3862ea6f8509a8d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7053 : ℕ := Short.expand stream stride rawCell8673
noncomputable def rawCell8674 : ℕ := by
  run_tac
    let w := short (thin 10 0x894018b5cae31c9725d92cc09c5d2870ba50b16b3f22ea70c50cdf0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7054 : ℕ := Short.expand stream stride rawCell8674
noncomputable def rawCell8675 : ℕ := by
  run_tac
    let w := short (thin 10 0xafc01958cae5299726392cd2145d4ce8ba50e16a64b56a7e450ce18a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7055 : ℕ := Short.expand stream stride rawCell8675
noncomputable def rawCell8676 : ℕ := by
  run_tac
    let w := short (thin 28 0x120103e80148040e15f80922502408c55555a5516d4af1779705632b45ae5d301ca72d694a2fd2894a65b18e4ad2ec95aa662e12145b8138af99d152a1c2cd42c59cd18bb555166a2c2d0c96a2cfc8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7056 : ℕ := Short.expand stream stride rawCell8676
noncomputable def rawCell8677 : ℕ := by
  run_tac
    let w := short (thin 40 0x3530203e80288040c15f817225014edf29c118a92a64bd506946aad2c9ede54a8bcb214e9702812b4b2e5c8bfca22da97c2ef2bcac65b0b5cb06039465ad2b45fa5c294ca831c95a5d92f54cc532768a3a9c80c90a2c809c5bcb58a9536176a02289438512858ab9a3142aaa28d45855992d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7057 : ℕ := Short.expand stream stride rawCell8677
noncomputable def rawCell8678 : ℕ := by
  run_tac
    let w := short (thin 10 0x7f8018be4ae17e97258f2cd6e85d02e8ba55c16aaaa2e945850cc28a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7058 : ℕ := Short.expand stream stride rawCell8678
noncomputable def rawCell8679 : ℕ := by
  run_tac
    let w := short (thin 10 0x804018bbcae2d69722fd2cd5905d2990ba05d16b3462e955450a8b0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7059 : ℕ := Short.expand stream stride rawCell8679
noncomputable def rawCell8680 : ℕ := by
  run_tac
    let w := short (thin 28 0xf0103d6014a700e1008091fe0248de554e14a54a74af9479702ef2b45f25d0eb94760394ad57288b5a5b0bf4ad2c795a91c2e15905badd0af5321520ba2cd57059d510bb65216752c2d268c52aaa8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7060 : ℕ := Short.expand stream stride rawCell8680
noncomputable def rawCell8681 : ℕ := by
  run_tac
    let w := short (thin 40 0x3300203d6028a700c1008171fe014a7f29d1bca92224bd03728670a54955a54acecb214d9704fb2b45025c8ad4a294e97d28f2bc5de5b0be4b01d7286c072b5aae5c16b4a817e95a58f2f5238530108a300d14cac82c96e85ba428a90271769de288174512ae0abaa2142ca428ea5855cd18a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7061 : ℕ := Short.expand stream stride rawCell8681
noncomputable def rawCell8682 : ℕ := by
  run_tac
    let w := short (thin 10 0xa7001ca3cae603972d572cc012ad3400ba69316b5442e994850d4b0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7062 : ℕ := Short.expand stream stride rawCell8682
noncomputable def rawCell8683 : ℕ := by
  run_tac
    let w := short (thin 35 0x1e0087500e0f580429c0364020587f806a9fcb546f2948892a8e14aa8a6cb814094a2b528a53a59ca3ca91779702f92c475caa301ca26ab9585ad2985fa55963cab48e14e0095612145d8138b34ef168d002e1a4c58a990ae05d156ab82aea885e3290a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7063 : ℕ := Short.expand stream stride rawCell8683
noncomputable def rawCell8684 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6799)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7064 : ℕ := Short.expand stream stride rawCell8684
noncomputable def rawCell8685 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6815)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7065 : ℕ := Short.expand stream stride rawCell8685
noncomputable def rawCell8686 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6813)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7066 : ℕ := Short.expand stream stride rawCell8686
noncomputable def rawCell8687 : ℕ := by
  run_tac
    let w := short (thin 10 0x7c40195dcae16b97258d2cc0345d28f8ba98d16aa1c2e942c50cca8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7067 : ℕ := Short.expand stream stride rawCell8687
noncomputable def rawCell8688 : ℕ := by
  run_tac
    let w := short (thin 10 0x7d00196d4ae2b19722d72cc0845d4d20ba51f16b33a2e943850a858a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7068 : ℕ := Short.expand stream stride rawCell8688
noncomputable def rawCell8689 : ℕ := by
  run_tac
    let w := short (thin 28 0xb01053a0147ac0e0fa0091f1024fc12d40dca510014f94e9705b52b4aee5d4a3ca717794a2f9288ac65b0b5cad2c695b4422e00845b8068af9a4152a3e2ce63459a990bb05d166ab82d267452a870a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7069 : ℕ := Short.expand stream stride rawCell8689
noncomputable def rawCell8690 : ℕ := by
  run_tac
    let w := short (thin 40 0x32402053a0287ac0c0fa0171f101487929df82592ad4bd39d28606e54941a54a79cb260497029b2b453a5c8b14a22002bd29d2bcb6a5b15dcb09479462ef2b45f25c158ca816b95a58d2f6884532b88a354714c0422c80345ba768a9a9c83691428947c514c68ab5321420ba28d57055cce8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7070 : ℕ := Short.expand stream stride rawCell8690
noncomputable def rawCell8691 : ℕ := by
  run_tac
    let w := short (thin 10 0x7ac01ca74ae1779722f92cd7ac5d2f50ba61716aa642e817450aae0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7071 : ℕ := Short.expand stream stride rawCell8691
noncomputable def rawCell8692 : ℕ := by
  run_tac
    let w := short (thin 35 0x160087580e14e8041eb0363e80587c406a1e4b57e0954ab52a80dcaab024b814e94a2c5288800a9ca74a92da9705772c651e5a0bbca217c9585632985ae559634aba2114ebd62e13b45dd4e41348a168bd42e185c58cd20ae51f15731a2ad4c85e02e8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7072 : ℕ := Short.expand stream stride rawCell8692
noncomputable def rawCell8693 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 7883)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7073 : ℕ := Short.expand stream stride rawCell8693
noncomputable def rawCell8694 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6817)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7074 : ℕ := Short.expand stream stride rawCell8694
noncomputable def rawCell8695 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6819)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7075 : ℕ := Short.expand stream stride rawCell8695
noncomputable def rawCell8696 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6821)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7076 : ℕ := Short.expand stream stride rawCell8696
noncomputable def rawCell8697 : ℕ := by
  run_tac
    let w := short (thin 10 0xa740190014e2da9725772cd8f45d005d5aac416b3482e947c50cc68a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7077 : ℕ := Short.expand stream stride rawCell8697
noncomputable def rawCell8698 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 7886)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7078 : ℕ := Short.expand stream stride rawCell8698
noncomputable def rawCell8699 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 7887)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7079 : ℕ := Short.expand stream stride rawCell8699
noncomputable def rawCell8700 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 7888)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7080 : ℕ := Short.expand stream stride rawCell8700
noncomputable def rawCell8701 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6830)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7081 : ℕ := Short.expand stream stride rawCell8701
noncomputable def rawCell8702 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6843)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7082 : ℕ := Short.expand stream stride rawCell8702
noncomputable def rawCell8703 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4707)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7083 : ℕ := Short.expand stream stride rawCell8703
noncomputable def rawCell8704 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6850)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7084 : ℕ := Short.expand stream stride rawCell8704
noncomputable def rawCell8705 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7000)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7085 : ℕ := Short.expand stream stride rawCell8705
noncomputable def rawCell8706 : ℕ := by
  run_tac
    let w := short (thin 10 0x834018b14ae17f9725752cd5dc5d54e41a48a16aa6c2e940450ca90a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7086 : ℕ := Short.expand stream stride rawCell8706
noncomputable def rawCell8707 : ℕ := by
  run_tac
    let w := short (thin 10 0x844018a74ae2cb9722ff2cd45c5d2768baa9c82b2d62e94d850a808a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7087 : ℕ := Short.expand stream stride rawCell8707
noncomputable def rawCell8708 : ℕ := by
  run_tac
    let w := short (thin 28 0xc0103ac0147500e10880920d0250b72d5112553024af14d97029d2b458a5d13eca714094a2b5288b2e5b0bfcad2ba95b2fa2e145c5babb8af4ed15353904d22859a428bb0271669de2d25ac52a9b0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7088 : ℕ := Short.expand stream stride rawCell8708
noncomputable def rawCell8709 : ℕ := by
  run_tac
    let w := short (thin 40 0x32c0203ac0287500c10881720d014bcb29e16e593f44bd55a9468892c953254aabcb227b9705212b50ee5ca3bca260497c29b2bc53a5b0b14b027d9462812b456a5c165ca817f95a5752f65f4532998a353814ca2e2c95dc5bced8a961017740c28aa72012450ab48514204e28d3bc55cb58a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7089 : ℕ := Short.expand stream stride rawCell8709
noncomputable def rawCell8710 : ℕ := by
  run_tac
    let w := short (thin 10 0x750018a6cae1409722b52ce6045d0108ba00d16a90a2e809c50a778a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7090 : ℕ := Short.expand stream stride rawCell8710
noncomputable def rawCell8711 : ℕ := by
  run_tac
    let w := short (thin 35 0x18008a900e0eb0041d403642205883406af2cb585b954fd12a91125a93dcb843b94a8ef289812598a6ca914e9702c52c49f65a0a04a215a9585972985fe5595d4ab97d14f3022e276c5db080b3a061680422e003458a768aea9c8169142ad2145e0138a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7091 : ℕ := Short.expand stream stride rawCell8711
noncomputable def rawCell8712 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4715)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7092 : ℕ := Short.expand stream stride rawCell8712
noncomputable def rawCell8713 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7002)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7093 : ℕ := Short.expand stream stride rawCell8713
noncomputable def rawCell8714 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7004)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7094 : ℕ := Short.expand stream stride rawCell8714
noncomputable def rawCell8715 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7006)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7095 : ℕ := Short.expand stream stride rawCell8715
noncomputable def rawCell8716 : ℕ := by
  run_tac
    let w := short (thin 10 0x75801b024ae14e9722c52cd2385d2b88ba54716a9da2eaa7200a450a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7096 : ℕ := Short.expand stream stride rawCell8716
noncomputable def rawCell8717 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4727)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7097 : ℕ := Short.expand stream stride rawCell8717
noncomputable def rawCell8718 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4734)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7098 : ℕ := Short.expand stream stride rawCell8718
noncomputable def rawCell8719 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4736)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7099 : ℕ := Short.expand stream stride rawCell8719
noncomputable def rawCell8720 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7014)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7100 : ℕ := Short.expand stream stride rawCell8720
noncomputable def rawCell8721 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4747)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7101 : ℕ := Short.expand stream stride rawCell8721
noncomputable def rawCell8722 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7018)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7102 : ℕ := Short.expand stream stride rawCell8722
noncomputable def rawCell8723 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7020)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7103 : ℕ := Short.expand stream stride rawCell8723
noncomputable def rawCell8724 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7028)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7104 : ℕ := Short.expand stream stride rawCell8724
noncomputable def rawCell8725 : ℕ := by
  run_tac
    let w := short (thin 10 0xa900193dcae43b9728ef2ce7945d2998ba53816b3b62e984050d030a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7105 : ℕ := Short.expand stream stride rawCell8725
noncomputable def rawCell8726 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4755)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7106 : ℕ := Short.expand stream stride rawCell8726
noncomputable def rawCell8727 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4757)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7107 : ℕ := Short.expand stream stride rawCell8727
noncomputable def rawCell8728 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4767)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7108 : ℕ := Short.expand stream stride rawCell8728
noncomputable def rawCell8729 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4784)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7109 : ℕ := Short.expand stream stride rawCell8729
noncomputable def rawCell8730 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7030)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7110 : ℕ := Short.expand stream stride rawCell8730
noncomputable def rawCell8731 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4786)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7111 : ℕ := Short.expand stream stride rawCell8731
noncomputable def rawCell8732 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4797)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7112 : ℕ := Short.expand stream stride rawCell8732
noncomputable def rawCell8733 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7032)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7113 : ℕ := Short.expand stream stride rawCell8733
noncomputable def rawCell8734 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7034)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7114 : ℕ := Short.expand stream stride rawCell8734
noncomputable def rawCell8735 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4804)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7115 : ℕ := Short.expand stream stride rawCell8735
noncomputable def rawCell8736 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4806)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7116 : ℕ := Short.expand stream stride rawCell8736
noncomputable def rawCell8737 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4818)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7117 : ℕ := Short.expand stream stride rawCell8737
noncomputable def rawCell8738 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4824)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7118 : ℕ := Short.expand stream stride rawCell8738
noncomputable def rawCell8739 : ℕ := by
  run_tac
    let w := short (thin 10 0xd2801a79cae517972f192cc5405d0940ba5ca16ab7e2e96ec50ce68a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7119 : ℕ := Short.expand stream stride rawCell8739
noncomputable def rawCell8740 : ℕ := by
  run_tac
    let w := short (thin 10 0xd4c01a834ae7b7972a2f2cc4445d2cc8ba12816b38c2e96fc50add8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7120 : ℕ := Short.expand stream stride rawCell8740
noncomputable def rawCell8741 : ℕ := by
  run_tac
    let w := short (thin 28 0x23010648014cc00e1a980934a024aee555b90a51ce94f0372b0a0d2b53ce5d1c294755694ab3b289ede5b28bcad78c95ab062e04445b8a80af5991522502cd72859ae60bb1a0166b962d271852adf8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7121 : ℕ := Short.expand stream stride rawCell8741
noncomputable def rawCell8742 : ℕ := by
  run_tac
    let w := short (thin 40 0x794020648028cc00c1a981734a0141cc51d5dca935c95d839286dc8549c90a4c0b95255a9708892b55325caabca239d2bc06e53d41a5b279cb0385286aad2b56765c3dbca851795af192f560c530970a314414c2222c85405bac28a9192176b022884a0512e50ab5cc14234028d72c55ce30a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7122 : ℕ := Short.expand stream stride rawCell8742
noncomputable def rawCell8743 : ℕ := by
  run_tac
    let w := short (thin 10 0xcc00181b94e556972b3b2cdb1c5d1a88ba31e16ab982e868050ae58a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7123 : ℕ := Short.expand stream stride rawCell8743
noncomputable def rawCell8744 : ℕ := by
  run_tac
    let w := short (thin 35 0x46008cb00e1920043300366a6058d2806873155577294d72529b90aaaad4b854c94aaaf288e74a981b9495069709e72c4e14aa2ab4a259d958f6f29945e55bc64ab58314ed8e2e16145d8c90b35811686a22e0c7858acc8ae128156b942ad7305e0d00a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7124 : ℕ := Short.expand stream stride rawCell8744
noncomputable def rawCell8745 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7046)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7125 : ℕ := Short.expand stream stride rawCell8745
noncomputable def rawCell8746 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7048)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7126 : ℕ := Short.expand stream stride rawCell8746
noncomputable def rawCell8747 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7050)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7127 : ℕ := Short.expand stream stride rawCell8747
noncomputable def rawCell8748 : ℕ := by
  run_tac
    let w := short (thin 10 0xc90019ce94e5069729e72ccc2c5d35f8ba70316ab322e84a050ae50a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7128 : ℕ := Short.expand stream stride rawCell8748
noncomputable def rawCell8749 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7053)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7129 : ℕ := Short.expand stream stride rawCell8749
noncomputable def rawCell8750 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7059)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7130 : ℕ := Short.expand stream stride rawCell8750
noncomputable def rawCell8751 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7061)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7131 : ℕ := Short.expand stream stride rawCell8751
noncomputable def rawCell8752 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7063)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7132 : ℕ := Short.expand stream stride rawCell8752
noncomputable def rawCell8753 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7065)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7133 : ℕ := Short.expand stream stride rawCell8753
noncomputable def rawCell8754 : ℕ := by
  run_tac
    let w := short (thin 10 0xcb001aad4ae54c972aaf2cd5cc5d0970ba14416ab0a2e864850ac08a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7134 : ℕ := Short.expand stream stride rawCell8754
noncomputable def rawCell8755 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7071)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7135 : ℕ := Short.expand stream stride rawCell8755
private noncomputable def wireM72R24S0 : ℕ × ℕ := ⟨(v832 + ((v825 + ((v1591 + (0 <<< 5)) <<< 5)) <<< 5)), (t6994 + ((t7001 + ((t7003 + (0 <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM72R24S0 : Bundle.Follows s 1099511627776 wireM72R24S0.1 wireM72R24S0.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM72R28S0 : ℕ × ℕ := ⟨(v121 + ((v120 + ((v1153 + ((v530 + ((v1154 + ((v1155 + ((v1156 + ((v531 + ((v532 + ((v533 + ((v534 + ((v1157 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t6995 + ((t7002 + ((t7004 + ((t7005 + ((t7006 + ((t7007 + ((t7008 + ((t7010 + ((t7011 + ((t7012 + ((t7013 + ((t7014 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM72R28S0 : Bundle.Follows s 35184372088832 wireM72R28S0.1 wireM72R28S0.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM72R28S1 : ℕ × ℕ := ⟨(v535 + ((v536 + ((v1158 + ((v1165 + ((v537 + ((v538 + ((v539 + ((v544 + ((v1166 + ((v1167 + ((v1168 + ((v1169 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t7015 + ((t7016 + ((t7017 + ((t7018 + ((t7019 + ((t7020 + ((t7021 + ((t7022 + ((t7029 + ((t7030 + ((t7031 + ((t7033 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM72R28S1 : Bundle.Follows s 35184372088832 wireM72R28S1.1 wireM72R28S1.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM72R28S2 : ℕ × ℕ := ⟨(v1176 + ((v1177 + ((v1178 + ((v1179 + ((v1180 + ((v1187 + ((v1188 + ((v1189 + ((v1190 + ((v1191 + ((v1198 + ((v1199 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t7034 + ((t7035 + ((t7036 + ((t7037 + ((t7038 + ((t7040 + ((t7041 + ((t7042 + ((t7043 + ((t7044 + ((t7045 + ((t7046 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM72R28S2 : Bundle.Follows s 35184372088832 wireM72R28S2.1 wireM72R28S2.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM72R28S3 : ℕ × ℕ := ⟨(v1201 + ((v1202 + ((v1209 + ((v1210 + ((v1211 + ((v1212 + ((v1213 + ((v1221 + ((v1220 + ((v1222 + ((v1223 + ((v1224 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t7047 + ((t7048 + ((t7049 + ((t7050 + ((t7051 + ((t7052 + ((t7064 + ((t7065 + ((t7066 + ((t7074 + ((t7075 + ((t7076 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM72R28S3 : Bundle.Follows s 35184372088832 wireM72R28S3.1 wireM72R28S3.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM72R28S4 : ℕ × ℕ := ⟨(v1227 + ((v1228 + ((v547 + ((v1230 + ((v1233 + ((v548 + ((v1234 + ((v1235 + ((v1236 + ((v553 + ((v556 + ((v557 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t7081 + ((t7082 + ((t7083 + ((t7084 + ((t7085 + ((t7092 + ((t7093 + ((t7094 + ((t7095 + ((t7097 + ((t7098 + ((t7099 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM72R28S4 : Bundle.Follows s 35184372088832 wireM72R28S4.1 wireM72R28S4.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM72R28S5 : ℕ × ℕ := ⟨(v1239 + ((v562 + ((v1241 + ((v1242 + ((v1245 + ((v565 + ((v566 + ((v571 + ((v574 + ((v1246 + ((v575 + ((v580 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t7100 + ((t7101 + ((t7102 + ((t7103 + ((t7104 + ((t7106 + ((t7107 + ((t7108 + ((t7109 + ((t7110 + ((t7111 + ((t7112 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM72R28S5 : Bundle.Follows s 35184372088832 wireM72R28S5.1 wireM72R28S5.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM72R28S6 : ℕ × ℕ := ⟨(v1247 + ((v1248 + ((v583 + ((v584 + ((v589 + ((v592 + ((v1251 + ((v1252 + ((v1253 + ((v1254 + ((v1257 + ((v1258 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t7113 + ((t7114 + ((t7115 + ((t7116 + ((t7117 + ((t7118 + ((t7125 + ((t7126 + ((t7127 + ((t7129 + ((t7130 + ((t7131 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM72R28S6 : Bundle.Follows s 35184372088832 wireM72R28S6.1 wireM72R28S6.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM72R28S7 : ℕ × ℕ := ⟨(v1259 + ((v1260 + ((v1263 + (0 <<< 5)) <<< 5)) <<< 5)), (t7132 + ((t7133 + ((t7135 + (0 <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM72R28S7 : Bundle.Follows s 35184372088832 wireM72R28S7.1 wireM72R28S7.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM72R18S0 : ℕ × ℕ := ⟨(t6339 + ((t6342 + ((t6343 + ((t6344 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t7073 + ((t7078 + ((t7079 + ((t7080 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM72R18S0 : Bundle.Follows s 1073741824 wireM72R18S0.1 wireM72R18S0.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

lemma q6992 : Good s t6992 := Quick.move hs ready readyGate6 t6992 p844 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q6993 : Good s t6993 := Quick.move hs ready readyGate15 t6993 p208 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p1617 : Good s v1617 := Short.verify (d:=stride) hs stream_ok v1617 [(0xf8080100f0000000000000000000000000,group13), (0xa8000282e00000000000000000000000000000000000000000000000000000000000000000000000,group14), (0x48cc5c43d2b04031f3174d6c7b8e082336ce24c01f348e1416e8d808001507400034000012000000,group15), (0x14000440005c00001e0400000001d0581951653a8b1dadc1b03d099b6bc52df40ec751b0e903f08,group16), (0x72fd456e0c661c27556d5c2d0b61623183701b4018cc56ad652192990000708000016000000000e0,group17), (0x5c001001d0004007020040a8024000034e967c4d9c3e152f9e4e11593752f07cc001ce8ef4a8a25,group18), (0x74004000002000000000000000000000000000006000c801c003c004ef10012c00120,group19), (0x34006000000000000098005b610f0775db393388eec5355115b22ee2d94929889a14bc680,group20), (0x4c00000400000700000d000603860010000000007800003a0000000000000000000000000078000,group21), (0xc9a60d47556b7c3b688e21873e46ab8680c03800034e0000200032b0002000001003400000000000,group22), (0x5958f33222b96094da4c3df342cac8367c5c6377531c36062664a9efb60f3cdc9c1886c9faae8e0,group23), (0x1002002200033a3f5406000010000090000000507000200963b53a12814,group24), (0x6d1504a15ebd77e38b4c04bb2b6ed18000a0000000000d800f00102c267305800002400000500000,group25), (0x32244d165d4f7000195438629b2ae003004ddb8ce8493c143965501638bc7b17b45d1b092aa79f24,group26), (0x6ed82c1ba8601c95da76e57f42a8e86a58061903e56a228bd971e12cc73bf711d510ba97608f94,group27), (0x72b72dad48484ac9852e000840001200180048000000000393001a00400100308000056135305035,group28), (0xea8e0c188433ab30016f9b288f3dae0a99d345273925298ad0583bc7aaa1ef6908d42a178bdbd237,group29), (0x5d1b90c78bc9f2a76c519bd3663c815221d7bee885423705e7a99bb2ec5a7e42ef23c2c19f0b87db,group30), (0xd258f857ad1b7852d69bcb24ad0a6ae5b1e073ba0c248cd531e028b6e48503b8a3b93d842b7e5cb7,group31), (0x3800303800a026d8b8f80009000000197339ae0c722fb06b5b61240011a005f6902053622f578ce2,group32), (0x2805800f0000000003002c0b51c0b0000182e0044000600f00000d800800000003cf0010006000,group33), (0x6000e034003000000cb000140600068000c82200000006c0068000d8380040005000af0000980a0,group34), (0x988004000000000080131739d48000003203000700400a88010000020000100000580b001201001b,group35), (0x58877310fb00183d9dcaed580a81e053240203c0,group36), (0x5b8aca1331063bb9b831e6fc0b80a0d000000000002200001ed8f6f080000000000080003072d40b,group37), (0xaa9104abb9034000001307871bb02209fc0c20903a1eb7f0af804972c8fe7ebcc4d3d60509be4916,group38), (0x3b2200075092b800f0e2e6175ce8d3066c0d000df6d196ab19d57bbe7aeb420006a68bc3aed80060,group39), (0x1f345a009315a20660b1e4049699cac8a9ef002e78099386837dd3647187ef13de3b53ea626ee41e,group40), (0x7ac6893e46a4fa61c9ef5973865590a0f90e7610596c7018467cc8debd1ceb9caf633ec4e2d7b7de,group41), (0xc6f0cd0106d40ec6e003f75c3a60d3daa5c9d03a5caac8d7a86703e54b667dc85158f382e7766b73,group42), (0x255777b0f3a491eec23d909c3bcaeb8da8b9c66400000002000161c0014da9572a90007001120058,group43), (0x5ce2359c335794b2186537b39e0160151d94728a72e1920fb85af477122779cf49413567706a2368,group44), (0xbbb3e3a7d7d45b607615dc8247230de1fcf804037d1175d38692ced7b7afb21f4dab87ae3676e778,group45), (0x9c85acd02ab418588911db5b2a7397a2248741511a357000b85db5055e83dd64f1945e43f2d85d2d,group46), (0x73de78d978e01a08381102583e38fc72efc36542a193c14d8c9f2aff6dd7605fcef1a16ba6a9af4c,group47), (0x24b2c46efbd168e9086dbec7439f10f4d7d07c41d6077a5bd7d74297ab23f1a0,group48), (0x2848d00000000000000000000000000000000000000000000000000000000000000000,group57), (0x58000a8300004c001655a417d8902e50010001e90006002a8005c772b0ead8000000000000000000,group58), (0x43020a80aa3b90004db2df34e30397d5f06d075b5bab4001c139a3769c006000000000000c000000,group59), (0x40040880200100080000001019ba5993f1e5e663c001ee44fa5dec924b0006c0007800e001300280,group60), (0x801800088040a83c8008260440006400b800200197981e038012000800540005c1c0028050000,group61), (0xd82a0000008e5c0004000640905c0700c18024110641a0687e7181a02400a80030001ca37400801e,group62), (0x1000128c1121a000c078140a02204753c3800b002c0aa06538013001402f800000000640500120,group63), (0x1e6487c9c619fab84f06000000000070040000000001402660000ac0000001800422649f74307000,group64), (0xe03602020000000000006835401c0000100000000038018360c3420040062a40200000ab185ea24e,group65), (0x8200d8001044180444000a1d53ab20001d05c1c5e77eba40b3998fa00cde4140d024026800,group66), (0xb0000003600041103c004836000000c000c024120440203c000000100020103c000000046a000000,group67), (0xca09723f86b01ca048064aec0901b9000006822074ded21dcd29a20ea8440dba7998a00036000080,group68), (0x640000380000000581300fc0e82f80641d034000000000000002400140f05c05000000000006000,group69), (0xdc240000000001a038140300000000000040000000060e8200a00000000000000001e0b80c0a0360,group70), (0x380d0134fd8409000607acf32001a002008a0000140060060a82a0580e0a0180182a000002a8dc3,group71), (0x4cb000000b00280d00800341105c080740d0080b07720038200000900120037a9c93d1e800a03410,group72), (0x180000300099c000c1e0400082914b1d8029b04702656a565f58a0d808c2d00604001a000000ebe,group73), (0xa034007011c01200240a01b9ead20093a7100c00e80140640a00380c4c00b03a0700160181e0001d,group74), (0x78019c9c002ecbe0fa65002206a0acb0240f01b500018024130680000260780460701304002,group75), (0x4800000000003a000000000180140000000000000802700000000000740e00000000000000000000,group76), (0x7417061c00000000000000002807e07004880000000000280c00000000000000000000000804409,group77), (0x400e0000000000000000079fc1b89df37567bf4313a99f2d47603800000000000000009000000000,group78), (0x5b0152c003a0e81400000000000002c0000000000d05a80,group79), (0x180000000000000000000260483c000000000000000000000000000000400180902e05000000000,group80), (0x581105400000000000080c0000000d80a04001200000003538466000000002e00480b,group81), (0x3c8306f3780a02810000000000000000001018024000000000000000000581004c0000000,group82), (0x3a0c818000000000000000000000350130681900000002e00000000000000000000000000,group83), (0x101000c0000000000000000000000f7012050080000000000000000000000000,group84), (0xd802030000000000000000000883000940000000,group85), (0x260200e000380000000000000000000000000000000683a04000000000000000000000000,group91), (0x241a078000000000000000000000d05814000000000000000,group92), (0x583a00000080180000000000000000000000000000000000000000000000002e0000000010010000,group93), (0x780d07800580e0582a03830000000000000000000000002ab077dc57bb0e70a09800070140b0000,group94), (0x360d48b401c000780e01c0404c0d05406078060780906d8110000d82001800007000e806e,group95), (0x240070060f013e04d4393f3c0440702c1401c02024020440b8b9840a40e01000000000000000000,group96), (0x40320f74040781300c00a01c00001c00017073dbdc5ba6efa0040020281704808150080601101c13,group97), (0x70001004000000000000000004817d8060b80e0f02c000c150032010080501c0380e00681400000,group98), (0xa4a0a40240a81bd0026b018800000d04402f0280000000000003c0e03c1a05004700100180f04005,group99), (0x781bd2a5471881503c1905b80f2b60014050000006c071820b1648ae4f002b417038006020000002,group100), (0x440d00000000000000000000d01800540e000000000000000015e7c0ca23034f7179ac7157cc6a0,group101), (0x3010068000b038b055ce180000180004413002f0780000000000140c0000a80000034000000c81e0,group102), (0x28000003f73b53bc066f6e5c7ad2c05d65b4687668fc32d7b000c15c0000000,group103), (0x580f39dca6000002481188320a141b91d14e02000000200ed100000b814018320800e00000002433,group104), (0x30c0000140500e088060682e0421a2000000380206c0506e604008035f41b8000001403014090320,group105), (0x401a06b4a03d5c2f3c1d701ed0001900100b8100202e0c83c0ad8f30000088080501409010058229,group106), (0x1d807220,group107), (0x100000381902935000000000b01813caec0000000740b04238480000000000000000000000000000,group109), (0x42811b01c73c800000c05814fe800000320e006994c000006098020090000026f06c1019c784255c,group110), (0x680c00000bb13aebae336000003b7180f10b00000363d87617000000640b05593ab0000001b03145,group111), (0x38000000000500f00000001000000000200d02e00000098000703c00000060280b02c00000060220,group112), (0x3001014000000e01c1206c000001b000000000000000000130200a000000741306c150000005800,group113), (0x2c0d000000001d00000003a0600007000000000d03208016000000000000000f0401504c000000d,group114), (0x6006024000000d05c0e02c000001c0381807000000004802006c050000000280000009000000008,group115), (0x20180000000260e002000000001e000000a8180a02200000005c0604818000000080c0440a00011,group116), (0x900000034000000000405808000000382406826000000e8140a812000000183800780c000000441d,group117), (0xd0000e0200e004170000e024100540b00000068120180e000000280604008000000040400140,group118), (0x360680002828090180d00000000000000000000000905c08008000501b07807,group119), (0x10000000000001024000000000000400300000000000441a000000000000000000000100a,group120), (0x320000000000000000000000000000000000000000000000000000000000000000000000000000,group124), (0x36000000000000000000000000000000000000000000000000000,group125), (0x40000e8000000000001000000000000000b000190000000000000000000000000003c000000,group126), (0x3c000004001c0002000034000000000007000190000c00004000070001e00000000003000000000,group127), (0x817ab8b00000000c3ccc88000710ef845fa4f00cbdca1e7416001207010078200f58000340003000,group128), (0xd400c12a88814d89d1f6aa800000a23ecf07a668eb6d7dc4e6f59da89cad28b3b2c560ea51820499,group129), (0x6a43ed6e55e123d12a9c00ae04b299d9d5051a5b51d24b562f6f689e054784795ee88557ad72c5b2,group130), (0x29b857c99c80b76857baea1041ed5bd20e44e2b8a1cbd5df6a2e169ae57af728ce10e07cad88c514,group131), (0xf0e7e5000c86f6d7aaace4dd794cc6c37c53e8b0e608ac15113e45e9c2697f1e23dfd1261dea5c79,group132), (0x81d9700016a8013e0f8002ac7dbba98d5568777eeafa35c800d000003b307e629,group133)] (Packet.join (Packet.add 11 q6992 (Packet.add 20 q6993 (Packet.add 8 q6991 (Packet.add 13 q6989 (Packet.add 6 q6985 (Packet.add 17 q6987 (Packet.add 20 q6984 (Packet.add 9 q6982 (Packet.add 21 q6979 (Packet.add 6 q6975 (Packet.add 20 q6971 (Packet.add 21 q6974 (Packet.add 24 p1608 (Packet.add 27 p1609 (Packet.add 24 p1610 (Packet.add 25 p1611 (partial_zero s))))))))))))))))) (Packet.add 1 p1612 (Packet.add 17 p1613 (Packet.add 3 p1615 (Packet.add 28 p1616 (partial_zero s)))))) (by decide +kernel)
lemma q6994 : Good s t6994 := Bundle.recover ready fiveMask_ok wiredM72R24S0 0 (by decide) t6994 p832 (by decide +kernel) (by decide +kernel)
lemma q6995 : Good s t6995 := Bundle.recover ready fiveMask_ok wiredM72R28S0 0 (by decide) t6995 p121 (by decide +kernel) (by decide +kernel)
lemma q6996 : Good s t6996 := shift hs t6996 38482906972193 0x62c0074e50003000ffa0057d7000e00135900583a00190012e500585e0013004c630031a5001a0051c2003202001a0051c700320400150056e8003333001a0056bf0032ea00010056a00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q6997 : Good s t6997 := shift hs t6997 38482906972224 0x7600074e500030012620057d7000e00169000583a001900135900585e001300511b0031a5001a005649003202001a0051c20032040015005b01003333001a0056e80032ea00010056bf0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q6998 : Good s t6998 := shift hs t6998 38482906973216 0x5e80074e5000300109c0057d7000e00142800583a00190010ff00585e001300526c0031a5001a0051fd003202001a004d8b0032040015005700003333001a00525c0032ea00010052610033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q6999 : Good s t6999 := shift hs t6999 38482907004960 0x5760074e500030013890057d7000e00126200583a0019000ffa00585e0013004cf20031a5001a0056db003202001a0052d30032040015005649003333001a0051c20032ea00010051c70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7000 : Good s t7000 := shift hs t7000 38482908020768 0x60e0074e5000300106f0057d7000e00138e00583a001900112700585e001300534f0031a5001a005111003202001a004c52003204001500561e003333001a0051730032ea00010051660033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p1618 : Good s v1618 := Short.verify (d:=stride) hs stream_ok v1618 [(0x3f803800000000000000000000000,group15), (0x1400048000000000100000800000000000000000000000000000000000000000000000000000000,group16), (0xc5de7d7b6ea7299a1e7009d7a792c7bdfd3d4695040a5a624ad268d780007f800003800000000060,group17), (0x4400f000c002a00202003200a3000001faa30805856ab1c197050d01214874643444b6e89951122,group18), (0x400d800007800000000000000000000000000003c003800a003a007883001c200020,group19), (0x3a006c00000000000050004e2582e5480c0962f1a83f281edf91e05cce66c1a831d46efc0,group20), (0x7000001c00000700000d0003248a004c00000000640000080000000600000000000000000050000,group21), (0x3800029a000200000930022000008000e002c0000000,group22), (0xd4a6ea224d06a8c7a03c255f2a0f21c294b23899757c000000000000000000000000000000000000,group27), (0x93b6e14b403d5a2d8c400000000000000000000000000000000000000000003a00000507b3540ee5,group28), (0xfe3675b407477c9f5e4cf1e69a3df3daba7c5ef39e1f038301a09f638b8590,group29), (0x8e42edf8573960223e635d1eff7b35c27b70fad27aad0874c1000000000000000000000000000000,group31), (0x3472af40000400000058caf6d6bb4c5483754a543800040004538695cd92da868527,group32), (0x2430000000000,group33), (0xe9afe432c5c1d2000000000000000000000000000000000000000000000000000000000000000000,group44), (0xd52c2b25b6ed1a90bdfd339300ef1920555a3df6af5f0bf6fc5fb02f5eeae518df2b90779814a251,group45), (0xa1d4c2637189b309a10126e087b7b064d9c2b13b767788ecf5f088219db5bbe12591dcbf53433806,group46), (0x44c8648f49b34cf4434eb67285c9c9ad5645d8b0e6d905a1bc946af5a59d370161d887d27772f407,group47), (0x27ca0b79a57474de56906768caa8476b80b7f2657428a833a01,group48), (0x45a0000000000000000000000000000000000000000000000000000000000000000000,group57), (0x450b7999d94d803ade3c000000000000000000000000000000000000000000800000000000000000,group64), (0x200000000000000000000000000000000000007f11707774,group65), (0x3c0000000000000000000000000000000000000b6edd1b39230903aebd7b90109a4000000000000,group68), (0x2c00000000000000000000000000000000010000000000000000000000000014000000000000000,group69), (0x48000000000000000000000000000800000000000000000000000098000,group70), (0x7400000000000000000d0000b00000000000000,group71), (0x320000000000000000000000000000000000000000000000000000000000000,group72), (0x2c000000000000000000000000000000000000000000000000000000000,group73), (0x2e000000000000000000000000000000000008000000000000000000000001400000,group74), (0x180000000000000,group75), (0x440000000000000000000000000000000700000000000000000000,group76), (0x10000000000000000000001814a03414b80000000000000500000000000000000000000000800,group77), (0xd0000000000000000000000000000000000000000000000000002600000000000000005000000000,group78), (0x2400000000000003c0000000000000000,group79), (0x2400000000000000000000000006000000000000000000000000000000000000001200000000000,group80), (0x64000000000000f68000000000000c000000000001c60e2c0000000000000000,group81), (0xc80000000000000000000000006800000000000000000000000500000000,group82), (0x300000000000000000000000000006c0000000000000000000000000000000000000,group83), (0x70000000000000000000000000000050000000000000000000000000000,group84), (0x28000000000000000000000008580000000,group85), (0x32000000000000000000000000000000000000000002800000000000000000000000,group91), (0x1000000000000000000000000001b000000000000000,group92), (0x500000000000000,group94), (0x1800000000000000000000000000000000000000000000000000000000000000,group95), (0x80000000000000000000000000006c000000000000000000000000000,group97), (0x2e0000000000000000000000000000000000000000f000000000000000000000000000000,group98), (0x2000000000000001c00000000000000000000000000000000000000000,group99), (0x43e371e324380000000000000000000001100000000000000000000000000000000000002c000000,group100), (0xd00000000000000000000000000001b00000000000000004c43c720057af653f8088407e8135,group101), (0xb83806000000000000d48800000c000000000012580000000000000f000000000001400000000000,group102), (0xe000000000000000000000000000000000000000000000000000c780000000,group103), (0x1ef00000000000000000000000000000000000002540000000000000000000000000002fb,group104), (0xc240000000000000000000000000e800000000000000000000000000000d78000000000000000000,group105), (0x150000000000000000000000000001ab0000000000000000000000000,group106), (0x400000000000000b80000000000000002a0000000000000000280000000000000000000000000000,group109), (0x640000000000000600000000000000700000000000000700000000000000000000000,group110), (0xa0000000000000000b00000000000000580000000000000880000000000000018000000000000,group111), (0x1300000000000000000000000000000000000000800000000000002c00000000000,group112), (0x140000000000000640000000000000000000000000000000a00000000000001d0000000000,group113), (0x10000000000000000500000000000000000c0000000000000000000000540000000,group114), (0x3000000000000001800000000000005c0000000000000001b0000000000000005000000000,group115), (0x500000000000000000000000a000000000000012000000000000001200000000000000700000,group116), (0x58000000000000000000001c00000000000001c00000000000002600000000000000180000000000,group117), (0x1000000000000001800000000000000700000000000001600000000000001e000000000000000,group118), (0xe80000000000000000000000000000008000000000000,group119)] (Packet.add 19 q6994 (Packet.add 12 q6995 (Packet.add 29 q6996 (Packet.add 28 q6997 (Packet.add 9 q6998 (Packet.add 16 q6999 (Packet.add 15 q7000 (partial_zero s)))))))) (by decide +kernel)
lemma q7001 : Good s t7001 := Bundle.recover ready fiveMask_ok wiredM72R24S0 5 (by decide) t7001 p825 (by decide +kernel) (by decide +kernel)
lemma q7002 : Good s t7002 := Bundle.recover ready fiveMask_ok wiredM72R28S0 5 (by decide) t7002 p120 (by decide +kernel) (by decide +kernel)
lemma p1619 : Good s v1619 := Short.verify (d:=stride) hs stream_ok v1619 [(0x12c08800000000000000000000000,group15), (0x640006c0002c00001a0003000000000000000000000000000000000000000000000000000000000,group16), (0x29a06c8326b23b5328702b4260759ba9678254c3119b214d488f8caf0000c38000034000000002a0,group17), (0x30003800400180042c00660b848000020f39ab69d375891119b16c134b993ea558eb0f435d64f17,group18), (0x1c0020000004000000000000000000000000000054006000e00280058810012400040,group19), (0x3c0050000000000000b800ccb7698270862543b43577b06cb4dbca1ba84a913125fdac3c0,group20), (0x6400001200000f00000b801bb8020020000000002c00001a0000000500000000000000000070000,group21), (0x7000010e0002e00000a001a000002001800780000000,group22), (0x5d38590716b4c7b9556d41e17999c7ada17baa0ee9c6000000000000000000000000000000000000,group27), (0x72263d6a0e2b68db8da00000000000000000000000000000000000000000003800000652e1c5c9c6,group28), (0x1aead24c21ae8df703938e5a2d27179229c30e6ad00047a0ea648d35c40f9bd,group29), (0xe25ccb4202aea4f218d72ae287b74b50d5a469274581ef1ad7000000000000000000000000000000,group31), (0x27a9554d0006000000511139905cb8e5b9d411c1ca00440006a6d4540e044c36718f,group32), (0x1af0000000000,group33), (0x43a4448b05b4c4000000000000000000000000000000000000000000000000000000000000000000,group44), (0x2b5114e46ee231ba1e447416b4a5edd0dfc4e896c4ee86976e942e83957a5be46c5cb9764fc6ba46,group45), (0xa978e99a56dd8f08aa6dca537da58e3cc53ec06292f81de8f0cb53a57ae60425a9e914ab182db8d8,group46), (0xd24c6a9d8e2b15487b0bce599f702a43ac0ab43de804f91f939224f2c165996cc916bbf7a0e28cfe,group47), (0x129f42a1b011da7d69412a044861d228b5f17c10edce6aacea9d,group48), (0x4004000000000000000000000000000000000000000000000000000000000000000000,group57), (0x14213be08e7930d1825b000000000000000000000000000000000000000001800000000000000000,group64), (0x2e0000000000000000000000000000000000005a81692814,group65), (0x4cc00000000000000000000000000000000000007c9b861a27cc3650817701ebdf4c000000000000,group68), (0x80000000000000000000000000000000000800000000000000000000000001d000000000000000,group69), (0x2c000000000000000000000000000500000000000000000000000030000,group70), (0x480000000000000000020000c80000000000000,group71), (0xa0000000000000000000000000000000000000000000000000000000000000,group72), (0x18000000000000000000000000000000000000000000000000000000000,group73), (0x26000000000000000000000000000000000018000000000000000000000001100000,group74), (0x380000000000000,group75), (0x640000000000000000000000000000001200000000000000000000,group76), (0x1400000000000000000000c02050081e980000000000000080000000000000000000000005800,group77), (0x90000000000000000000000000000000000000000000000000000000000000000000000000000000,group78), (0x220000000000000040000000000000000,group79), (0x780000000000000000000000001c000000000000000000000000000000000000002800000000000,group80), (0x30000000000000ce4000000000000c000000000003421ad80000000000000000,group81), (0xa000000000000000000000000014000000000000000000000005c0000000,group82), (0x4000000000000000000000000000780000000000000000000000000000000000000,group83), (0x8000000000000000000000000000018000000000000000000000000000,group84), (0x9000000000000000000000000a880000000,group85), (0x2e00000000000000000000000000000000000000000d800000000000000000000000,group91), (0x28000000000000000000000000005000000000000000,group92), (0xb00000000000000,group94), (0x6000000000000000000000000000000000000000000000000000000000000000,group95), (0x1800000000000000000000000000078000000000000000000000000000,group97), (0x2e00000000000000000000000000000000000000013000000000000000000000001300000,group98), (0x35e00000000000001600000000000000000000000000000000000000000,group99), (0x1cc880a58b080000000000000000000000d000000000000000000000000000000000000004000000,group100), (0x700000000000000000000000000001d00000000000000003b519bdbe8096cbef665f1b3e6db6,group101), (0x80a0300000000000017680000640000000000078000000000000006800000000003c00000000000,group102), (0x220000000000000000000000000000000000000000000000000009680000000,group103), (0x1290000000000000000000000000000000000000050000000000000000000000000000325,group104), (0x2b4000000000000000000000000349000000000000000000000000000008e8000000000000000000,group105), (0x660000000000000000000000000000800000000000000000000000000,group106), (0xf00000000000000c0000000000000000140000000000000000e80000000000000000000000000000,group109), (0xc0000000000000080000000000000180000000000000080000000000000000000000,group110), (0x18000000000000000000000000000000020000000000000090000000000000004c000000000000,group111), (0x300000000000000000000003a00000000000000800000000000002800000000000,group112), (0x30000000000000074000000000000000000000000000000180000000000000030000000000,group113), (0x4000000000000000900000000000000003a0000000000000000000000100000000,group114), (0x600000000000000200000000000000440000000000000000f0000000000000000800000000,group115), (0x1600000000000000000000001e000000000000030000000000000000f00000000000001600000,group116), (0x90000000000000000000002400000000000002e000000000000020000000000000000f0000000000,group117), (0xf00000000000000b00000000000000400000000000000700000000000000f000000000000000,group118), (0x300000000000000000000000000000058000000000000,group119)] (Packet.add 6 q7001 (Packet.add 25 q7002 (Packet.add 14 q6995 (Packet.add 16 q6996 (Packet.add 9 q6997 (Packet.add 28 q6998 (Packet.add 9 q6999 (Packet.add 20 q7000 (Packet.add 16 p1618 (partial_zero s)))))))))) (by decide +kernel)
lemma q7003 : Good s t7003 := Bundle.recover ready fiveMask_ok wiredM72R24S0 10 (by decide) t7003 p1591 (by decide +kernel) (by decide +kernel)
lemma q7004 : Good s t7004 := Bundle.recover ready fiveMask_ok wiredM72R28S0 10 (by decide) t7004 p1153 (by decide +kernel) (by decide +kernel)
lemma q7005 : Good s t7005 := Bundle.recover ready fiveMask_ok wiredM72R28S0 15 (by decide) t7005 p530 (by decide +kernel) (by decide +kernel)
lemma q7006 : Good s t7006 := Bundle.recover ready fiveMask_ok wiredM72R28S0 20 (by decide) t7006 p1154 (by decide +kernel) (by decide +kernel)
lemma q7007 : Good s t7007 := Bundle.recover ready fiveMask_ok wiredM72R28S0 25 (by decide) t7007 p1155 (by decide +kernel) (by decide +kernel)
lemma q7008 : Good s t7008 := Bundle.recover ready fiveMask_ok wiredM72R28S0 30 (by decide) t7008 p1156 (by decide +kernel) (by decide +kernel)
lemma q7009 : Good s t7009 := shift hs t7009 36318279106560 0x3210074e50003000def0057d7000e000f7800583a001900101400585e001300565b0031a5001a00518f003202001a0051b20032040015005671003333001a0052470032ea000100568f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7010 : Good s t7010 := Bundle.recover ready fiveMask_ok wiredM72R28S0 35 (by decide) t7010 p531 (by decide +kernel) (by decide +kernel)
lemma q7011 : Good s t7011 := Bundle.recover ready fiveMask_ok wiredM72R28S0 40 (by decide) t7011 p532 (by decide +kernel) (by decide +kernel)
lemma q7012 : Good s t7012 := Bundle.recover ready fiveMask_ok wiredM72R28S0 45 (by decide) t7012 p533 (by decide +kernel) (by decide +kernel)
lemma q7013 : Good s t7013 := Bundle.recover ready fiveMask_ok wiredM72R28S0 50 (by decide) t7013 p534 (by decide +kernel) (by decide +kernel)
lemma q7014 : Good s t7014 := Bundle.recover ready fiveMask_ok wiredM72R28S0 55 (by decide) t7014 p1157 (by decide +kernel) (by decide +kernel)
lemma q7015 : Good s t7015 := Bundle.recover ready fiveMask_ok wiredM72R28S1 0 (by decide) t7015 p535 (by decide +kernel) (by decide +kernel)
lemma q7016 : Good s t7016 := Bundle.recover ready fiveMask_ok wiredM72R28S1 5 (by decide) t7016 p536 (by decide +kernel) (by decide +kernel)
lemma q7017 : Good s t7017 := Bundle.recover ready fiveMask_ok wiredM72R28S1 10 (by decide) t7017 p1158 (by decide +kernel) (by decide +kernel)
lemma q7018 : Good s t7018 := Bundle.recover ready fiveMask_ok wiredM72R28S1 15 (by decide) t7018 p1165 (by decide +kernel) (by decide +kernel)
lemma q7019 : Good s t7019 := Bundle.recover ready fiveMask_ok wiredM72R28S1 20 (by decide) t7019 p537 (by decide +kernel) (by decide +kernel)
noncomputable def cells134 : List ℕ := [rawCell8576, rawCell8577, rawCell8578, rawCell8579, rawCell8580, rawCell8581, rawCell8582, rawCell8583, rawCell8584, rawCell8585, rawCell8586, rawCell8587, rawCell8588, rawCell8589, rawCell8590, rawCell8591, rawCell8592, rawCell8593, rawCell8594, rawCell8595, rawCell8596, rawCell8597, rawCell8598, rawCell8599, rawCell8600, rawCell8601, rawCell8602, rawCell8603, rawCell8604, rawCell8605, rawCell8606, rawCell8607, rawCell8608, rawCell8609, rawCell8610, rawCell8611, rawCell8612, rawCell8613, rawCell8614, rawCell8615, rawCell8616, rawCell8617, rawCell8618, rawCell8619, rawCell8620, rawCell8621, rawCell8622, rawCell8623, rawCell8624, rawCell8625, rawCell8626, rawCell8627, rawCell8628, rawCell8629, rawCell8630, rawCell8631, rawCell8632, rawCell8633, rawCell8634, rawCell8635, rawCell8636, rawCell8637, rawCell8638, rawCell8639]
noncomputable def group134 : Short.Bucket s stream stride := ⟨cells134,by decide +kernel,directPush (x:=rawCell8576) (by decide +kernel) q6970 (directPush (x:=rawCell8577) (by decide +kernel) q6971 (directPush (x:=rawCell8578) (by decide +kernel) p1606 (directPush (x:=rawCell8579) (by decide +kernel) q6972 (directPush (x:=rawCell8580) (by decide +kernel) q6973 (directPush (x:=rawCell8581) (by decide +kernel) q6974 (directPush (x:=rawCell8582) (by decide +kernel) p1607 (directPush (x:=rawCell8583) (by decide +kernel) q6975 (directPush (x:=rawCell8584) (by decide +kernel) p1608 (directPush (x:=rawCell8585) (by decide +kernel) q6976 (directPush (x:=rawCell8586) (by decide +kernel) q6977 (directPush (x:=rawCell8587) (by decide +kernel) p1609 (directPush (x:=rawCell8588) (by decide +kernel) q6978 (directPush (x:=rawCell8589) (by decide +kernel) q6979 (directPush (x:=rawCell8590) (by decide +kernel) p1610 (directPush (x:=rawCell8591) (by decide +kernel) q6980 (directPush (x:=rawCell8592) (by decide +kernel) p1611 (directPush (x:=rawCell8593) (by decide +kernel) q6981 (directPush (x:=rawCell8594) (by decide +kernel) q6982 (directPush (x:=rawCell8595) (by decide +kernel) p1612 (directPush (x:=rawCell8596) (by decide +kernel) q6983 (directPush (x:=rawCell8597) (by decide +kernel) q6984 (directPush (x:=rawCell8598) (by decide +kernel) p1613 (directPush (x:=rawCell8599) (by decide +kernel) q6985 (directPush (x:=rawCell8600) (by decide +kernel) q6986 (directPush (x:=rawCell8601) (by decide +kernel) q6987 (directPush (x:=rawCell8602) (by decide +kernel) p1614 (directPush (x:=rawCell8603) (by decide +kernel) q6988 (directPush (x:=rawCell8604) (by decide +kernel) q6989 (directPush (x:=rawCell8605) (by decide +kernel) p1615 (directPush (x:=rawCell8606) (by decide +kernel) q6990 (directPush (x:=rawCell8607) (by decide +kernel) q6991 (directPush (x:=rawCell8608) (by decide +kernel) p1616 (directPush (x:=rawCell8609) (by decide +kernel) q6992 (directPush (x:=rawCell8610) (by decide +kernel) q6993 (directPush (x:=rawCell8611) (by decide +kernel) p1617 (directPush (x:=rawCell8612) (by decide +kernel) q6994 (directPush (x:=rawCell8613) (by decide +kernel) q6995 (directPush (x:=rawCell8614) (by decide +kernel) q6996 (directPush (x:=rawCell8615) (by decide +kernel) q6997 (directPush (x:=rawCell8616) (by decide +kernel) q6998 (directPush (x:=rawCell8617) (by decide +kernel) q6999 (directPush (x:=rawCell8618) (by decide +kernel) q7000 (directPush (x:=rawCell8619) (by decide +kernel) p1618 (directPush (x:=rawCell8620) (by decide +kernel) q7001 (directPush (x:=rawCell8621) (by decide +kernel) q7002 (directPush (x:=rawCell8622) (by decide +kernel) p1619 (directPush (x:=rawCell8623) (by decide +kernel) q7003 (directPush (x:=rawCell8624) (by decide +kernel) q7004 (directPush (x:=rawCell8625) (by decide +kernel) q7005 (directPush (x:=rawCell8626) (by decide +kernel) q7006 (directPush (x:=rawCell8627) (by decide +kernel) q7007 (directPush (x:=rawCell8628) (by decide +kernel) q7008 (directPush (x:=rawCell8629) (by decide +kernel) q7009 (directPush (x:=rawCell8630) (by decide +kernel) q7010 (directPush (x:=rawCell8631) (by decide +kernel) q7011 (directPush (x:=rawCell8632) (by decide +kernel) q7012 (directPush (x:=rawCell8633) (by decide +kernel) q7013 (directPush (x:=rawCell8634) (by decide +kernel) q7014 (directPush (x:=rawCell8635) (by decide +kernel) q7015 (directPush (x:=rawCell8636) (by decide +kernel) q7016 (directPush (x:=rawCell8637) (by decide +kernel) q7017 (directPush (x:=rawCell8638) (by decide +kernel) q7018 (directPush (x:=rawCell8639) (by decide +kernel) q7019 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q7020 : Good s t7020 := Bundle.recover ready fiveMask_ok wiredM72R28S1 25 (by decide) t7020 p538 (by decide +kernel) (by decide +kernel)
lemma q7021 : Good s t7021 := Bundle.recover ready fiveMask_ok wiredM72R28S1 30 (by decide) t7021 p539 (by decide +kernel) (by decide +kernel)
lemma q7022 : Good s t7022 := Bundle.recover ready fiveMask_ok wiredM72R28S1 35 (by decide) t7022 p544 (by decide +kernel) (by decide +kernel)
lemma q7023 : Good s t7023 := shift hs t7023 36318310563841 0x5480074e5000300144a0057d7000e00143e00583a00190017ae00585e001300542e0031a5001a0053e7003202001a0058250032040015005812003333001a0058360032ea0001005c160033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7024 : Good s t7024 := shift hs t7024 36318310563872 0x55c0074e500030013c70057d7000e00171100583a001900143e00585e00130054250031a5001a005819003202001a0053e70032040015005be7003333001a0058120032ea00010058360033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7025 : Good s t7025 := shift hs t7025 36318310563840 0xd10074e5000800053e0057d700050005360057fa001c00055c00583a000900054800585e001200215b00323f001500241d003192000a001fb5003290000f001b7e0031f400180013c7003202000d00144a003204001a001f370032a900070014f800321e00050015000032480002001711003333001600143e0032ea000d0017ae0033b6000d0057e90016ab00180054250012d8001700542e00130d000f0058190017b800090053e70013d100130058250017f600130058590017f4001b00547d0013bb00130058370018260014005be700235e0005005812001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7026 : Good s t7026 := shift hs t7026 36318310563840 0x97a00587b001000053e0057d7000a0005360057fa001800055c00583a001700054800585e000a001bd800349f000700215b00323f00120024370031ac001d00251c0031a8000300241d00319200120023620031cd000900253c0031ba00120014c60031a600180014330031a5000d00150e0031db00190015320031f90002001fb5003290001e001b7e0031f4000f0013c7003202001600144a0032040010001f370032a900030014f800321e000d0015000032480018001711003333000800143e0032ea000d0017ae0033b6001d0057e90016ab00060053e900127c00030053e40012fc00060054250012d8001200542e00130d0017005805001a5b00090054130015e2001b0057ee001a8900020053e70013d100020058250017f6000b0058590017f4000100547d0013bb0003005837001826000b005be700235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7027 : Good s t7027 := shift hs t7027 36318310564864 0x5360074e50003001b7e0057d7000e0014f800583a001900150000585e001300593a0031a5001a005579003202001a0055bb0032040015005859003333001a00547d0032ea00010058370033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7028 : Good s t7028 := shift hs t7028 36318310563840 0xd10074e500020005570057e4001c00053e0057d700040005360057fa001b00055c00583a001600054800585e000d001bd800349f001500215b00323f000a0024370031ac000a00241d00319200150014c60031a6001800150e0031db00050015320031f90002001fb50032900013001b7e0031f400090013c7003202001800144a0032040011001f370032a900140014f800321e0002001500003248000c001711003333000600143e0032ea000b0017ae0033b6000b0057e90016ab000700593a0016fc0018005805001a5b001b0054130015e200130057ee001a89001400557900139a00180055bb00139700110058190017b8000e0053e70013d1000b0058250017f6000b0058590017f4001c00547d0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7029 : Good s t7029 := Bundle.recover ready fiveMask_ok wiredM72R28S1 40 (by decide) t7029 p1166 (by decide +kernel) (by decide +kernel)
lemma q7030 : Good s t7030 := Bundle.recover ready fiveMask_ok wiredM72R28S1 45 (by decide) t7030 p1167 (by decide +kernel) (by decide +kernel)
lemma q7031 : Good s t7031 := Bundle.recover ready fiveMask_ok wiredM72R28S1 50 (by decide) t7031 p1168 (by decide +kernel) (by decide +kernel)
lemma q7032 : Good s t7032 := shift hs t7032 36318310596608 0x53e0074e50003001fb50057d7000e0013c700583a001900144a00585e00130055840031a5001a005902003202001a00595f0032040015005819003333001a0053e70032ea00010058250033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7033 : Good s t7033 := Bundle.recover ready fiveMask_ok wiredM72R28S1 55 (by decide) t7033 p1169 (by decide +kernel) (by decide +kernel)
lemma q7034 : Good s t7034 := Bundle.recover ready fiveMask_ok wiredM72R28S2 0 (by decide) t7034 p1176 (by decide +kernel) (by decide +kernel)
lemma q7035 : Good s t7035 := Bundle.recover ready fiveMask_ok wiredM72R28S2 5 (by decide) t7035 p1177 (by decide +kernel) (by decide +kernel)
lemma q7036 : Good s t7036 := Bundle.recover ready fiveMask_ok wiredM72R28S2 10 (by decide) t7036 p1178 (by decide +kernel) (by decide +kernel)
lemma q7037 : Good s t7037 := Bundle.recover ready fiveMask_ok wiredM72R28S2 15 (by decide) t7037 p1179 (by decide +kernel) (by decide +kernel)
lemma q7038 : Good s t7038 := Bundle.recover ready fiveMask_ok wiredM72R28S2 20 (by decide) t7038 p1180 (by decide +kernel) (by decide +kernel)
lemma q7039 : Good s t7039 := shift hs t7039 36318311612416 0x5570074e500030014c60057d7000e00150e00583a001900153200585e00130057f30031a5001a0053e9003202001a0053e40032040015005805003333001a0054130032ea00010057ee0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7040 : Good s t7040 := Bundle.recover ready fiveMask_ok wiredM72R28S2 25 (by decide) t7040 p1187 (by decide +kernel) (by decide +kernel)
lemma q7041 : Good s t7041 := Bundle.recover ready fiveMask_ok wiredM72R28S2 30 (by decide) t7041 p1188 (by decide +kernel) (by decide +kernel)
lemma q7042 : Good s t7042 := Bundle.recover ready fiveMask_ok wiredM72R28S2 35 (by decide) t7042 p1189 (by decide +kernel) (by decide +kernel)
lemma q7043 : Good s t7043 := Bundle.recover ready fiveMask_ok wiredM72R28S2 40 (by decide) t7043 p1190 (by decide +kernel) (by decide +kernel)
lemma q7044 : Good s t7044 := Bundle.recover ready fiveMask_ok wiredM72R28S2 45 (by decide) t7044 p1191 (by decide +kernel) (by decide +kernel)
lemma q7045 : Good s t7045 := Bundle.recover ready fiveMask_ok wiredM72R28S2 50 (by decide) t7045 p1198 (by decide +kernel) (by decide +kernel)
lemma q7046 : Good s t7046 := Bundle.recover ready fiveMask_ok wiredM72R28S2 55 (by decide) t7046 p1199 (by decide +kernel) (by decide +kernel)
lemma q7047 : Good s t7047 := Bundle.recover ready fiveMask_ok wiredM72R28S3 0 (by decide) t7047 p1201 (by decide +kernel) (by decide +kernel)
lemma q7048 : Good s t7048 := Bundle.recover ready fiveMask_ok wiredM72R28S3 5 (by decide) t7048 p1202 (by decide +kernel) (by decide +kernel)
lemma q7049 : Good s t7049 := Bundle.recover ready fiveMask_ok wiredM72R28S3 10 (by decide) t7049 p1209 (by decide +kernel) (by decide +kernel)
lemma q7050 : Good s t7050 := Bundle.recover ready fiveMask_ok wiredM72R28S3 15 (by decide) t7050 p1210 (by decide +kernel) (by decide +kernel)
lemma q7051 : Good s t7051 := Bundle.recover ready fiveMask_ok wiredM72R28S3 20 (by decide) t7051 p1211 (by decide +kernel) (by decide +kernel)
lemma q7052 : Good s t7052 := Bundle.recover ready fiveMask_ok wiredM72R28S3 25 (by decide) t7052 p1212 (by decide +kernel) (by decide +kernel)
lemma q7053 : Good s t7053 := shift hs t7053 36319317196802 0x2a80074e50003000d920057d7000e000db800583a0019000ff800585e001300507e0031a5001a00509a003202001a0055240032040015005552003333001a00554d0032ea00010059ac0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7054 : Good s t7054 := shift hs t7054 36319317196833 0x2250074e50003000c370057d7000e000de800583a0019000db800585e0013004bb60031a5001a00509d003202001a00509a0032040015005588003333001a0055520032ea000100554d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7055 : Good s t7055 := shift hs t7055 36319317196864 0x2bf0074e50003000d7d0057d7000e000ff500583a0019000de800585e00130050140031a5001a00552c003202001a00509d0032040015005980003333001a0055880032ea00010055520033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7056 : Good s t7056 := shift hs t7056 36319317196832 0x120074e500080001f40057d700050002010057fa001c0002bf00583a000900022500585e00120015dd00323f0015001022003192000a000da6003290000f000c430031f40018000d7d003202000d000c37003204001a0010cf0032a90007000da200321e0005000c4a0032480002000ff50033330016000de80032ea000d000db80033b6000d0050c20016ab00180050140012d80017004bb600130d000f00552c0017b8000900509d0013d1001300509a0017f600130055320017f4001b0050e40013bb00130050a5001826001400598000235e0005005588001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7057 : Good s t7057 := shift hs t7057 36319317196832 0x35300587b00100001f40057d7000a0002010057fa00180002bf00583a001700022500585e000a00123b00349f00070015dd00323f00120010180031ac001d000fd20031a8000300102200319200120012830031cd0009000fe30031ba0012000c1a0031a60018000c0c0031a5000d000d970031db0019000c4b0031f90002000da6003290001e000c430031f4000f000d7d0032020016000c3700320400100010cf0032a90003000da200321e000d000c4a0032480018000ff50033330008000de80032ea000d000db80033b6001d0050c20016ab000600507c00127c0003004b600012fc00060050140012d80012004bb600130d00170054fa001a5b00090050c50015e2001b005090001a89000200509d0013d1000200509a0017f6000b0055320017f400010050e40013bb00030050a5001826000b00598000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7058 : Good s t7058 := shift hs t7058 36319317197825 0x1fe0074e50003000c480057d7000e000c4a00583a0019000d9300585e00130051490031a5001a004bec003202001a0050eb00320400150050e4003333001a0050a50032ea00010055140033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7059 : Good s t7059 := shift hs t7059 36319317197856 0x2010074e50003000c430057d7000e000da200583a0019000c4a00585e00130050f30031a5001a0050c1003202001a004bec0032040015005532003333001a0050e40032ea00010050a50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7060 : Good s t7060 := shift hs t7060 36319317197824 0xf0074e500080001eb0057d7000500029c0057fa001c00020100583a00090001fe00585e0012001a0600323f001500191c003192000a00141a003290000f0014130031f40018000c43003202000d000c48003204001a00176e0032a900070010cf00321e00050011770032480002000da20033330016000c4a0032ea000d000d930033b6000d00501d0016ab00180050f30012d8001700514900130d000f0050c10017b80009004bec0013d100130050eb0017f600130056310017f4001b0051e10013bb0013005625001826001400553200235e00050050e4001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7061 : Good s t7061 := shift hs t7061 36319317197824 0x33000587b00100001eb0057d7000a00029c0057fa001800020100583a00170001fe00585e000a00100b00349f0007001a0600323f0012000f100031ac001d0015ce0031a8000300191c00319200120010220031cd00090010690031ba0012000c190031a60018000d490031a5000d000c0c0031db0019000c260031f9000200141a003290001e0014130031f4000f000c430032020016000c48003204001000176e0032a900030010cf00321e000d0011770032480018000da20033330008000c4a0032ea000d000d930033b6001d00501d0016ab0006004bb000127c0003004b9c0012fc00060050f30012d8001200514900130d0017005014001a5b0009004bb60015e2001b00507e001a890002004bec0013d100020050eb0017f6000b0056310017f400010051e10013bb0003005625001826000b00553200235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7062 : Good s t7062 := shift hs t7062 36319317198848 0x29c0074e500030014130057d7000e0010cf00583a001900117700585e001300565f0031a5001a00520f003202001a0052220032040015005631003333001a0051e10032ea00010056250033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7063 : Good s t7063 := shift hs t7063 36319317197824 0xf0074e500020001d40057e4001c0001eb0057d7000400029c0057fa001b00020100583a00160001fe00585e000d00100b00349f0015001a0600323f000a000f100031ac000a00191c0031920015000c190031a60018000c0c0031db0005000c260031f9000200141a00329000130014130031f40009000c430032020018000c48003204001100176e0032a900140010cf00321e0002001177003248000c000da20033330006000c4a0032ea000b000d930033b6000b00501d0016ab000700565f0016fc0018005014001a5b001b004bb60015e2001300507e001a89001400520f00139a001800522200139700110050c10017b8000e004bec0013d1000b0050eb0017f6000b0056310017f4001c0051e10013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7064 : Good s t7064 := Bundle.recover ready fiveMask_ok wiredM72R28S3 30 (by decide) t7064 p1213 (by decide +kernel) (by decide +kernel)
lemma q7065 : Good s t7065 := Bundle.recover ready fiveMask_ok wiredM72R28S3 35 (by decide) t7065 p1221 (by decide +kernel) (by decide +kernel)
lemma q7066 : Good s t7066 := Bundle.recover ready fiveMask_ok wiredM72R28S3 40 (by decide) t7066 p1220 (by decide +kernel) (by decide +kernel)
lemma q7067 : Good s t7067 := shift hs t7067 36319317229569 0x1f10074e50003000d870057d7000e000c3700583a0019000d9200585e0013004b9c0031a5001a0050ae003202001a00551c003204001500509d003333001a00509a0032ea00010055240033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7068 : Good s t7068 := shift hs t7068 36319317229600 0x1f40074e50003000da60057d7000e000d7d00583a0019000c3700585e0013004bb00031a5001a005533003202001a0050ae003204001500552c003333001a00509d0032ea000100509a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7069 : Good s t7069 := shift hs t7069 36319317229568 0xb0074e5000800029d0057d700050001eb0057fa001c0001f400583a00090001f100585e00120012ac00323f00150015ce003192000a001797003290000f00141a0031f40018000da6003202000d000d87003204001a0014130032a90007000c4300321e0005000c480032480002000d7d0033330016000c370032ea000d000d920033b6000d0055b00016ab0018004bb00012d80017004b9c00130d000f0055330017b800090050ae0013d1001300551c0017f600130050c10017f4001b004bec0013bb00130050eb001826001400552c00235e000500509d001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7070 : Good s t7070 := shift hs t7070 36319317229568 0x32400587b001000029d0057d7000a0001eb0057fa00180001f400583a00170001f100585e000a000f0800349f00070012ac00323f00120010260031ac001d0019340031a800030015ce0031920012000fd20031cd0009000fbf0031ba00120010d00031a60018000c190031a5000d000c1a0031db0019000c2e0031f90002001797003290001e00141a0031f4000f000da60032020016000d8700320400100014130032a90003000c4300321e000d000c480032480018000d7d0033330008000c370032ea000d000d920033b6001d0055b00016ab000600510000127c00030050d60012fc0006004bb00012d80012004b9c00130d001700507c001a5b0009004b600015e2001b005019001a8900020050ae0013d1000200551c0017f6000b0050c10017f40001004bec0013bb00030050eb001826000b00552c00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7071 : Good s t7071 := shift hs t7071 36319317230592 0x1eb0074e5000300141a0057d7000e000c4300583a0019000c4800585e001300517a0031a5001a005179003202001a0051a600320400150050c1003333001a004bec0032ea00010050eb0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7072 : Good s t7072 := shift hs t7072 36319317229568 0xb0074e500020001d60057e4001c00029d0057d700040001eb0057fa001b0001f400583a00160001f100585e000d000f0800349f00150012ac00323f000a0010260031ac000a0015ce00319200150010d00031a60018000c1a0031db0005000c2e0031f90002001797003290001300141a0031f40009000da60032020018000d8700320400110014130032a90014000c4300321e0002000c48003248000c000d7d0033330006000c370032ea000b000d920033b6000b0055b00016ab000700517a0016fc001800507c001a5b001b004b600015e20013005019001a89001400517900139a00180051a600139700110055330017b8000e0050ae0013d1000b00551c0017f6000b0050c10017f4001c004bec0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7073 : Good s t7073 := Bundle.recover ready fiveMask_ok wiredM72R18S0 0 (by decide) t7073 q6339 (by decide +kernel) (by decide +kernel)
lemma q7074 : Good s t7074 := Bundle.recover ready fiveMask_ok wiredM72R28S3 45 (by decide) t7074 p1222 (by decide +kernel) (by decide +kernel)
lemma q7075 : Good s t7075 := Bundle.recover ready fiveMask_ok wiredM72R28S3 50 (by decide) t7075 p1223 (by decide +kernel) (by decide +kernel)
lemma q7076 : Good s t7076 := Bundle.recover ready fiveMask_ok wiredM72R28S3 55 (by decide) t7076 p1224 (by decide +kernel) (by decide +kernel)
lemma q7077 : Good s t7077 := shift hs t7077 36319317262336 0x29d0074e500030017970057d7000e000da600583a0019000d8700585e00130051cc0031a5001a005666003202001a0056530032040015005533003333001a0050ae0032ea000100551c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7078 : Good s t7078 := Bundle.recover ready fiveMask_ok wiredM72R18S0 5 (by decide) t7078 q6342 (by decide +kernel) (by decide +kernel)
lemma q7079 : Good s t7079 := Bundle.recover ready fiveMask_ok wiredM72R18S0 10 (by decide) t7079 q6343 (by decide +kernel) (by decide +kernel)
lemma q7080 : Good s t7080 := Bundle.recover ready fiveMask_ok wiredM72R18S0 15 (by decide) t7080 q6344 (by decide +kernel) (by decide +kernel)
lemma q7081 : Good s t7081 := Bundle.recover ready fiveMask_ok wiredM72R28S4 0 (by decide) t7081 p1227 (by decide +kernel) (by decide +kernel)
lemma q7082 : Good s t7082 := Bundle.recover ready fiveMask_ok wiredM72R28S4 5 (by decide) t7082 p1228 (by decide +kernel) (by decide +kernel)
lemma q7083 : Good s t7083 := Bundle.recover ready fiveMask_ok wiredM72R28S4 10 (by decide) t7083 p547 (by decide +kernel) (by decide +kernel)
noncomputable def cells135 : List ℕ := [rawCell8640, rawCell8641, rawCell8642, rawCell8643, rawCell8644, rawCell8645, rawCell8646, rawCell8647, rawCell8648, rawCell8649, rawCell8650, rawCell8651, rawCell8652, rawCell8653, rawCell8654, rawCell8655, rawCell8656, rawCell8657, rawCell8658, rawCell8659, rawCell8660, rawCell8661, rawCell8662, rawCell8663, rawCell8664, rawCell8665, rawCell8666, rawCell8667, rawCell8668, rawCell8669, rawCell8670, rawCell8671, rawCell8672, rawCell8673, rawCell8674, rawCell8675, rawCell8676, rawCell8677, rawCell8678, rawCell8679, rawCell8680, rawCell8681, rawCell8682, rawCell8683, rawCell8684, rawCell8685, rawCell8686, rawCell8687, rawCell8688, rawCell8689, rawCell8690, rawCell8691, rawCell8692, rawCell8693, rawCell8694, rawCell8695, rawCell8696, rawCell8697, rawCell8698, rawCell8699, rawCell8700, rawCell8701, rawCell8702, rawCell8703]
noncomputable def group135 : Short.Bucket s stream stride := ⟨cells135,by decide +kernel,directPush (x:=rawCell8640) (by decide +kernel) q7020 (directPush (x:=rawCell8641) (by decide +kernel) q7021 (directPush (x:=rawCell8642) (by decide +kernel) q7022 (directPush (x:=rawCell8643) (by decide +kernel) q7023 (directPush (x:=rawCell8644) (by decide +kernel) q7024 (directPush (x:=rawCell8645) (by decide +kernel) q7025 (directPush (x:=rawCell8646) (by decide +kernel) q7026 (directPush (x:=rawCell8647) (by decide +kernel) q7027 (directPush (x:=rawCell8648) (by decide +kernel) q7028 (directPush (x:=rawCell8649) (by decide +kernel) q7029 (directPush (x:=rawCell8650) (by decide +kernel) q7030 (directPush (x:=rawCell8651) (by decide +kernel) q7031 (directPush (x:=rawCell8652) (by decide +kernel) q7032 (directPush (x:=rawCell8653) (by decide +kernel) q7033 (directPush (x:=rawCell8654) (by decide +kernel) q7034 (directPush (x:=rawCell8655) (by decide +kernel) q7035 (directPush (x:=rawCell8656) (by decide +kernel) q7036 (directPush (x:=rawCell8657) (by decide +kernel) q7037 (directPush (x:=rawCell8658) (by decide +kernel) q7038 (directPush (x:=rawCell8659) (by decide +kernel) q7039 (directPush (x:=rawCell8660) (by decide +kernel) q7040 (directPush (x:=rawCell8661) (by decide +kernel) q7041 (directPush (x:=rawCell8662) (by decide +kernel) q7042 (directPush (x:=rawCell8663) (by decide +kernel) q7043 (directPush (x:=rawCell8664) (by decide +kernel) q7044 (directPush (x:=rawCell8665) (by decide +kernel) q7045 (directPush (x:=rawCell8666) (by decide +kernel) q7046 (directPush (x:=rawCell8667) (by decide +kernel) q7047 (directPush (x:=rawCell8668) (by decide +kernel) q7048 (directPush (x:=rawCell8669) (by decide +kernel) q7049 (directPush (x:=rawCell8670) (by decide +kernel) q7050 (directPush (x:=rawCell8671) (by decide +kernel) q7051 (directPush (x:=rawCell8672) (by decide +kernel) q7052 (directPush (x:=rawCell8673) (by decide +kernel) q7053 (directPush (x:=rawCell8674) (by decide +kernel) q7054 (directPush (x:=rawCell8675) (by decide +kernel) q7055 (directPush (x:=rawCell8676) (by decide +kernel) q7056 (directPush (x:=rawCell8677) (by decide +kernel) q7057 (directPush (x:=rawCell8678) (by decide +kernel) q7058 (directPush (x:=rawCell8679) (by decide +kernel) q7059 (directPush (x:=rawCell8680) (by decide +kernel) q7060 (directPush (x:=rawCell8681) (by decide +kernel) q7061 (directPush (x:=rawCell8682) (by decide +kernel) q7062 (directPush (x:=rawCell8683) (by decide +kernel) q7063 (directPush (x:=rawCell8684) (by decide +kernel) q7064 (directPush (x:=rawCell8685) (by decide +kernel) q7065 (directPush (x:=rawCell8686) (by decide +kernel) q7066 (directPush (x:=rawCell8687) (by decide +kernel) q7067 (directPush (x:=rawCell8688) (by decide +kernel) q7068 (directPush (x:=rawCell8689) (by decide +kernel) q7069 (directPush (x:=rawCell8690) (by decide +kernel) q7070 (directPush (x:=rawCell8691) (by decide +kernel) q7071 (directPush (x:=rawCell8692) (by decide +kernel) q7072 (directPush (x:=rawCell8693) (by decide +kernel) q7073 (directPush (x:=rawCell8694) (by decide +kernel) q7074 (directPush (x:=rawCell8695) (by decide +kernel) q7075 (directPush (x:=rawCell8696) (by decide +kernel) q7076 (directPush (x:=rawCell8697) (by decide +kernel) q7077 (directPush (x:=rawCell8698) (by decide +kernel) q7078 (directPush (x:=rawCell8699) (by decide +kernel) q7079 (directPush (x:=rawCell8700) (by decide +kernel) q7080 (directPush (x:=rawCell8701) (by decide +kernel) q7081 (directPush (x:=rawCell8702) (by decide +kernel) q7082 (directPush (x:=rawCell8703) (by decide +kernel) q7083 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q7084 : Good s t7084 := Bundle.recover ready fiveMask_ok wiredM72R28S4 15 (by decide) t7084 p1230 (by decide +kernel) (by decide +kernel)
lemma q7085 : Good s t7085 := Bundle.recover ready fiveMask_ok wiredM72R28S4 20 (by decide) t7085 p1233 (by decide +kernel) (by decide +kernel)
lemma q7086 : Good s t7086 := shift hs t7086 36319318245377 0x20d0074e50003000c2e0057d7000e000c4b00583a0019000d8600585e00130051060031a5001a004b60003202001a00501900320400150050c5003333001a0050900032ea00010054e10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7087 : Good s t7087 := shift hs t7087 36319318245408 0x2110074e50003000c1a0057d7000e000d9700583a0019000c4b00585e00130050a60031a5001a00507c003202001a004b6000320400150054fa003333001a0050c50032ea00010050900033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7088 : Good s t7088 := shift hs t7088 36319318245376 0xc0074e500080001d60057d700050001d40057fa001c00021100583a000900020d00585e001200132700323f0015000f10003192000a0010d0003290000f000c190031f40018000c1a003202000d000c2e003204001a000d490032a90007000c0c00321e0005000c260032480002000d970033330016000c4b0032ea000d000d860033b6000d00550c0016ab00180050a60012d8001700510600130d000f00507c0017b80009004b600013d100130050190017f600130050140017f4001b004bb60013bb001300507e00182600140054fa00235e00050050c5001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7089 : Good s t7089 := shift hs t7089 36319318245376 0x32c00587b00100001d60057d7000a0001d40057fa001800021100583a001700020d00585e000a0010b100349f000700132700323f00120012b40031ac001d0010260031a80003000f1000319200120010180031cd00090010230031ba0012000d470031a60018000d5c0031a5000d000f070031db0019000f430031f900020010d0003290001e000c190031f4000f000c1a0032020016000c2e0032040010000d490032a90003000c0c00321e000d000c260032480018000d970033330008000c4b0032ea000d000d860033b6001d00550c0016ab00060050c200127c00030050c70012fc00060050a60012d8001200510600130d001700556a001a5b000900519f0015e2001b005595001a890002004b600013d100020050190017f6000b0050140017f40001004bb60013bb000300507e001826000b0054fa00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7090 : Good s t7090 := shift hs t7090 36319318246400 0x1d40074e50003000c190057d7000e000c0c00583a0019000c2600585e00130055100031a5001a004bb0003202001a004b9c0032040015005014003333001a004bb60032ea000100507e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7091 : Good s t7091 := shift hs t7091 36319318245376 0xc0074e500020002a40057e4001c0001d60057d700040001d40057fa001b00021100583a001600020d00585e000d0010b100349f001500132700323f000a0012b40031ac000a000f100031920015000d470031a60018000f070031db0005000f430031f900020010d00032900013000c190031f40009000c1a0032020018000c2e0032040011000d490032a90014000c0c00321e0002000c26003248000c000d970033330006000c4b0032ea000b000d860033b6000b00550c0016ab00070055100016fc001800556a001a5b001b00519f0015e20013005595001a890014004bb000139a0018004b9c001397001100507c0017b8000e004b600013d1000b0050190017f6000b0050140017f4001c004bb60013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7092 : Good s t7092 := Bundle.recover ready fiveMask_ok wiredM72R28S4 25 (by decide) t7092 p548 (by decide +kernel) (by decide +kernel)
lemma q7093 : Good s t7093 := Bundle.recover ready fiveMask_ok wiredM72R28S4 30 (by decide) t7093 p1234 (by decide +kernel) (by decide +kernel)
lemma q7094 : Good s t7094 := Bundle.recover ready fiveMask_ok wiredM72R28S4 35 (by decide) t7094 p1235 (by decide +kernel) (by decide +kernel)
lemma q7095 : Good s t7095 := Bundle.recover ready fiveMask_ok wiredM72R28S4 40 (by decide) t7095 p1236 (by decide +kernel) (by decide +kernel)
lemma q7096 : Good s t7096 := shift hs t7096 36319318278144 0x1d60074e500030010d00057d7000e000c1a00583a0019000c2e00585e001300501d0031a5001a005100003202001a0050d6003204001500507c003333001a004b600032ea00010050190033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7097 : Good s t7097 := Bundle.recover ready fiveMask_ok wiredM72R28S4 45 (by decide) t7097 p553 (by decide +kernel) (by decide +kernel)
lemma q7098 : Good s t7098 := Bundle.recover ready fiveMask_ok wiredM72R28S4 50 (by decide) t7098 p556 (by decide +kernel) (by decide +kernel)
lemma q7099 : Good s t7099 := Bundle.recover ready fiveMask_ok wiredM72R28S4 55 (by decide) t7099 p557 (by decide +kernel) (by decide +kernel)
lemma q7100 : Good s t7100 := Bundle.recover ready fiveMask_ok wiredM72R28S5 0 (by decide) t7100 p1239 (by decide +kernel) (by decide +kernel)
lemma q7101 : Good s t7101 := Bundle.recover ready fiveMask_ok wiredM72R28S5 5 (by decide) t7101 p562 (by decide +kernel) (by decide +kernel)
lemma q7102 : Good s t7102 := Bundle.recover ready fiveMask_ok wiredM72R28S5 10 (by decide) t7102 p1241 (by decide +kernel) (by decide +kernel)
lemma q7103 : Good s t7103 := Bundle.recover ready fiveMask_ok wiredM72R28S5 15 (by decide) t7103 p1242 (by decide +kernel) (by decide +kernel)
lemma q7104 : Good s t7104 := Bundle.recover ready fiveMask_ok wiredM72R28S5 20 (by decide) t7104 p1245 (by decide +kernel) (by decide +kernel)
lemma q7105 : Good s t7105 := shift hs t7105 36319319293952 0x2a40074e50003000d470057d7000e000f0700583a0019000f4300585e00130055740031a5001a0050c2003202001a0050c7003204001500556a003333001a00519f0032ea00010055950033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7106 : Good s t7106 := Bundle.recover ready fiveMask_ok wiredM72R28S5 25 (by decide) t7106 p565 (by decide +kernel) (by decide +kernel)
lemma q7107 : Good s t7107 := Bundle.recover ready fiveMask_ok wiredM72R28S5 30 (by decide) t7107 p566 (by decide +kernel) (by decide +kernel)
lemma q7108 : Good s t7108 := Bundle.recover ready fiveMask_ok wiredM72R28S5 35 (by decide) t7108 p571 (by decide +kernel) (by decide +kernel)
lemma q7109 : Good s t7109 := Bundle.recover ready fiveMask_ok wiredM72R28S5 40 (by decide) t7109 p574 (by decide +kernel) (by decide +kernel)
lemma q7110 : Good s t7110 := Bundle.recover ready fiveMask_ok wiredM72R28S5 45 (by decide) t7110 p1246 (by decide +kernel) (by decide +kernel)
lemma q7111 : Good s t7111 := Bundle.recover ready fiveMask_ok wiredM72R28S5 50 (by decide) t7111 p575 (by decide +kernel) (by decide +kernel)
lemma q7112 : Good s t7112 := Bundle.recover ready fiveMask_ok wiredM72R28S5 55 (by decide) t7112 p580 (by decide +kernel) (by decide +kernel)
lemma q7113 : Good s t7113 := Bundle.recover ready fiveMask_ok wiredM72R28S6 0 (by decide) t7113 p1247 (by decide +kernel) (by decide +kernel)
lemma q7114 : Good s t7114 := Bundle.recover ready fiveMask_ok wiredM72R28S6 5 (by decide) t7114 p1248 (by decide +kernel) (by decide +kernel)
lemma q7115 : Good s t7115 := Bundle.recover ready fiveMask_ok wiredM72R28S6 10 (by decide) t7115 p583 (by decide +kernel) (by decide +kernel)
lemma q7116 : Good s t7116 := Bundle.recover ready fiveMask_ok wiredM72R28S6 15 (by decide) t7116 p584 (by decide +kernel) (by decide +kernel)
lemma q7117 : Good s t7117 := Bundle.recover ready fiveMask_ok wiredM72R28S6 20 (by decide) t7117 p589 (by decide +kernel) (by decide +kernel)
lemma q7118 : Good s t7118 := Bundle.recover ready fiveMask_ok wiredM72R28S6 25 (by decide) t7118 p592 (by decide +kernel) (by decide +kernel)
lemma q7119 : Good s t7119 := shift hs t7119 36319350751233 0x34a0074e50003000fbf0057d7000e000fe300583a001900125800585e0013004cdf0031a5001a004cb7003202001a005159003204001500514e003333001a00514a0032ea000100555c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7120 : Good s t7120 := shift hs t7120 36319350751264 0x3530074e50003000fd20057d7000e00128300583a0019000fe300585e0013004ca00031a5001a005128003202001a004cb70032040015005555003333001a00514e0032ea000100514a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7121 : Good s t7121 := shift hs t7121 36319350751232 0x230074e500080003240057d700050003300057fa001c00035300583a000900034a00585e0012001b0e00323f0015001c7b003192000a001934003290000f0015ce0031f40018000fd2003202000d000fbf003204001a00191c0032a9000700102200321e000500106900324800020012830033330016000fe30032ea000d0012580033b6000d0051120016ab0018004ca00012d80017004cdf00130d000f0051280017b80009004cb70013d100130051590017f6001300515b0017f4001b004d2f0013bb001300515a001826001400555500235e000500514e001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7122 : Good s t7122 := shift hs t7122 36319350751232 0x79400587b00100003240057d7000a0003300057fa001800035300583a001700034a00585e000a00167d00349f0007001b0e00323f0012001c500031ac001d001dd00031a80003001c7b0031920012001cbb0031cd0009001dae0031ba00120010260031a60018000f100031a5000d0010180031db00190010230031f90002001934003290001e0015ce0031f4000f000fd20032020016000fbf003204001000191c0032a9000300102200321e000d00106900324800180012830033330008000fe30032ea000d0012580033b6001d0051120016ab0006004cbd00127c0003004cd30012fc0006004ca00012d80012004cdf00130d0017005114001a5b0009004d210015e2001b005110001a890002004cb70013d100020051590017f6000b00515b0017f40001004d2f0013bb000300515a001826000b00555500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7123 : Good s t7123 := shift hs t7123 36319350752256 0x3300074e500030015ce0057d7000e00102200583a001900106900585e00130052560031a5001a004ee0003202001a004ead003204001500515b003333001a004d2f0032ea000100515a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7124 : Good s t7124 := shift hs t7124 36319350751232 0x230074e5000200032c0057e4001c0003240057d700040003300057fa001b00035300583a001600034a00585e000d00167d00349f0015001b0e00323f000a001c500031ac000a001c7b00319200150010260031a600180010180031db00050010230031f9000200193400329000130015ce0031f40009000fd20032020018000fbf003204001100191c0032a9001400102200321e0002001069003248000c0012830033330006000fe30032ea000b0012580033b6000b0051120016ab00070052560016fc0018005114001a5b001b004d210015e20013005110001a890014004ee000139a0018004ead00139700110051280017b8000e004cb70013d1000b0051590017f6000b00515b0017f4001c004d2f0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7125 : Good s t7125 := Bundle.recover ready fiveMask_ok wiredM72R28S6 30 (by decide) t7125 p1251 (by decide +kernel) (by decide +kernel)
lemma q7126 : Good s t7126 := Bundle.recover ready fiveMask_ok wiredM72R28S6 35 (by decide) t7126 p1252 (by decide +kernel) (by decide +kernel)
lemma q7127 : Good s t7127 := Bundle.recover ready fiveMask_ok wiredM72R28S6 40 (by decide) t7127 p1253 (by decide +kernel) (by decide +kernel)
lemma q7128 : Good s t7128 := shift hs t7128 36319350784000 0x3240074e500030019340057d7000e000fd200583a0019000fbf00585e0013004e9a0031a5001a00524e003202001a0052920032040015005128003333001a004cb70032ea00010051590033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7129 : Good s t7129 := Bundle.recover ready fiveMask_ok wiredM72R28S6 45 (by decide) t7129 p1254 (by decide +kernel) (by decide +kernel)
lemma q7130 : Good s t7130 := Bundle.recover ready fiveMask_ok wiredM72R28S6 50 (by decide) t7130 p1257 (by decide +kernel) (by decide +kernel)
lemma q7131 : Good s t7131 := Bundle.recover ready fiveMask_ok wiredM72R28S6 55 (by decide) t7131 p1258 (by decide +kernel) (by decide +kernel)
lemma q7132 : Good s t7132 := Bundle.recover ready fiveMask_ok wiredM72R28S7 0 (by decide) t7132 p1259 (by decide +kernel) (by decide +kernel)
lemma q7133 : Good s t7133 := Bundle.recover ready fiveMask_ok wiredM72R28S7 5 (by decide) t7133 p1260 (by decide +kernel) (by decide +kernel)
lemma q7134 : Good s t7134 := shift hs t7134 36319351799808 0x32c0074e500030010260057d7000e00101800583a001900102300585e00130051020031a5001a004cbd003202001a004cd30032040015005114003333001a004d210032ea00010051100033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7135 : Good s t7135 := Bundle.recover ready fiveMask_ok wiredM72R28S7 10 (by decide) t7135 p1263 (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
