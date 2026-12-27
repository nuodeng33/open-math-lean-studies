module
public import FirstSliceBulk019M00024
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
noncomputable def rawCell3699 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 2404)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3393 : ℕ := Short.expand stream stride rawCell3699
noncomputable def rawCell3700 : ℕ := by
  run_tac
    let w := short (thin 40 0x9e2a028e52982cac1161571ef294e3851cfed0953ba1d6dd40750c849c9904ba421206dd7067bab434b5c86aea20b3d7c0afabdfd10b3f3210362d46171ab42bb5c05eea881c41a10daf603e031d94033cd80d2e504a6220bccbc094298372f900aa21a123440b9c080299300e7da05d0d401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3394 : ℕ := Short.expand stream stride rawCell3700
noncomputable def rawCell3701 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2090)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3395 : ℕ := Short.expand stream stride rawCell3701
noncomputable def rawCell3702 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 1096)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3396 : ℕ := Short.expand stream stride rawCell3702
noncomputable def rawCell3703 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 2137)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3397 : ℕ := Short.expand stream stride rawCell3703
noncomputable def rawCell3704 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 299)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3398 : ℕ := Short.expand stream stride rawCell3704
noncomputable def rawCell3705 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 3704)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3399 : ℕ := Short.expand stream stride rawCell3705
noncomputable def rawCell3706 : ℕ := by
  run_tac
    let w := short (thin 40 0x995960e912a8f725c2174b74cc95544051cc00a9083a1d5e540631c8484f1048c5a128e22b08ca535218aca961424cd43c19483e670ab508950092406a0c5355e0ac4dc14858429b3cc576a9f534166a381fd4cc73ac99035bc15ea9651d77091a8a1b35100db4b854d42d0ba8e1c75580bb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3400 : ℕ := Short.expand stream stride rawCell3706
noncomputable def rawCell3707 : ℕ := by
  run_tac
    let w := short (thin 10 0xd9001ca980ea700334ba04d9410d317a1a61e42b39486a7e100cd7a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3401 : ℕ := Short.expand stream stride rawCell3707
noncomputable def rawCell3708 : ℕ := by
  run_tac
    let w := short (thin 40 0x24e020872028c040c20501732d014a9c01de9c093e201d97400705e04a50804c19012a300311780367bc0cc7180201f97d4be03c0525b530010a5c00746c0364f40c006ca8a4901b48e0761410345c20354240ca108485250bc5f2095a5436b1280a671014da20b93d402c6e80d915058e86a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3402 : ℕ := Short.expand stream stride rawCell3708
noncomputable def rawCell3709 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 594)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3403 : ℕ := Short.expand stream stride rawCell3709
noncomputable def rawCell3710 : ℕ := by
  run_tac
    let w := short (thin 10 0x13b801d0580eaa30320b92ce2590d2b421a8ce42a093ae8213509976a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3404 : ℕ := Short.expand stream stride rawCell3710
noncomputable def rawCell3711 : ℕ := by
  run_tac
    let w := short (thin 40 0x23b020562028b540c25f8173a1014aac01dd44094cb01d7ba006fbc04a4cc04c0a812a040314340341825cd5d8029f403d16e03e78c0b4740109f700751603640c0c027ca8a9701b5460766810344ba0358040d1a084962d0b98fea9098d760f1a895ed012b420b900402b1a80d665059876a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3405 : ℕ := Short.expand stream stride rawCell3711
noncomputable def rawCell3712 : ℕ := by
  run_tac
    let w := short (thin 28 0x1d30105740150100e16a80930b024bda0564d0054f580fa0e03116e0362f40d004ca79f700b41a00aa2c0b48180da0c01b0fe8622490bc65a0f5054121ee84d2f509c54a1b5b142719285240102ac6a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3406 : ℕ := Short.expand stream stride rawCell3712
noncomputable def rawCell3713 : ℕ := by
  run_tac
    let w := short (thin 28 0x1c00107dc014ae80e1588092e0024c06055f6c0556380f9eb0313e80367d80d5070078b700b17a00a78c0b47400da0b01a1f3ae14090ba84a0f88f412b0884e1d509a82a1b0f742697a85237502abda01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3407 : ℕ := Short.expand stream stride rawCell3713
noncomputable def rawCell3714 : ℕ := by
  run_tac
    let w := short (thin 10 0xfc801d5f80ea040333ea04e1fd0d429a1a88a42b12e86960100c68a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3408 : ℕ := Short.expand stream stride rawCell3714
noncomputable def rawCell3715 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 241)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3409 : ℕ := Short.expand stream stride rawCell3715
noncomputable def rawCell3716 : ℕ := by
  run_tac
    let w := short (thin 40 0x10e0203ea0285340c10781715f01471001d604092be01d706006b5e049c5804aeb012729030b9a035d280caf980291903cffa03e2d40b3cb0107cb006ed003589c0c4590087ae01af5a07437d0305820372c28cd82548b44ab87c2097732b6f5c5086a1010de20b1914030c050df8ca5b03201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3410 : ℕ := Short.expand stream stride rawCell3716
noncomputable def rawCell3717 : ℕ := by
  run_tac
    let w := short (thin 10 0xb0c01d2a00e91903325e04d0590d3f9a1a7eb42ac1886896900b7c201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3411 : ℕ := Short.expand stream stride rawCell3717
noncomputable def rawCell3718 : ℕ := by
  run_tac
    let w := short (thin 10 0x70c01c2880e736032e4e04c1750d06fa1a07142a11c869ceca083ea01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3412 : ℕ := Short.expand stream stride rawCell3718
noncomputable def rawCell3719 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x4c268a34038ab989837de8112d3680f52d955f35eb2504d9c976f5f69872bd80d787aac80000000,1), (0x1e00140,2), (0x101b501e0f5c0e0347700c13e028da000068455db7aa9ba72340910300001400000000000000000,3), (0xdd3abca94ad01a071f9202bc0002c006800000000032004ae0d0160000150018007800000808e81a,4), (0x1566f324617079a61fd4837530c0ed522d9b8d833536e22fb4e9f3c7c80e0800d066b37805a05c63,5), (0xbb3207c64003800db400324000024298274c72f639bc6dbf6c159fd18e76702ee2e66543a2d35954,6), (0x924979b5f1db55d9f2e0c1c008b01306da0270185628e7aabd,7), (0x480c070000000010500201385b2000000000000000000,9), (0x3000000000000000000000000000000000000000000000000000000000000000000000,10), (0xf03b462626cf1d3d1a00f00800004005e9d0000000000,11), (0xe734f5b0e2f75077aeea5007eb1f95b201311d49ee692a8801f081600000000000000004c0048000,13), (0x921fd400067c89a773dd386351266d7cf9b6d64eebc61525cb0b907c8b0c9ec7eb1bc3cb2b501a82,14), (0xd535082dc8bd4e72d8a9c92b8852dcdf177600c0a3f83229be8b8805800a06000050000030000000,15), (0x4c000100002000001a0082e000006e8a319f7534d436821a46ef146645b174a146f9816eb5cc322,16), (0xc9cc9a5710dc88e232e5a2d47dac3a02a1d710bc5ec0f70f903f548b800039400003200000000200,17), (0x498004000d00320060400631a3d400002c8b922bf39b6029ec729a089ab7d203e466d789d319b4c7,18), (0xa3813e691c9741ba81da074173800806b450f0000001c067a0038044033200ce00ef9e02748040a0,19), (0x3a0002800000005940801006801b58a265c43eee0154f506a09b74a2e5a3ade630cddf60254260,20), (0x48c1604540103c40781a282fc140a0cc011065e018c0603b80e002050c106252e9f820000001800a,21), (0x24ca04635a4d03b3c5b5385fd84765cec0e15800c45e00120007600008c0a82e6054205940a07580,22), (0x923c26e68e5249c882bc9845491ddb3ea2840a687db45bb969390b94a80df500f91f2f924ac81,23), (0x68090008000043eece098000d8000a44000001a05400383c55e5948cc08,24), (0xcae0371a37b5a81e88333698962e1be800c0000000000a000b00350aa4db05000e00c00000f01000,25), (0xbd01cdf50151f6020b1e1d2269a1e06401a2cc05b59727018f69e74a92ac658824cb63cec5e0d781,26), (0x2fb00748dd43d505b04ec72576c061ea2ec72159c50095e862075a331234c5b0f518dbf5632888c3,27), (0x83d293940133259d1c15014080747a02c80bf80ef4c3a1e983070a0261f70516e4824ee3fcbbf172,28), (0x4e511585bad84b00438496cc864048667463c7c590d82814987e14c124c4ce68f0a76e10e698a4ce,29), (0xbfa3bb6a78a9985dbc595a5bbc6413b51b12373286042e6b3ee8ba9e72eda85a4b4cc2cb5e352e25,30), (0x3898876ce1b3056597cd0e6c100c0b351301bb8e690fab45c0d81972946e211d6b3b118946bf2c9d,31), (0x4000e06800f01cf18afd015d000cc00b9d8319fd04c23202d641400981207582c37393b1c17215ac,32), (0x280d800100000000090026cc048078000583600100000c1b00220280030000000100002c001c00,33), (0x400f0080024000032f0001501800b0000881200000207800800001018006400680072800078142,34), (0x6000000000000a000200a001c05c00eb00f0000068000700000580b000e0c800c,35), (0xed4cce161b000000000000000000000000000000,36), (0x59269348670f91c29f471b28010000e8000000000031600000000000000000000002600000000000,37), (0x3df424e617038250000d989a967a4d4183eca4486a1fcf28d2d3e90dec8cb9058ef06a872be0bcd8,38), (0xc2e601b5ee75acdcb573ea28eba305add2fe800f2979203d590dfd9bd98d22c1c3003202286c0322,39), (0xa456d3a5e7222c09154dba73692b4d567978f83270ef7056d0893cd6220736faeb06e3b98dbde5e0,40), (0x2929eaf11d0f87c9d864037b6850bc65cfd4898fb2f46c98a41e5f0c4155f184445acb02e72207db,41), (0x36000260d4a4e5a80e73a82106e03d2f3486e4bd9de897377d75c182c1e2991837a8a344bb5977,42), (0x2cdec5859bcc11c0057ad0fd853d19ef4939fa6d3aefc72e00000150000be5f2f80000a000000000,43), (0x4d20ee58b693c000240a000000030028f875aaf22a5602d19ae5c1e5e01b8c701a8bccb8cac34770,44), (0x157552e672b7567ee9bb72a4e9c94fc16edc25380bb120c3cb0594a664858001238e3313dec048d7,45), (0xd3d0eb4e1beb1145c4b0df0ab20a6c2b88c5c5540a1a78de0b9a59ce878bb5f964d9b845f582a50f,46), (0x203a149ccff5e804d933b6fcedc3560a13870654891a81e7cc2db4c8b212ab81720cbead23a502b1,47), (0x500d0181b07410051138c2e1470e0e30cf450b05937834e8b9800c3edf676f4b34b382f748be537,48), (0x8187bda0118c0074005001401400091a0ef00080000b80de1c7a0001a0003c0a70000180d06817,49), (0xe80a59b22a04d0208f14a81c606811cde40b82ee001756d881cf01d401c015cfc0780a2001e07720,50), (0xd02d420420451b8aa7b1b46586c329412cfef9a054da8bbe38249800b3730802b1fa7e24b409f31e,51), (0xbd5b58d2141724ce2f950693318da2bad2260b868dbac3a12e8f964378876112eab3e47984c16a1,52), (0x4deac1f44509fb2444db2b7ba32384be5deed8fd6a7cbb890be35412240855e5428cb8a39e2700b2,53), (0xec6be667cf921483c717d9dc9c19446f0af3e4f3f4973cdfd09d2ed5d892dce38b97aea8d596159e,54), (0x58458efbcd5ed9428e2385e724072b09aa487ab82ba0125378b60763a42bcc8b9700e74c5f9c55b6,55), (0x2e79060f7081632ed766eae02d220b9e85c691e6c9593078473ad09609cc6e6c9ead00b28ef64279,56), (0xea79a3cf00d52da2f92a126e5e11f6112e7ed47c7842fef3124cd13b0dba4d333d96bd6a1dbd1150,57), (0x2547d53a5,58)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v306 : ℕ := Short.expand stream stride rawCell3719
noncomputable def rawCell3720 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 2404)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3413 : ℕ := Short.expand stream stride rawCell3720
noncomputable def rawCell3721 : ℕ := by
  run_tac
    let w := short (thin 35 0x1073289b9cae12b94422c2b6e50558b64a68d12157d4414065aa9c990a867eb838fd4a23ba8833759bfa2090c3d7102e8442e35a05eea281c418745a984af55883eab96f80f2e50614bc5dd12c13a0d8288df062a21a8d08c0e4e481698f02e86a0e279401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3414 : ℕ := Short.expand stream stride rawCell3721
noncomputable def rawCell3722 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 564)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3415 : ℕ := Short.expand stream stride rawCell3722
noncomputable def rawCell3723 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 576)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3416 : ℕ := Short.expand stream stride rawCell3723
noncomputable def rawCell3724 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 597)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3417 : ℕ := Short.expand stream stride rawCell3724
noncomputable def rawCell3725 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x2ecbe1ce0d22d4a2ad186ddb76a1e812f3e2960a75a7459615db6e0634b08db1112e553ba000000,1), (0x800000,2), (0x7409c80808e00407abc0300a002c3b8000e0f007f53c32546a8d3bd000001400000000000000000,3), (0x20679a7b06a0240e546406d20002c004c00000000012005140e00200001d000000640000000d101d,4), (0x53f0220f68f6b8f22e1b7600f62bb54582b1eb58e5d7da1133f4883d0015b801dd79582cf420174a,5), (0x739409bea007800502a045000001c6782286d7aa479fa6df25cdee6544617368a06c6515524b2aad,6), (0xa705a4ae2014794beeea5cc00f400b059a03740fca57ba0f75,7), (0xa0200680000000106c09002075c800000000000000000,9), (0x6814555f522294b02860580a0001c0061110000000000,11), (0xec781941765a4fd1866460934b889ac6298972a528234ec01d94c0400000000000000006000a0000,13), (0x634ba7804b5607840e24707d0f50be1c853b620f9fb0b46b7cad42a899452792fb061dccd37ef676,14), (0xd667ec0570ef7b378f8d5a2d8f4fcc54e3d87a180c3499bddc81f208801600c00060000024000000,15), (0x1800054000480000180a80800000ff32c1cf758a1e72f0afa7344f80499db5ce3e1792612328e84,16), (0x2d186e2385a6d0c3f809b9a321b75b012650127e94baac24e4dd6da9800000800000600000000380,17), (0xa1000100130014004ac006502348004b9e338728a81904ab784f08dc9e9b42d6f69331b1dcdf0d56,18), (0xec40e88c3c634119019c0481e2000e053cd70800f0018009e006c003802a01a00f4e1004da704580,19), (0xb5e6300000050000238020100f001771446639eec790d8438b2a6133499250189a6609e8508bf500,20), (0x52c1201760b0001058074037652f209c816063205bc0d047604038016c099f767992e000000e8017,21), (0x111891212f491e8d2cad2859eaea6fcd803848004d36005e80073b4017401033c026607c40103480,22), (0x651b7b86e3eec2bc4fe500621b053cc29bd4d0e11a1a16a7040815c8d72a590e63932b27a67653b,23), (0x6c000000000000000000000000000000000000303800b82ec4408667416,24), (0x81195122662b5a5cc3a977068f5b8930000000000000078000000000000000000380000001e00000,25), (0x80d95008ed8e1e00c0f9d3b6f6e540190164f009ad7549d9b00970fe441d5e8b3c0ead3dd8225d91,26), (0x748d318266a669d38ad8f73704d1d42c2c62aecb895944a4004a331a8b016d3855c7c41201b88476,27), (0xdacb61a06146c99d994506a9a0124a04ca0cec0b3cfa15e00b057c090b9e06db9000be311c52ea36,28), (0xba7c4eebe50f2f069a099f0c8cdbd1506171f2a827897049c64db8482cb63f02dc5e8826616e651,29), (0x3f7cd84087388928fdd7b7c512759baa13965763e4c9ba616da6194c6afc08fc72cf638153d8724,30), (0xaba0c75bbe5fbc19705639b1eca329f17cf2eeb0a36d610522900000000eea254eed68db6c0a77dc,31), (0x5c000024bddece0580f03c007e6b2280333eee576b65b12e0212002677b90a6faf1db7c589,32), (0x680000000000018000000000000000000a000000000140000098000000000024c0000000000,33), (0x3c00003000000000000000000500000000001c0000000080000000000e000000100000000000220,34), (0x600000000000000000005800001800000160000000000600000001a00000a0000,35), (0xa64608e68c000000000000000000000000000000,36), (0x88000000000017600000000000000000000001600000000000,37), (0xb20000000000000000000000000000001e0c8015a74ec873966a0af701c76b400000000000000000,39), (0x4b0184181a39377b5e31a48966692c3e50579e4048ec1158426ec2f2e8f4526c08e9631238609855,40), (0x975874c6716f79b10738924370c195f2a274cc091e212c52cfbbc05ad9547903840a227970e72d4d,41), (0x1a0639186c00000038551b174000000000000000000000031fca28620bcd0be8c3ed5ee6,42), (0x903d85251d44097ae16ed3693bb59c0f71e84671a6cfcf34000018000117878d980006000000000,43), (0xa229559659933aa9b46fad6a8d5900000000001012d956badd0534bf024d707c0ea884cbbdda2096,44), (0xb9ade91be3f5b7f68c57cf696a155333d9432de19546157093f658f1548c6ad255a9cd299688499,45), (0x5584ee0b2c4a9e4f27905c59b5c3da561bdaa56757b0e8bd83b28a5396894862632759920e7d6db5,46), (0xf24836fb5b1a8a549038d9f5ad3b41ba5be24d8fa7bda3e39cdc9c4dcf0fc6390eb38582b0d1445e,47), (0x74050201402414070a8f2b5428a185da6cd130e887566365d0c564346bcaae303e0eda5d61f1ca2,48), (0x401becaad1bcc007400d801b02c001c921c200068000a02585a3a0001a0000a0ba8000340b0701d,49), (0x6d84c021643882823074b033802c063b540502ce0011bf3dd371418e024038de50301ea001603500,50), (0x9fbaf638d24209b432a3a8fcb1c52f637832cabc8f3ac221f32ec3595535f36a632a63c3503116a4,51), (0x1f515cdd404a4f85c54a763626df1ea19f220e87952200e34ab709526e38973c9a22040422878dc0,52), (0x2fad165d14272ea09b0fa56ebc0670f6253cc8dee5dcef6b79a906075d88191162e0839326870a33,53), (0x4efc41e95879969af70a8a88da7063c17d0e64c3765c73ef57f37d389901c38c3f52f9b31278d23b,54), (0xb677edaaf6ad0d67c5ace906aa8e22f1afbd61b39b87736059523c6b87c5dbcd74977c5d21ae5178,55), (0xa1e628b1e2150cabd9f8bb4485844d72d13ac3b83c0cc42a544dd512102ae4d5248c83269c42844a,56), (0xacce480000000104ca9417d49c3ba443dcbd993e909dbcc6a2b82ed32ab2c8ee7d2d7a872f5c122,57), (0xd4a2aa26fc47fa69,58)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v307 : ℕ := Short.expand stream stride rawCell3725
noncomputable def rawCell3726 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 2386)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3418 : ℕ := Short.expand stream stride rawCell3726
noncomputable def rawCell3727 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 531)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3419 : ℕ := Short.expand stream stride rawCell3727
noncomputable def rawCell3728 : ℕ := by
  run_tac
    let w := short (thin 10 0x1a50a185f6ae107d726f1ace5f20d263c1a9e982b4dd06a97a00a6a0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3420 : ℕ := Short.expand stream stride rawCell3728
noncomputable def rawCell3729 : ℕ := by
  run_tac
    let w := short (thin 10 0xb64a1c0ba0e12bd7220facd0a60d27241a4c782b52506a9ba00d2f401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3421 : ℕ := Short.expand stream stride rawCell3729
noncomputable def rawCell3730 : ℕ := by
  run_tac
    let w := short (thin 10 0x1ca0a1861eae3a2d72257ace65e0d508c1a4e482a9e42eaa4a00d37401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3422 : ℕ := Short.expand stream stride rawCell3730
noncomputable def rawCell3731 : ℕ := by
  run_tac
    let w := short (thin 28 0x8399504ae5148b0ae3941492d92a4fa8855c9905066eaf7f4430187ab605d0d05c6a70bdd4b038808e8b5b095ead107d5b2df06265e0ba14c0fa118129c904d31e09d0d41b4f28269610513c852d49401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3423 : ℕ := Short.expand stream stride rawCell3731
noncomputable def rawCell3732 : ℕ := by
  run_tac
    let w := short (thin 40 0x1a12a04ae5288b0ac3941572d929434481df51090196bd74e406e4c84802b54bdca120cfd701a5ab4e3f5c88eea20cdd7cfe883c30f5b40ba100b8d4617bab60710c1d16a812bd5a20faf65be034cd40346780d32f0490a60ba978a9a2583741b00939201263c0ba1a8029e500d2c205a790a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3424 : ℕ := Short.expand stream stride rawCell3732
noncomputable def rawCell3733 : ℕ := by
  run_tac
    let w := short (thin 10 0x7bca1bf320e81c43210dace6220d54435a46882a9e50692c200d07c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3425 : ℕ := Short.expand stream stride rawCell3733
noncomputable def rawCell3734 : ℕ := by
  run_tac
    let w := short (thin 10 0x8b0a1bfa20e0bdd7303884e5ca0d237c1aa886ab4350693ca00a58401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3426 : ℕ := Short.expand stream stride rawCell3734
noncomputable def rawCell3735 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x110f1f423b3e01665af0d63c05000000000000000000000000000000000000000000000000000000,37), (0x80d829c1e301d11000089c556e8ca0db198f60c5d194ba73d12c6eda757703697587c72935116379,38), (0x827a0d50b56b0c051136b91d283bce20f31c0010f2e7d04d32470d31487ed880156341bf03928362,39), (0x4873,40), (0x3f010c000006c0ad3400000000000000000000000000000000000000000000000000000000000000,42), (0x220b800602677b0106a04030035e5cefe,43), (0x1e000000000000000000000000000000000000000000000000000,44), (0x1e00000000000000000000000000000000000000000000000000000000000000000,57), (0x5944ef0d9c1c00000000000000000,58)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v308 : ℕ := Short.expand stream stride rawCell3735
noncomputable def rawCell3736 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 2386)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3427 : ℕ := Short.expand stream stride rawCell3736
noncomputable def rawCell3737 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 2385)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3428 : ℕ := Short.expand stream stride rawCell3737
noncomputable def rawCell3738 : ℕ := by
  run_tac
    let w := short (thin 28 0x75b95028e51582cae1161491ef2a47f6856a1905059eaf057d70fe8835f990d1b16a70b8d4a15da882f75b40e20d086d5b01f0625ca0bcc440f46f813510d4d1a209ce041b4c98273ed05286a02a79401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3429 : ℕ := Short.expand stream stride rawCell3738
noncomputable def rawCell3739 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xb6e86d1636b07acc28a93c0c0e800000000000000000000000000000000000000000000000000000,37), (0xbaedba47730545c00002c15f212fd9b2bd70e9a560e23c94e933ada897b341f6e21b2bf31235e3d3,38), (0xad1806d4909c2b5b4c3877707809e1186afe80102e0d36420158c051c18e12c186f607aaed190396,39), (0x59ac,40), (0x6c5e128000049d43c800000000000000000000000000000000000000000000000000000000000000,42), (0x3a02abd7028c7051853f010f02e1bd2a0,43), (0x8000000000000000000000000000000000000000000000000000,44), (0x1700000000000000000000000000000000000000000000000000000000000000000,57), (0x77075eef52de0f10000000000000000000,58)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v309 : ℕ := Short.expand stream stride rawCell3739
noncomputable def rawCell3740 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 2386)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3430 : ℕ := Short.expand stream stride rawCell3740
noncomputable def rawCell3741 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 2381)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3431 : ℕ := Short.expand stream stride rawCell3741
noncomputable def rawCell3742 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x849964205ec6a14e7b4400cbcce0ebb04e2ac72d681061e72821308de881880c2aa04640000000,1), (0xb000c0,2), (0x5805c8180c040d0074b05809502bae800046b538afc543cd001c374bc0004000000000000000000,3), (0x789367dce7581003194404d60001a0060000000000180017c0a8240000040008007400000e052c04,4), (0x7098ca07972d7adddfacdbe6751b4ae0fa1041e9db13a057c444c6e75c0e280151f5e6c824c035b3,5), (0xf694042240070005480056400000dd0017cb3577a4adbba89067b0154ef6741f2494f7e47ae27336,6), (0x53cc2f382498a7ebae80c3c008540c066609b806cdc03bbe89,7), (0xb030000000000070580c006ad8a800000000000000000,9), (0xb800000000000000000000000000000000000000000000000000000000000000000000,10), (0xb02128d9e508984a01409838000060039650000000000,11), (0x9ced369a1ea7579a4d3ea9eceaf1c20ac7d8ef126a45b264064680000000000000000003400e8000,13), (0xf4e2d7835d3e4dd1cbc6888bcd92d04823cd07be214c99c7a2dabaa165f826707dca7b621851f7d1,14), (0xa8fc5066c1910947137dd79c1d3ce28a7574b6a4e1e899a328c9e404000a0180006c000004000000,15), (0x40004c0005400000e0583600000a357129bee829129bf6f4c0460b818b59674be602d238865056,16), (0xa512012b0ade02e929f52a548863bac32b87d20a2fa92baf17a1a3618000e04000020000000000c0,17), (0x44001800500100011c00618d98800d830b91890c649dcab630c584c888345296afb44681894a25c,18), (0xc6401168d0a4c138007800805e801e00c7ae8c0048002035400180148137065c0684b907915014c0,19), (0x260001800240004b40780a0a801a117cf1bc9d2bf83d579771d0e73656b525972fa336aae42fc0,20), (0x19c01034e0981330180d5038956fa0d7414022e09d81707b20c82408f01b46c292ce000000038019,21), (0x2186fabf34d3ec798a8c65b2e5acad3e4007b00063e8005380066d806a60f02fc059c04541e00da0,22), (0x367e49b856bbce02cdd57664920acd180c8664fb4b4d40ae4051cab2f9c8ed0da0b3803a9ea428d,23), (0x1c0d002e00037922220c000040000b700000005008008806cb3ce76680c,24), (0x9d5b57f3cf18b311a574d4ed9169ea180070000000000900090015ea366805800882600000405c00,25), (0x29a905ae79b8e60e3a5eaf9ca72a80b4c1b22404f79e22c6e61afa4658a957700eaabc84b4792c39,26), (0x23495f11604edb4a31cb011d400d0e868de59cb7cd80e5d9dd19851b4d779a22196fcad643ac1020,27), (0x7811525107ccc40b901502f930361600800d341036e1dc9ace0128095afe007a82804cc95b93ee05,28), (0xc31a0cc5265a8260017b3894ef05f4c6f234b64e750cc3d95c0c0d1275fd939d05459b2057dc6ef1,29), (0xa5d445fb0df2e5a032719c5e4e124182e779df75ccea8852b66a12bb31d862847cbb86d3bafb8f30,30), (0x265b0157cb2364c92f7e410eb1f00f254ac3f463c0a4d13da0d80f0ad7239ba59d8ef8de0269a679,31), (0x7800302400102ba23728001ba03dc0146bd5b9f401671d80dd8a000166a0586205211dd733e1e568,32), (0x2c0c801d000000000400307776e008000482e005c000641b00380b801900000001600024004400,33), (0xc00103200340000181000140240090000e00400001b02800f0000d81a00300030011a800008312,34), (0x7000000000002a0003c0100060600021c0d000002800090000048140022090007,35), (0xdc549f6f32000000000000000000000000000000,36), (0x4df0d9eb31e89e6ac551c9ec0d80009000000000000c900000000000000000000002200000000000,37), (0x8c15b6b3d000fb500005c6cad38b457cfa26376f2bc2612e7a506de422e785f6e21b2bf1a82e866e,38), (0xeea00c94231ca456153823ec383dd5a4381d001b2e65aae546b9da47d84720c06983ba03ed37019b,39), (0x59215edf8426c73bd4b469886e70ad0016bbe450c121459451f468c1f9ed9cc43e756f4bea4426ac,40), (0xbeb5c1d3a811579d4c592f0f6928c510359b3537db0161dd02008b3146a6e2f59a473e1ce69218f9,41), (0x220003082170f7900318ecb72b2bdb2186f61784862e55900d146dca88793acbf7353d658b8c0b,42), (0x56fd8c46f24de92b8d871a2651e98a260647fb5585650987200000f00004b437c860001000000000,43), (0xeafd2b6cbc5300001c0300000001a0ae4d14ae0ee1592e5a85c0bbdd71f2bec655c8548ee52da6a9,44), (0x75f7725122f45f28efa32a0454890c690dd6842d395a23cf0f07908b538498002957497319601337,45), (0xdb325f26638db307e8931a88fe3936217967e9103e7b2d1a6f486ca89d4ff195e0fbadc9b6d2072c,46), (0xe02270c96cc1a000f829f0f051cf7e3e42d29c50d73b9ad31627b76d5a62b9406e5498bc35b402fa,47), (0x401d02c030441304329d4cc7caa405596ccc0937f06d5a60f4801690d9e28f6f58a8d2477935026,48), (0x380d633a072d600440040010010003f3a08a8009800030178aea20003a0003008280002c1d06c06,49), (0xf039c4ccae0272e3d5b0b80ab06c1aa1840300c5001f7efb87a2811c80a071a4a06008e001804680,50), (0xe80675a56004cd90410c6cc3110478720e9a0c0030550156ea98e0009f06b00b25eb6d32b00876bb,51), (0x7ecd74f02ebd9d7bc77e3bc24912364eda1199350394fcc6d4de9d55bdb4d1a5d01d86ae9d981adc,52), (0x575a3c3e09465f41323e4adf6888e1eba7a8da5755b303e6b5eed70d4ee9a11ec592262d4106119d,53), (0x1055c19dd363570584dad0738ecb9a0150ccd4ba9853571b3d03a8c362addf186ea5f36e24e1a477,54), (0x7e6271e2afb0986c6298cdda980df952336700b80906a56f36c89cbef8b43c66932b3beaf6161641,55), (0x4b8e41e3c4225947b7d17e890b089ae5a075877171dbb27b36592927168b5299ae0793e2275ecda3,56), (0xc2a07625a0dc3c803d5282ba938775807b97b707da11b79cd45705cae176515dcf25af58a7eb0644,57), (0x3e05cc003ef40eecb903aec2c0069538900b2,58)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v310 : ℕ := Short.expand stream stride rawCell3742
noncomputable def rawCell3743 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 2386)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3432 : ℕ := Short.expand stream stride rawCell3743
noncomputable def rawCell3744 : ℕ := by
  run_tac
    let w := short (thin 10 0x2d901ab9eae39dd72787ace5de0d25b0ba4d116a9b42ea8da00a530a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3433 : ℕ := Short.expand stream stride rawCell3744
noncomputable def rawCell3745 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 2383)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3434 : ℕ := Short.expand stream stride rawCell3745
noncomputable def rawCell3746 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x734ec8d001d777d6d3e35a0f1cda0930f67b4581e59dca82d2aa9ddca57e2209627d24d7a000000,1), (0xf00200,2), (0x701dc81a06d80d0059a07811502fbe000041f0c44e42bf90e7cb76f2c0000400000000000000000,3), (0x1b6379e176a83207347105000003a004800000000006003400f01600001300180038000028069402,4), (0x1e9d54f4ae49fd834cf2aaf93e438e78c706e0f76460170b1c59b8c23406b8006c190f2167a04e10,5), (0x56f401d1e0004006f6a0d98000022f48230d0c77c73305a12483bc3c13a8b6208e1c9ad94cd7f7c3,6), (0x137ccaf13395f81b00aca68001a01d03b8080c1558c3313a0d,7), (0x700c0500000001b00c150108eee800000000000000000,9), (0x9000000000000000000000000000000000000000000000000000000000000000000000,10), (0x601ceac225035d80bca0700200014001cf30000000000,11), (0x69fc0b00667afc620753350aef1c1c6cf60d5a0cb00a0441974c1500000000000000007800d8000,13), (0x39376002db03a585794b208a4245cf404e8c92c0a057a2dc055d8500e7b811ba60958f534caec5bd,14), (0x3b8e0ab8accf381331f2b8da21ac2a58e00262319bb875daaadbe40e000302800024000004000000,15), (0x14000680003c0000000e82000001cc92e2e18da6ee010ea2f3f2a4786922bbc421970a9f07a070f,16), (0xab4c0eb05630eac801d5705b724a1c99eaf74ca7c6d9e8d8b496e01900008f800000200000000340,17), (0x504001001600340019e00437e7c0000975088abd46e69460cacf76e4ddb8409908bcc60dc717d31e,18), (0xb0816a300550013482f4074111001c02940930002801a05d8004801403ac054a0c74e103a9901c80,19), (0x83e670012001c0000040181e0d80007ea9343823a93cb31720dfa0d36bc87d38e3b6207158693720,20), (0xb8c1804a601818b00c05382f5c0ba03ac0703300eb814008e0b8080bdc0552eabdaf2000000b001c,21), (0xb3b0df6cdd934ac2b78cbf6ef8f40cce414a64005d360061e0042d203820b836a065204481100e20,22), (0x20760a4a460d1a717a138538c5ceb24dc2366f2645e9cacb2c96110b729a868ae78bc7c7d93d706,23), (0x28000000000000000000000000000000000001e01000e8362c1e05f5016,24), (0x6263c7bd09036b9a251ce5bd91efe80000000000000008000000000000000000d80000000d00000,25), (0x92cdd5d1b2a0f206dbb336d82df0c045407c5c18ce78cf1e9cb3b697e5e45eb1a2a1eeeb602ad1ed,26), (0x701cfee07b3642684dd9a5e9c456fb03b7d36606ac518b73b980ebc7c1a00d2332b5d7c0c4f63727,27), (0xdc00962522a062cb28170600a036b7006003a406531b3b171a04f60b016f01244a00a03094227a23,28), (0x83d90b446edcc820251e97086ba58166d655de60d926a06368f1959546201fa15b4eaac165ab70d2,29), (0x25575340bdeeb81a2454ba43d638fa1ade8be67ebe18a620b6db0888a45414815acc8e76a24415d,30), (0xc371e20bb41e767f6319b4f367e5abf1dc080fdcb1382f11b0980000001b2ae2c2aa6b538e061657,31), (0x58000000e8e9450475b05a208b2635dd55cb34fbb666f3d403cf6070face8bc536b9a15fc9,32), (0x80000000000000c000000000000000002e0000000000e000003000000000002500000000000,33), (0x74000006000000000000000001c0000000000a00000001000000000008000000c00000000000308,34), (0x500000000000000000007000002400000010000000000000000001a0000040000,35), (0x3da66f2d45000000000000000000000000000000,36), (0x80000000000025000000000000000000000003a00000000000,37), (0x34a600000000000000000000000000000203000faeab3e3d7822e6485edd1d400000000000000000,39), (0xc2bb3638634aba97814f954561a404df36aba6865f67c63bc93959383db317238a68dee80c8536a8,40), (0xe8035431daeda8ad4c7bd4b134650e7c495ed720d6297371a55556b8b8516c04143a6b9628d57529,41), (0xe00000d2c48c8ec0000008b656ad140000000000000000000000876461b480a79782a3b25d097,42), (0xbcea948eefd3c7cb8ac7284e8d1d8c5d50ecae6a7c69af60a00001a0001806d0d3b8002000000000,43), (0x603836d030684a6295ac8e7d9a74800000000016d35339e097f6eb12b84b3c2caf4c67f68594a5e0,44), (0x6edce2d5d2e95d4972034f95872cd98064f584f240cd0d6458e962290ccb170f131d97e1827231d6,45), (0x31f5bbe9e1c1935962f69902a9da5c309c5ce27d3485b2242839863e8d98c34908638f8afbde29d9,46), (0x962a874b8a41863c55a25779ce6f8da61d2af82964a5ce8af7547755784910af6286e3b184ed1352,47), (0x140302c0c0600c05c6b91b8c1eac299fc1e545b237870ba256927581337ccc96e8bae6526d9747a,48), (0x580a2c72e42600014005000a04c004470d12c0070000602229aca0001c000060a18000381305c05,49), (0x3dcb08bfb7469aba850c381e204c10eb8c0300fb0016a9277ed8c02b8220ea123004126000703960,50), (0x55bb6662aae5347b48f6ab982542a0d82c81c0a4ad0dec40ddc8f98b88d81a565e501b59730a1af9,51), (0x6028d7e96e4ac14b473ca8fac7301903ab92001b49aaa1ef60e070e94303b10e040aa740557a58ca,52), (0xf95f3ede44efa700eac4ee2612d09fbd189980002a0b3039,53), (0xb41f8cb6eb11267a21231baa785196d3e280666308098055ca68e2d4090158000000000000000000,54), (0x106d58acd056b7412d80e3007aab68f6f3e8577ad02dbbe377b585e4dca24eda4f788a486aebf9a1,55), (0x18239a8b1316f775d06ee67ce2335f1b48bc49a,56), (0x9758fa80000000706000000000000000000000000000000000000000000000000000000000000000,57), (0xbd14c20050e0025565bd45d01b2b5c0022f5d10f2c,58)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v311 : ℕ := Short.expand stream stride rawCell3746
noncomputable def rawCell3747 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 2367)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3435 : ℕ := Short.expand stream stride rawCell3747
noncomputable def rawCell3748 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 2385)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3436 : ℕ := Short.expand stream stride rawCell3748
noncomputable def rawCell3749 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xdaf57a1914aaae7dae73be8e0d000000000000000000000000000000000000000000000000000000,37), (0x17638e9859003da0001ab1ad4bc5f97e81ece77586f2335f81af6e94ee9d9f058ef06a85a4a1b390,38), (0xbb200d16e3322fcce591c864760787a207878014cc2cd696e999f77f4072f2018ab11aad80560167,39), (0x683,40), (0x38d0998000005f7e4c00000000000000000000000000000000000000000000000000000000000000,42), (0x3a0af725073890dd08a8417e03a2e2cc1,43), (0x26000000000000000000000000000000000000000000000000000,44), (0x1300000000000000000000000000000000000000000000000000000000000000000,57), (0x4d824b002000e920b8c8f430f8e0000000000000000000,58)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v312 : ℕ := Short.expand stream stride rawCell3749
noncomputable def rawCell3750 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 2367)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3437 : ℕ := Short.expand stream stride rawCell3750
noncomputable def rawCell3751 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1075)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3438 : ℕ := Short.expand stream stride rawCell3751
noncomputable def rawCell3752 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1067)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3439 : ℕ := Short.expand stream stride rawCell3752
noncomputable def rawCell3753 : ℕ := by
  run_tac
    let w := short (thin 10 0x1b28a19e1eae121d7270dacd1020d51b41a4a616b4c106a9b600a610a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3440 : ℕ := Short.expand stream stride rawCell3753
noncomputable def rawCell3754 : ℕ := by
  run_tac
    let w := short (thin 10 0x1caca19ceeae389d72243acd1ee0d26d0baa3682a9c42ea98200d36c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3441 : ℕ := Short.expand stream stride rawCell3754
noncomputable def rawCell3755 : ℕ := by
  run_tac
    let w := short (thin 28 0x18829016c815bc8ae3959496ca2a50c885451f552b9eaf399d7073bab4f0f5d1d66a7156d4a229a88e275b090ead386d5a7ec2e11ee0ba2040f4da15346d04d29859d1f41b4f482745305138852d30401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3442 : ℕ := Short.expand stream stride rawCell3755
noncomputable def rawCell3756 : ℕ := by
  run_tac
    let w := short (thin 40 0x5cd2a016c829bc8ac3959576ca29432081e1910955fa1d3b8d4628fac818354813eb236ad70167ab43375c8506a2573d7c733abce775b1e1eb03acd462adab44535c1c4ea8121d5a70daf4fd853502c039b980c8f70491020bcefc0947783734900a8da012530aba3e8029e900e8a605a710a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3443 : ℕ := Short.expand stream stride rawCell3756
noncomputable def rawCell3757 : ℕ := by
  run_tac
    let w := short (thin 10 0x1bc8a19cceae156d72229ace6ae0d521c1aa3882b47d0693d200d14c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3444 : ℕ := Short.expand stream stride rawCell3757
noncomputable def rawCell3758 : ℕ := by
  run_tac
    let w := short (thin 35 0x3105098c4ae05b2046f22b6e56559b28a68c821586441557e82851f5a9b56b80cdd4a141a895cf599ccea939dd70787ac4eb35a0ab6a2114d58713a98487559c36ab3f614f35706277e0da3bc139a48294870628e208a6d0aea3681694c2ae8fa0e27a401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3445 : ℕ := Short.expand stream stride rawCell3758
noncomputable def rawCell3759 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 2366)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3446 : ℕ := Short.expand stream stride rawCell3759
noncomputable def rawCell3760 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1076)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3447 : ℕ := Short.expand stream stride rawCell3760
noncomputable def rawCell3761 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1080)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3448 : ℕ := Short.expand stream stride rawCell3761
noncomputable def rawCell3762 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1084)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3449 : ℕ := Short.expand stream stride rawCell3762
noncomputable def rawCell3763 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xedca9e1111ef7c7c94de7c0407000000000000000000000000000000000000000000000000000000,37), (0x701ddca2b706d8d0000e8b305d076c36a7e940145e33cdd4ed383ca1bd169a7093e8bb3057df4e49,38), (0x8dce04d1d95db89113d3ba89d002b8b2cd3b8019ddb47831c3f0c5b5e68ec301daa7a60a68790191,39), (0xb83,40), (0x83331b00000335d16c00000000000000000000000000000000000000000000000000000000000000,42), (0x140d35340797a1adab4341578113a3982,43), (0x1a000000000000000000000000000000000000000000000000000,44), (0x500000000000000000000000000000000000000000000000000000000000000000,57), (0x3f814789ed49fd45dbd0008f000c08340048d2995ed5a8000000000000000000,58)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v313 : ℕ := Short.expand stream stride rawCell3763
noncomputable def rawCell3764 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 2367)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3450 : ℕ := Short.expand stream stride rawCell3764
noncomputable def rawCell3765 : ℕ := by
  run_tac
    let w := short (thin 35 0xff928851cae3791446ed2b65a0558ac4a6bd59555d3414dba8285835a859eb87f440afcc808e67599d66a9156d70229ac4e5b5a0876a215fd58251a9a2f50587beab94180f3ab0611be0dd443534688294370628d608d1f40e4f481745302e9de0e2a8c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3451 : ℕ := Short.expand stream stride rawCell3765
noncomputable def rawCell3766 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 2358)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3452 : ℕ := Short.expand stream stride rawCell3766
noncomputable def rawCell3767 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x661d799408a12a1309a1c0055a417b4434c4bd061ce0055c5822fa6375136100e0862d540000000,1), (0x1800140,2), (0x200688360cd41b02b8203c10000cd88000a02e1c70137b383c05325d40000400000000000000000,3), (0xc84471e97e982a093e9b06d20001a00000000000002a002d40600000001a0010000400001e01ec02,4), (0x96da7997931dca1f2ac8b04743e504d13ae361eed6dcbe2fcfc870e7f4165801ce9b2b40a430334e,5), (0xcf0800a000060008400033c00003a4e032c9cc0002e9dcb3675717273ac87c9bc3984af4dc862185,6), (0xebaf14a8c2921ba6d40a6c003281307a60cf8062e9c9bf4c9,7), (0x90300c8000000050580500d4c64400000000000000000,9), (0x8800000000000000000000000000000000000000000000000000000000000000000000,10), (0xb00abb2cf8184246cee08020000240000900000000000,11), (0xf3330bf0ea5bf9c72ba38bb3140ae5ccc34e9b2b64a9481c0b19c0100000000000000001400e8000,13), (0x197cf880bb4b8383321bec6e7ea5cb24ba2de9e4bc13cabe10e993bd7b9524636d48533df272664c,14), (0x4acf1d7645bd987df8a0367578921188fc770b635aaccf21f54d620c001004800038000006000000,15), (0x70000240003c0000140c00000001ca598d03f36b57126831c76ccf0de0634481389553540d9c611,16), (0xd0fda1ee415ae81edb14b452ddade0952910c3c054dd2078e5650bc7000035800002a00000000320,17), (0xab8009001a002800138003cac1c000c81da32301389cfea61c7476f679c7a8e01d52f4d87d626cca,18), (0xa080cc41d726807703bb0100b58014068a7b00006801c045c004c1b500c207100f4dd80410205f40,19), (0x40002400380006520d036020000855781f9e2620ca6aaa6df188c55faeda7bf45cd16c4994400,20), (0x4281c020207838803004a80675d8607a81b03ee05b00a058c078320ea40b04ca62d4400000080014,21), (0x3323a1e951f00844358ae7aedccfdcca8043bc00e4c40031c00528604b809025403f00ed00400ba0,22), (0x5ea280dc0baa030479a5c5ce378413a803a0cbcf63de26bd715d74d7631eac64c4971b38ca108f2,23), (0x201b00180000c9ccea0d000098000ed0000000a044000011180a3d97019,24), (0xb854a3cd8bf1aa0068815d04acede0e8005000000000048002002110ee5307400a82400001803000,25), (0xacc1282a7d3a120bef2a4726b668003f80aae0159493a1e5e7b31287e4f6dc9e22e5fce470d819ae,26), (0x497b390a595b33473a1ebc1514884678ddeb0217c70084e873a47d26e006a2c0e1c8f695211e4c28,27), (0x8f6913e6a6cee567a01a0643e06e4c056408b8145fbb4dcf80056e07fa4a04300202b2ebd4a2bd43,28), (0x4c1d54647a453270199691d640f1580e9e28f5efe062b63a7edcef824d817af25b4ee1b4860d51a8,29), (0xb1bc40f74ebcefaa04f8c2fc483ab962dc9e75ec357d469f0b2a1f085cc6723d4a7515721d06218d,30), (0xeac7c8897d93723ea2d26a44404171d48b6904bcae37400c0a80a77bd2be45a7f2ca5c0d8eb0b83,31), (0xc000b06000e02b4b374f07a3c020009c5de9184b07a22a83747180091300379f6b94c7c8e7a4547a,32), (0x3a048003000000001a0034550d8070000100000300002416002808800900000002800008005400,33), (0x6000e000006c00001ae0000102c0020000a0340000060200088000301a0034006001578000703a4,34), (0x7000000000001e000220e001602400c941b0000040000280000101d002a0b8005,35), (0x6ae0055398000000000000000000000000000000,36), (0x1335b95d351f3167d615497a03000088000000000006c00000000000000000000000800000000000,37), (0xa9e06db62702c6f00008d191b2f2e8c487c6ecd8461d6e7a5783bb19cd853b0cacd93e8d83c1ba4a,38), (0x719204a1cb590886a05ace3ab3e14f09eae080134bbdb147c81964af34bc4cc1690077063b2501a6,39), (0x5fb8d0e69619c0081ceca27e6cf1e296a8993553689a7a22035d06df9ac5e5f1c1bde1f7ac9dbc6,40), (0x9bc0b93a10b089417b1681912974a1de86a6fa744752388bd15257c05eed126545795f62b7955a,41), (0x38000341f6f767d80b5afa8dc45261cfad8cec3917ca3da7706160d7798ed5671468d9ae468978,42), (0x25456abc56349e4801e6894f1247143887dc14f51a66589400001800015950ec5f8002000000000,43), (0x1df3e99c957040005c0300000001607a6d5178e9939193042298483eee6dcdf7bd6f0a2989a80000,44), (0xdd154ab31a91131228a81af43c696175605735aee8ddaef8490496b3b2f5f001a8e798d842705fa6,45), (0x505e3963c821df64f2be41aa9bef07a8ee74f176ebcb1e43c9c34e6274c9940d26c8ae7c14eab5e1,46), (0xb809d6c661142c06c9b89204347952ebdae1f756e5cafcb047ac947e1fdaa0c10be6a2a5b8a5829c,47), (0x580504c080101e059f8e7a1d79a2031e617dabe4dd0e9e2c9c00078a0321a1499e98ea914f831b0,48), (0x6c0e084a0dce60010005801605400edca021800f000080262cf080000a000040b180004c0502810,49), (0x1037658e06061fbee5d6a00730281c6434080203001342cafd6180478060dc2260080bb800201180,50), (0x902b271460ae2cc4cf52aa72245a04ba02da49809dadb7d5c4d93800a484283d6985da5cc80f0e23,51), (0x7bb7cb10d3845ae655503568eef24878c6a4a9f0a0fc1228f79cc99f09c55001d9645068e23a8ce5,52), (0xd9c254e4cf1d737c52537a330962cc3c6cfc3794ad0eb9922f268aa4e07d9809c6522aea5c6441cc,53), (0x4e17cde3371ce651b11e612a85c0f4d834aaf2f192f276be07da74b19090bea8a3bf2b0a7cd2bcbc,54), (0x80cf98711cae2bb1abc93815dd5ccf7d5650146006a9ab324d142dc7ebab951383936331fd0bdcaa,55), (0x7b6d12a6718be97c8672c8a2686222d40d6431d26e990496836c327796c632356ba29c5c881eb201,56), (0x377087e1c055a560737e36cefb31c4330f5c853670c6ecd957deb1a22510df5ba9bc3946173833d1,57), (0x5d7400000ce74e886600000e0551a000e0077000080116e92a80ad4a000c8a1346033,58)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v314 : ℕ := Short.expand stream stride rawCell3767
noncomputable def rawCell3768 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 2367)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3453 : ℕ := Short.expand stream stride rawCell3768
noncomputable def rawCell3769 : ℕ := by
  run_tac
    let w := short (thin 10 0x1bb4a19d66ae10ed722bface7560d50dc1aa3582b4ef06954600d13401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3454 : ℕ := Short.expand stream stride rawCell3769
noncomputable def rawCell3770 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x6b0689fa03d1b63f2f8bb3c47a996b3cbdaf9714f2024cec027302b2952bbe97c2aabe45e000000,1), (0x700360,2), (0x1c1ae0360d280401f1203401b82e0500004f67444e621c8e6f26349cc0005c00000000000000000,3), (0xa58b431ead501409507d00480000c002400000000000006f4070120000090010006c000036075c11,4), (0x64e4fc5057189b1c38e4327a86bca16f8e896a3c246614e54c0b0f4ea815a8006a4415b9c6c06428,5), (0x7c320cf76006800c4a608f00000120580aabab1a09efc4e5105b6bea9367c854ef0e53ca08cd66b4,6), (0x5ecd40dcb8d5781ceaa8440007dc1600d207bc01acc6d67411,7), (0x302e0d0000000030301505de99e000000000000000000,9), (0x5000000000000000000000000000000000000000000000000000000000000000000000,10), (0x1017a7d8b385d9c22380283c000260025270000000000,11), (0x606e30030c65772be199ccc4cdca211b8aece7c83bb922b80cee4000000000000000000780008000,13), (0xa91b18004da20e7ca3a65a49de4d055ee49aead1793b6b3240387d5b05dc7cefca6fa15093e485bc,14), (0x644fd7a6a68d94654aae9303b8e679005d94fb99d6c946c96113e404001406000054000012000000,15), (0x480006c000700000180400000000ae9e818cd3676fac9551b63e54ac4e123c926cc6305bc13d5e9,16), (0x312b2b12935a60cde034a8384ea612d396942430baf75d3b2997127b0000a38000026000000000c0,17), (0x7ac00b80120016002c80026e38c000b470e4a198291f8f1e6dca9c30df4ddb2ca92cfb51af12ae04,18), (0xf8188fbd7dac0fc01ec00c07b800306f2ee6400480160216006016c01300160051de50629d071c0,19), (0xc79a90014005c00000a08032050015016a980e845ed001f2613cb4f1609554a772700a578a2b27a0,20), (0x7180406180880600101bb0168648c0bc80d01c007280702b00c832099818c31e66f800000002000b,21), (0xa19b44a6de9f2b8bd6078576df45e14c12b140035040035a0051c0004c000243051e05ec1401800,22), (0x50b12935c28161588128330d5e841634daa85a10218a44ca0999f0ed928b4497b81eb4870dd5fce,23), (0xc000000000000000000000000000000000001c03800f00db1a66955003,24), (0x76cb35a52b74c712b4b6a2c1dc794e58000000000000000000000000000000000780000000d00000,25), (0x4c3a6a9d48802203ce4cc97c020500af01e0a801bdf704fa8f0904cd1e7eb92c93d69d918a4e1a7e,26), (0x43217b82359d1b7538b7f4e97031435d1fae623dd08cd125a57a59d9d08d4e9ac0ea6c826775da11,27), (0x31dacf1a6a95480a0bc401f60007c6000201100e51224ee25b05320090790598048301367d64d3dc,28), (0x6b6b9e66d194eb005b7418381d4c2dd51946a7638ed0d5a6382dde5699588698c434fe20d0ebd647,29), (0x306a19c192978125711677047077432269151fe95161306498337bf1396f11a1cd0149421308df5,30), (0x7cb44dc376ac6cfce389e4597122863e6780178270882dab4ab8000000058e45088df91f7c08470a,31), (0x540000115f708b03911035004e60d923837e83932c17e68c07f20044f5ad9d733a3c20ab15,32), (0x68000000000001e00000000000000000260000000000600000d800000000002270000000000,33), (0x800001000000000000000000180000000000e00000000000000000018000000280000000000205,34), (0xc000000000000000000040000014000001c0000000000d0000000140000028000,35), (0x238d5d8c2d000000000000000000000000000000,36), (0xc0000000000011400000000000000000000002600000000000,37), (0xc38c00000000000000000000000000003a0b0016bb01050ca8f7a89a1b456d000000000000000000,39), (0x2400ea73afd98fc34e3ed9d0203dafd457634e2ed740330cc898dd251df89a8cff1b16bec0208c3e,40), (0x152c310d605902372b7756e8d3784b69f5dd699c9a1e90d93d344fd1a0ab5df44347190b8c711caa,41), (0x320000054c995d1000000159df2374400000000000000000000005cb0821f40327328d53821b22,42), (0xc238f3147028a076a9408a2176addb727a5b3cc18d9a56f440000120000b1b9d3e8c006000000000,43), (0xdebcd0dccc1da28cc0081dc938e7a0000000001373cdc996bd25b525db7390404a23170aaf96792d,44), (0x397bd8f3b8947a6c6d6462461ee5175db14cdbd8a910b75da19444dc11196efc247a0ada2ded3eda,45), (0x479c553a960a19cc05537eac37cf1b437b1b85f2461a5d32d5f20849120109f4b5877416652d8fb7,46), (0xc0795ee363aa0840f0ed1cb7bd9767307b8e26cc8631b9354a188bc1a5ac6b5538d9449a1bd769d8,47), (0x4404064100041002899c237023a6d7f936df1a5d1f7eb74513e9fc5eaeabbf539365d819e7c488e,48), (0x4c0388afdab160044001800303c00a88276e400e80008004d7e620003a000080320000740f02811,49), (0x86ac52479cb8f9e5ab0f028d03c0b97500403c500323c30a92900d5004095584058188001e07720,50), (0xf38965bbac3dc2e2f0aaeecc8842a62b263d40d13b0499720de2907a20a8c36d14a4e2e02f42482d,51), (0x6154787b47587aed4ca4c438ba64596428ad2198eba560258654e43499e1104c91ca453baf712f85,52), (0x1c8e40d16cade866c04966693137d6945205016d9e5105457b65b6971895a2e65ab0c889e8b2d2ab,53), (0xbfa47bd7dc5a382d3b4505c5751d1ce1a73bd22ae538aef3c854b508d28566e089328f3871d2308a,54), (0x468f4f3ca9cad695d01e9322f7a235f93d950131b5850a2b5c99c4c818b6abba1d0043da10f1af1,55), (0x677da2053ad3206a1d22a3b4b9b74edcd7ecd8a2e8786b0a07ece519a36fc893ac1abceb8ce40041,56), (0xcb83bd80000000c06c7858e4cf58bc5da57a1c3e2d6a5a79061edbbe07331c7bb4b0f4cb5e99db1a,57), (0x3a2360200000046989729e00000b012d405d2005de003b876cb76701cb508006ba77b1417,58)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v315 : ℕ := Short.expand stream stride rawCell3770
noncomputable def rawCell3771 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2298)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3455 : ℕ := Short.expand stream stride rawCell3771
noncomputable def rawCell3772 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1824)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3456 : ℕ := Short.expand stream stride rawCell3772
noncomputable def rawCell3773 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1827)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3457 : ℕ := Short.expand stream stride rawCell3773
noncomputable def rawCell3774 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1830)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3458 : ℕ := Short.expand stream stride rawCell3774
noncomputable def rawCell3775 : ℕ := by
  run_tac
    let w := short (thin 10 0x246ca1a316ae24dd72433acd6220d0050ba02c16a0562e9a22008310a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3459 : ℕ := Short.expand stream stride rawCell3775
noncomputable def rawCell3776 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1834)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3460 : ℕ := Short.expand stream stride rawCell3776
noncomputable def rawCell3777 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1838)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3461 : ℕ := Short.expand stream stride rawCell3777
noncomputable def rawCell3778 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1906)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3462 : ℕ := Short.expand stream stride rawCell3778
noncomputable def rawCell3779 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2063)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3463 : ℕ := Short.expand stream stride rawCell3779
noncomputable def rawCell3780 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2067)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3464 : ℕ := Short.expand stream stride rawCell3780
noncomputable def rawCell3781 : ℕ := by
  run_tac
    let w := short (thin 10 0x23d8a18fc6ae226d7245bacea2e0d2d941a5d982a0622e97f6008200a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3465 : ℕ := Short.expand stream stride rawCell3781
noncomputable def rawCell3782 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2090)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3466 : ℕ := Short.expand stream stride rawCell3782
noncomputable def rawCell3783 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2094)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3467 : ℕ := Short.expand stream stride rawCell3783
noncomputable def rawCell3784 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 3719)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3468 : ℕ := Short.expand stream stride rawCell3784
noncomputable def rawCell3785 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 3725)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3469 : ℕ := Short.expand stream stride rawCell3785
noncomputable def rawCell3786 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 3742)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3470 : ℕ := Short.expand stream stride rawCell3786
noncomputable def rawCell3787 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 3746)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3471 : ℕ := Short.expand stream stride rawCell3787
noncomputable def rawCell3788 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 3767)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3472 : ℕ := Short.expand stream stride rawCell3788
noncomputable def rawCell3789 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 3770)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3473 : ℕ := Short.expand stream stride rawCell3789
noncomputable def rawCell3790 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x6df08b80000000000000000000000000000000000000000000000000000000000000000000000000,58), (0x8fe178ea09bcf16cd,59)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v316 : ℕ := Short.expand stream stride rawCell3790
noncomputable def rawCell3791 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2280)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3474 : ℕ := Short.expand stream stride rawCell3791
noncomputable def rawCell3792 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1811)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3475 : ℕ := Short.expand stream stride rawCell3792
noncomputable def rawCell3793 : ℕ := by
  run_tac
    let w := short (thin 10 0x24d0a190ceae288d728d7acd8f20d34441a06216a13a2e828850a890a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3476 : ℕ := Short.expand stream stride rawCell3793
noncomputable def rawCell3794 : ℕ := by
  run_tac
    let w := short (thin 10 0x253ca1926eae45bd72511acd7d20d0158ba68882aa582e8274508510a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3477 : ℕ := Short.expand stream stride rawCell3794
noncomputable def rawCell3795 : ℕ := by
  run_tac
    let w := short (thin 28 0x3eb29123651633cae4a79499342a4731ad5a4f552316af238d7049bab48675d2236a7272d4a4b3a8916f5b1446ad46bd5b4a70617d20bb1e40f02b152d1104c188598118bb65382609a2d14b05284e8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3478 : ℕ := Short.expand stream stride rawCell3795
noncomputable def rawCell3796 : ℕ := by
  run_tac
    let w := short (thin 40 0x892d6123652a33cac4a795793429501281ce63593436bd73ad46d27ac9cdf54b896b21f8d70373ab489b5c916ea2462d7c471abc9375b10ceb0446d464e5ab49675c22dea8288d5a8d7af694e032d94035d980cbe90498f20b8188a95fd836080289a22010310ab023142ca700c13455a960a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3479 : ℕ := Short.expand stream stride rawCell3796
noncomputable def rawCell3797 : ℕ := by
  run_tac
    let w := short (thin 10 0x233ca191c6ae272d724b3ace9ce0d2f6c1a61382a0462e994e008268a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3480 : ℕ := Short.expand stream stride rawCell3797
noncomputable def rawCell3798 : ℕ := by
  run_tac
    let w := short (thin 35 0x7d650a3d8ae48d9448cf2b729e55a4d0a6c04a15398d54d0daa9a4f5a8fc6b8226d4a45ba8918b5991c6a924dd70433ac511b5a1396a2259d588b7a98a2355a35eaba5380f4e70600c45dafec13040168bdb06184e088158ae6888160c42ac08c5e329c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3481 : ℕ := Short.expand stream stride rawCell3798
noncomputable def rawCell3799 : ℕ := by
  run_tac
    let w := short (thin 10 0x51d019cf6ae425d72b13ace83e0d542c1a4d016aa9e2e94e850d318a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3482 : ℕ := Short.expand stream stride rawCell3799
noncomputable def rawCell3800 : ℕ := by
  run_tac
    let w := short (thin 10 0x1f5ca1897eae3ecd7284bacd2c20d538c1aa8582aa722e953c50a9d0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3483 : ℕ := Short.expand stream stride rawCell3800
noncomputable def rawCell3801 : ℕ := by
  run_tac
    let w := short (thin 10 0x1f84a18a4eae3fad727d9acd3ca0d54641aa7182ab422e94e450aa78a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3484 : ℕ := Short.expand stream stride rawCell3801
noncomputable def rawCell3802 : ℕ := by
  run_tac
    let w := short (thin 10 0x589019c56ae5b5d727f5ace86a0d2868baa8c82b4ca2e968450a9c8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3485 : ℕ := Short.expand stream stride rawCell3802
noncomputable def rawCell3803 : ℕ := by
  run_tac
    let w := short (thin 28 0x294290eec515dd4ae0b12097e12a41b5ad412b551c4eaf128d70715ab45275d1c1ea73bfd4a2cda896d75b1fd6ad3ecd5b33506286a0ba7940f50d15351904e9c609a7e0bbab482751b05299452ad08a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3486 : ℕ := Short.expand stream stride rawCell3803
noncomputable def rawCell3804 : ℕ := by
  run_tac
    let w := short (thin 40 0x6512a0eec529dd4ac0b12177e1294c3481c36b590056bd054d46095ac8c7b5485a6b20c3d7017bab4e8b5c895ea2389d7c251abce2b5b0a4eb0383d4677fab459b5c2daea83fad5a7d9af666a03508c034e480d4350493ca0ba790a9a928374dd00aa3201538c0b4fc14356900ea3605d328a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3487 : ℕ := Short.expand stream stride rawCell3804
noncomputable def rawCell3805 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d7ca187beae146d727cbace7da0d2acc1aa1682b51b06aa6e00a698a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3488 : ℕ := Short.expand stream stride rawCell3805
noncomputable def rawCell3806 : ℕ := by
  run_tac
    let w := short (thin 10 0xc20a1c5ea0e166d7228dacd3260d29f41a55982b56906aa3600d4dc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3489 : ℕ := Short.expand stream stride rawCell3806
noncomputable def rawCell3807 : ℕ := by
  run_tac
    let w := short (thin 10 0x1dd4a18946ae3bfd722cdace7020d54741a53e82a9f82eaad200d46c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3490 : ℕ := Short.expand stream stride rawCell3807
noncomputable def rawCell3808 : ℕ := by
  run_tac
    let w := short (thin 28 0x8189505a0515cb8ae3ba9493082a507c8540df550ab6af10ed70251ab62f50d1d86a7383d4a2e5a88eff5b0b36ad146d5a7650627020ba64c0fa8e812a7d04d56609a928bb01c1674d30513f052d5a401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3491 : ℕ := Short.expand stream stride rawCell3808
noncomputable def rawCell3809 : ℕ := by
  run_tac
    let w := short (thin 10 0x1be4a18afeae172d7273face82a0d2a8c1aa2682a0382ea9a600a5a8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3492 : ℕ := Short.expand stream stride rawCell3809
noncomputable def rawCell3810 : ℕ := by
  run_tac
    let w := short (thin 10 0x1cb8a18876ae383d722e5ace8120d53bc1a55182aa4a2e807050d34c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3493 : ℕ := Short.expand stream stride rawCell3810
noncomputable def rawCell3811 : ℕ := by
  run_tac
    let w := short (thin 28 0x1d5290dda5144b10e3971496f92a5098854edb551d66af396d7021dab457f5d2c8ea73b0d4a81fa88e0f5b0b96ad39fd5b1b90628120bd0540fa77812aa304e89a09a898bba9f82698c2d14945280e0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3494 : ℕ := Short.expand stream stride rawCell3811
noncomputable def rawCell3812 : ℕ := by
  run_tac
    let w := short (thin 40 0x5ba2a0dda5284b10c3971576f92942c681e1310954321d160d4676dac80df54829eb2057d706c5ab42e35c8576a23acd7c72dabc43b5b0afeb0591d46761ab503f5c1c1ea8172d5a73faf63720324140349780d40904a82a0bce04094c98373ed0095460151340b51314353f00d31855a928a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3495 : ℕ := Short.expand stream stride rawCell3812
noncomputable def rawCell3813 : ℕ := by
  run_tac
    let w := short (thin 10 0x4b1019cb6ae3b0d7281facd1b45d52141aa4882aa262eaa7e00a630a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3496 : ℕ := Short.expand stream stride rawCell3813
noncomputable def rawCell3814 : ℕ := by
  run_tac
    let w := short (thin 35 0x3aa50982cae37694412c436e5c559be4a68b1a1584c41550c828edb5a82beb80b8d4a15da88eb3599cb6a910ed702bfac56475a1d86a240fd58707a985cb559cfeab8dc80e8da2e27020da64c139f682948506292208d3bc0e55181744d02d44c5e54fc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3497 : ℕ := Short.expand stream stride rawCell3814
noncomputable def rawCell3815 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 2358)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3498 : ℕ := Short.expand stream stride rawCell3815
noncomputable def rawCell3816 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1065)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3499 : ℕ := Short.expand stream stride rawCell3816
noncomputable def rawCell3817 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1066)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3500 : ℕ := Short.expand stream stride rawCell3817
noncomputable def rawCell3818 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1072)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3501 : ℕ := Short.expand stream stride rawCell3818
noncomputable def rawCell3819 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d28a19c36ae12fd7273dacd1a20d536c1a4c216b4e306aa1600a680a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3502 : ℕ := Short.expand stream stride rawCell3819
noncomputable def rawCell3820 : ℕ := by
  run_tac
    let w := short (thin 10 0xcd8a1890eae149d7225facea21ad53041aa6d82b51906a9c600d42c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3503 : ℕ := Short.expand stream stride rawCell3820
noncomputable def rawCell3821 : ℕ := by
  run_tac
    let w := short (thin 10 0x1dd8a19c4eae38ad72293acd1be0d2710baa6082aa1a2eaa3200d38c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3504 : ℕ := Short.expand stream stride rawCell3821
noncomputable def rawCell3822 : ℕ := by
  run_tac
    let w := short (thin 28 0x84a950e56514b40ae3bb1493362a50c4855e11051ceeaf156d70713ab44875d0876a7128d4b17a808e2b5b0a4ead12fd5b28f0611be0bd4434f4e21534c104e9b609d4741b53e826ab305143452d46401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3505 : ℕ := Short.expand stream stride rawCell3822
noncomputable def rawCell3823 : ℕ := by
  run_tac
    let w := short (thin 40 0x1ba2a0e56528b40ac3bb15733629438081e189093a721d060d46f0884815354bdea120cdd70fe883430f5cc0ba0239dd7c2adabce275b090eb010ed46251ab62f50c1c56a8149d5a25faf651e034efc0347780c8df04aa21abd08c094e483698f00a98201536c0ba8e802a7d00d56605a868a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3506 : ℕ := Short.expand stream stride rawCell3823
noncomputable def rawCell3824 : ℕ := by
  run_tac
    let w := short (thin 10 0xac4a188a6ae8bd4321efacd25e0d27a41aa2982aa7d06956600d0b401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3507 : ℕ := Short.expand stream stride rawCell3824
noncomputable def rawCell3825 : ℕ := by
  run_tac
    let w := short (thin 28 0x7fc950de4515bb4ae1681492b12a4ba6854583551cceaf3acd702adab44535d1cb6a710ed4a2bfa884a35b45ea0d0f7d5b28306120a0ba4bc0fa3e8129e904e8a609d3bc1b55182744d052a3a02a9f401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3508 : ℕ := Short.expand stream stride rawCell3825
noncomputable def rawCell3826 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1068)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3509 : ℕ := Short.expand stream stride rawCell3826
noncomputable def rawCell3827 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1077)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3510 : ℕ := Short.expand stream stride rawCell3827
noncomputable def rawCell3828 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1081)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3511 : ℕ := Short.expand stream stride rawCell3828
noncomputable def rawCell3829 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1085)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3512 : ℕ := Short.expand stream stride rawCell3829
noncomputable def rawCell3830 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1088)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3513 : ℕ := Short.expand stream stride rawCell3830
noncomputable def rawCell3831 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1096)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3514 : ℕ := Short.expand stream stride rawCell3831
noncomputable def rawCell3832 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1100)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3515 : ℕ := Short.expand stream stride rawCell3832
noncomputable def rawCell3833 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1535)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3516 : ℕ := Short.expand stream stride rawCell3833
noncomputable def rawCell3834 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x26b63ae491906c20f58806c60e000000000000000000000000000000000000000000000000000000,37), (0x3a60220b4906d6f0000814a9442228d322590f4e29e73864aae74c304d0af6ccacd93e8b74abf969,38), (0x7b7c098c33c90fd9c75d110f853c80942219000accbbd6a0c6be563d86491b4087d681dcda178301,39), (0x6371,40), (0xc811d900000713811c00000000000000000000000000000000000000000000000000000000000000,42), (0x2a0bee4e015f3e91f9b98109031ce4a83,43), (0x20000000000000000000000000000000000000000000000000000,44), (0xf00000000000000000000000000000000000000000000000000000000000000000,57), (0x8c5807824002480bc8a7916e1bf70f201da0026a003c0042e0468ade8e72b8000000000000000000,58), (0x196929a77f7bbb8b99aae9a1aa0be14c69f7212f0bb086bc675993355647104caf1e3ab85,59)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v317 : ℕ := Short.expand stream stride rawCell3834
noncomputable def rawCell3835 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2276)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3517 : ℕ := Short.expand stream stride rawCell3835
noncomputable def rawCell3836 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1814)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3518 : ℕ := Short.expand stream stride rawCell3836
noncomputable def rawCell3837 : ℕ := by
  run_tac
    let w := short (thin 40 0x1b72a05a0529cb8ac3ba95730829431081e0f90939321d78440606fac812b54bf42127f4430171ab42f75cc0e202156d7c21dabc4a35b45ea103b0d46707ab45cb5c1dfea8166d5a28daf4eca03237c03a8868d3810493260bd0d4094f28369610094fa012acc0b52514203828e9a605a7e0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3519 : ℕ := Short.expand stream stride rawCell3837
noncomputable def rawCell3838 : ℕ := by
  run_tac
    let w := short (thin 10 0xb40a18ab6ae128d7317a84d20a0d51f41a4f482b51d0694fa00aacc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3520 : ℕ := Short.expand stream stride rawCell3838
noncomputable def rawCell3839 : ℕ := by
  run_tac
    let w := short (thin 40 0x1452a0de4529bb4ac1681572b1294f5651d74d0936ea1d147d462c1ac9e1104bb8a120b3d700afab5fd10cbf3202399d7c759abc55b5b08a6b0396d4621dab457f5c0946a88bd41a1efaf65060323dc0344080c90504925e0ba37c09a886b68d10093d201514c0ba77802aa300e89a05d47401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3521 : ℕ := Short.expand stream stride rawCell3839
noncomputable def rawCell3840 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x6f0bd3c1d6f07270d334014603800000000000000000000000000000000000000000000000000000,37), (0x5dedec5d1100b2b000188909351aebb6a056ca83935fcf10f41bd4e5dcb1f73d30c5dabef270e52d,38), (0xc56c026ef40b104108e249ce6d9b56a00ad2800eee177be3b6cce5d9e08d338064b9fec33b648178,39), (0x6450,40), (0x53fc18000007b0aa9000000000000000000000000000000000000000000000000000000000000000,42), (0x3c00e8020083e43d2095813f03d389ad0,43), (0x12000000000000000000000000000000000000000000000000000,44), (0x1b00000000000000000000000000000000000000000000000000000000000000000,57), (0x7a9008018004d603a64db1aebf4ca1e00a30010300000240c01468ac1d9178000000000000000000,58), (0x15044d86a9eeea5dc776dad2bc7a8b04f5b55b5b5393c3ba1370de70da00f35564710433aa83efc2,59)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v318 : ℕ := Short.expand stream stride rawCell3840
noncomputable def rawCell3841 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2271)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3522 : ℕ := Short.expand stream stride rawCell3841
noncomputable def rawCell3842 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1806)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3523 : ℕ := Short.expand stream stride rawCell3842
noncomputable def rawCell3843 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x9c09e6a9746f6c0933d965606000000000000000000000000000000000000000000000000000000,37), (0xf046012fa7050da00008802e606ba261eb22680d1d00e512fc5cad3226d544065e2e8fc6cde34821,38), (0x260a019226bb092bb60126a6ba980b8d7b9700142b30b0657941ef1678d6258088fb794e7a3f01f2,39), (0x3d3e,40), (0x2bf5de000000a2a6f800000000000000000000000000000000000000000000000000000000000000,42), (0x3006154e0140ccd55d68015c83c7c0e94,43), (0xa000000000000000000000000000000000000000000000000000,44), (0xd00000000000000000000000000000000000000000000000000000000000000000,57), (0x3360d8160038a0954e5513994b29e380b500364003a0eeb203f18452c6ca8000000000000000000,58), (0xcfae0e7477c408e0e87206cb10e80b2923a56dd050f027dd2b9d917dc4e06f88fe178ef4d46cd05c,59), (0x6c8d,60)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v319 : ℕ := Short.expand stream stride rawCell3843
noncomputable def rawCell3844 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2262)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3524 : ℕ := Short.expand stream stride rawCell3844
noncomputable def rawCell3845 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1801)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3525 : ℕ := Short.expand stream stride rawCell3845
noncomputable def rawCell3846 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xf5a596706f093da4b464197c0e800000000000000000000000000000000000000000000000000000,37), (0xb373c80e1b079870001a45cb218a0a7a3aaa98b7dfba9bea84b1a5b0aeb295f6e21b2bf6f4fa82a1,38), (0x942a03226bd19e075ac708730b3bdb4e572200074e25c14a5babec67cc8fbe4084165762eeeb0265,39), (0x74eb,40), (0x485d77000001a623d000000000000000000000000000000000000000000000000000000000000000,42), (0x120cef5d014a3700d75d80e283854f961,43), (0x2a000000000000000000000000000000000000000000000000000,44), (0xe00000000000000000000000000000000000000000000000000000000000000000,57), (0xba6a01820001e4008ab840903b4c2940224002e7001809c600c61852bc0f98000000000000000000,58), (0x6db004aecb1deac99db896931548585b90978d0c3aa210955e583c2df500cf18eb3ecb10f9a5c848,59), (0x3ee0298,60)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v320 : ℕ := Short.expand stream stride rawCell3846
noncomputable def rawCell3847 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2265)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3526 : ℕ := Short.expand stream stride rawCell3847
noncomputable def rawCell3848 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1443)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3527 : ℕ := Short.expand stream stride rawCell3848
noncomputable def rawCell3849 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x171701efcfd6cc888333cc6405800000000000000000000000000000000000000000000000000000,37), (0x67036ecf4102eab0001df575e362a36816f3a197b879d7f4ec9ee90448567db093e8bb34ec5516a6,38), (0xeb220e4bcaf65fad89c1eab0a2944503a15b00082ad135b1052e33d6b0b415007c8d8f21750303b3,39), (0x1ee5,40), (0x7463238000008c0b6000000000000000000000000000000000000000000000000000000000000000,42), (0x2001188e007297152aa101b500b80cf3b,43), (0x38000000000000000000000000000000000000000000000000000,44), (0x1000000000000000000000000000000000000000000000000000000000000000000,57), (0x7020002f8055a7184edb8ebbb703820027000360f21e0bbb90f6f7200000000000000000000,58), (0x146a06c53a2a5d92e5349bf18aa06cef5916ea8bcb8f7e5e5a2362aaa260c8000000000000000000,59), (0x1d11c1788008,60)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v321 : ℕ := Short.expand stream stride rawCell3849
noncomputable def rawCell3850 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2258)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3528 : ℕ := Short.expand stream stride rawCell3850
noncomputable def rawCell3851 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1439)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3529 : ℕ := Short.expand stream stride rawCell3851
noncomputable def rawCell3852 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xaed6a57620e760329b7bcbd000800000000000000000000000000000000000000000000000000000,37), (0x86ae4cdd6606fcf0001e844fad04fe6900fa9ed7e2f37294dccd90351d0236f35326c1760a0798e4,38), (0xaea802011987025c47ceb704e2596de04cb18011e91e3337200cd73755059d00b2362fa7150380e2,39), (0x43b5,40), (0xe8aa370000043bd6d000000000000000000000000000000000000000000000000000000000000000,42), (0x360681ba03305425727cc07a806edd6f9,43), (0xe000000000000000000000000000000000000000000000000000,44), (0x1100000000000000000000000000000000000000000000000000000000000000000,57), (0x70160076a0666461672960a4b881490003800300645c0756336a00e20000000000000000000,58), (0x74ea0d822c276b6bda2dc2fcb8303a2c36d4c6028c9ba39679bb62aaa260d8000000000000000000,59), (0xaa86099011d82ea,60)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v322 : ℕ := Short.expand stream stride rawCell3852
noncomputable def rawCell3853 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2256)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3530 : ℕ := Short.expand stream stride rawCell3853
noncomputable def rawCell3854 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1426)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3531 : ℕ := Short.expand stream stride rawCell3854
noncomputable def rawCell3855 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xb2915c59458ea19484b6bde0b000000000000000000000000000000000000000000000000000000,37), (0x134af293780546e00006e0f3b8b0d1296a16ba714232a3c5591b72e79d968b465e2e8fc7b400b350,38), (0x4956004b140a879d033186d888726ee46ae68011689132ce058421dedab46c410e7186857832017d,39), (0x3b24,40), (0xc2de4100000030b7e800000000000000000000000000000000000000000000000000000000000000,42), (0x220c045b073da5027351002c02d4bef68,43), (0xa00000000000000000000000000000000000000000000000000000000000000000,57), (0x283c002c20dcb048d26aaef8058351002da002a0668e0704263941610000000000000000000,58), (0xa48c040f47d000000346244e0300bc2c28fb2619d8559be2cd5f748be520a8000000000000000000,59), (0x3a3b00480edc1620306,60)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v323 : ℕ := Short.expand stream stride rawCell3855
noncomputable def rawCell3856 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2253)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3532 : ℕ := Short.expand stream stride rawCell3856
noncomputable def rawCell3857 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1423)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3533 : ℕ := Short.expand stream stride rawCell3857
noncomputable def rawCell3858 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 964)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3534 : ℕ := Short.expand stream stride rawCell3858
noncomputable def rawCell3859 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 969)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3535 : ℕ := Short.expand stream stride rawCell3859
noncomputable def rawCell3860 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 973)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t3536 : ℕ := Short.expand stream stride rawCell3860
noncomputable def wireM25R3S0 : ℕ × ℕ := by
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
    let x ← collect [2404, 2386, 2367]
    let y ← collect [3699, 3740, 3764]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM25R3S0 : Bundle.Follows s 32 wireM25R3S0.1 wireM25R3S0.2 :=
  Bundle.follow readyGate3 (by decide +kernel) (by decide +kernel)

noncomputable def wireM25R24S0 : ℕ × ℕ := by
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
    let x ← collect [2090, 1096, 2137, 299, 3704]
    let y ← collect [3701, 3702, 3703, 3704, 3705]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM25R24S0 : Bundle.Follows s 1099511627776 wireM25R24S0.1 wireM25R24S0.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

noncomputable def wireM25R28S0 : ℕ × ℕ := by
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
    let x ← collect [594, 241, 564, 576, 597]
    let y ← collect [3709, 3715, 3722, 3723, 3724]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM25R28S0 : Bundle.Follows s 35184372088832 wireM25R28S0.1 wireM25R28S0.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

noncomputable def wireM25R0S0 : ℕ × ℕ := by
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
    let x ← collect [2404, 2386, 2367]
    let y ← collect [3720, 3743, 3768]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM25R0S0 : Bundle.Follows s 1 wireM25R0S0.1 wireM25R0S0.2 :=
  Bundle.follow readyGate0 (by decide +kernel) (by decide +kernel)

noncomputable def wireM25R9S0 : ℕ × ℕ := by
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
    let x ← collect [2386, 2385, 2381, 2383, 2367, 2366, 2358]
    let y ← collect [3726, 3737, 3741, 3745, 3747, 3759, 3766]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM25R9S0 : Bundle.Follows s 32768 wireM25R9S0.1 wireM25R9S0.2 :=
  Bundle.follow readyGate9 (by decide +kernel) (by decide +kernel)

noncomputable def wireM25R18S0 : ℕ × ℕ := by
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
    let x ← collect [531, 1075, 1067, 1076, 1080, 1084, 1824, 1827, 1830, 1834, 1838, 1906]
    let y ← collect [3727, 3751, 3752, 3760, 3761, 3762, 3772, 3773, 3774, 3776, 3777, 3778]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM25R18S0 : Bundle.Follows s 1073741824 wireM25R18S0.1 wireM25R18S0.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

noncomputable def wireM25R18S1 : ℕ × ℕ := by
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
    let x ← collect [2063, 2067, 2090, 2094, 3719, 3725, 3742, 3746, 3767, 3770, 1811, 1065]
    let y ← collect [3779, 3780, 3782, 3783, 3784, 3785, 3786, 3787, 3788, 3789, 3792, 3816]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM25R18S1 : Bundle.Follows s 1073741824 wireM25R18S1.1 wireM25R18S1.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

noncomputable def wireM25R18S2 : ℕ × ℕ := by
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
    let x ← collect [1066, 1072, 1068, 1077, 1081, 1085, 1088, 1096, 1100, 1535, 1814, 1806]
    let y ← collect [3817, 3818, 3826, 3827, 3828, 3829, 3830, 3831, 3832, 3833, 3836, 3842]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM25R18S2 : Bundle.Follows s 1073741824 wireM25R18S2.1 wireM25R18S2.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

noncomputable def wireM25R18S3 : ℕ × ℕ := by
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
    let x ← collect [1801, 1443, 1439, 1426, 1423]
    let y ← collect [3845, 3848, 3851, 3854, 3857]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM25R18S3 : Bundle.Follows s 1073741824 wireM25R18S3.1 wireM25R18S3.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

noncomputable def wireM25R6S0 : ℕ × ℕ := by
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
    let x ← collect [2386, 2385, 2367, 2358, 964, 969, 973]
    let y ← collect [3736, 3748, 3750, 3815, 3858, 3859, 3860]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM25R6S0 : Bundle.Follows s 1024 wireM25R6S0.1 wireM25R6S0.2 :=
  Bundle.follow readyGate6 (by decide +kernel) (by decide +kernel)

noncomputable def wireM25R15S0 : ℕ × ℕ := by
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
    let x ← collect [2298, 2280, 2276, 2271, 2262, 2265, 2258, 2256, 2253]
    let y ← collect [3771, 3791, 3835, 3841, 3844, 3847, 3850, 3853, 3856]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM25R15S0 : Bundle.Follows s 33554432 wireM25R15S0.1 wireM25R15S0.2 :=
  Bundle.follow readyGate15 (by decide +kernel) (by decide +kernel)

lemma q3393 : Good s t3393 := Bundle.recover ready fiveMask_ok wiredM25R3S0 0 (by decide) t3393 p289 (by decide +kernel) (by decide +kernel)
lemma q3394 : Good s t3394 := shift hs t3394 2148533248 0x163500587b00100016de0057d7000a001ba20057fa00180017c300583a001700178600585e000a001cb300349f000700245d00323f0012002ad90031ac001d00273f0031a80003002ae800319200120027880031cd00090027aa0031ba0012002b9b0031a60018002e6b0031a5000d002c000031db0019002c030031f90002002be1003290001e002b850031f4000f00285600320200160028480032040010002e900032a90003002be600321e000d002bdc0032480018002beb003333000800287e0032ea000d002bb40033b6001d0048d30016ab000600447600127c00030044910012fc0006004a360012d80012004a4c00130d0017004a5b001a5b00090044ed0015e2001b004a40001a8900020040810013d1000200452c0017f6000b004a840017f4000100458d0013bb0003004aba001826000b004ade00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3395 : Good s t3395 := Bundle.recover ready fiveMask_ok wiredM25R24S0 0 (by decide) t3395 p217 (by decide +kernel) (by decide +kernel)
lemma q3396 : Good s t3396 := Bundle.recover ready fiveMask_ok wiredM25R24S0 5 (by decide) t3396 p132 (by decide +kernel) (by decide +kernel)
lemma q3397 : Good s t3397 := Bundle.recover ready fiveMask_ok wiredM25R24S0 10 (by decide) t3397 p227 (by decide +kernel) (by decide +kernel)
lemma q3398 : Good s t3398 := Bundle.recover ready fiveMask_ok wiredM25R24S0 15 (by decide) t3398 p66 (by decide +kernel) (by decide +kernel)
lemma q3399 : Good s t3399 := Bundle.recover ready fiveMask_ok wiredM25R24S0 20 (by decide) t3399 q3398 (by decide +kernel) (by decide +kernel)
lemma q3400 : Good s t3400 := shift hs t3400 2199056842752 0x146100587b00100012140057d7000a000ea80057fa0018000efa00583a0017000f9800585e000a001fb700349f000700189700323f00120021690031ac001d0026470031a800030021f0003192001200219e0031cd00090021ed0031ba0012001e790031a600180019fc0031a5000d001a1d0031db0019001ac30031f9000200252f003290001e00212c0031f4000f001f330032020016001fa800320400100020f40032a90003001a9d00321e000d001b0f0032480018001f4f0033330008001b1b0032ea000d001f7d0033b6001d0035d50016ab000600335a00127c000300334d0012fc00060031670012d8001200316e00130d0017003359001a5b000900317f0015e2001b003376001a89000200339a0013d100020036140017f6000b0033820017f400010031b30013bb000300339f001826000b00361000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3401 : Good s t3401 := shift hs t3401 35184372090913 0x3640074e500030009530057d7000e000a7000583a0019000a5d00585e00130026b20031a5001a002691003202001a0026800032040015002a2c003333001a002a5a0032ea0001002a110033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3402 : Good s t3402 := shift hs t3402 35184372154400 0x24e00587b00100004390057d7000a0003010057fa001800040a00583a001700032d00585e000a00054e00349f00070007a700323f00120007c40031ac001d0009740031a8000300082f00319200120009420031cd00090008320031ba0012000a300031a600180008bc0031a5000d0009ef0031db00190008e30031f90002000aeb003290001e000a5f0031f4000f000ae00032020016000a600032040010000a5c0032a90003000a3600321e000d00093d0032480018000ad90033330008000a490032ea000d000a470033b6001d0028b20016ab000600291a00127c00030025a40012fc000600256a0012d800120021ab00130d0017002920001a5b00090026070015e2001b0025eb001a8900020029fe0013d10002002a160017f6000b00299f0017f400010026990013bb00030026a7001826000b002cfe00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3403 : Good s t3403 := Bundle.recover ready fiveMask_ok wiredM25R28S0 0 (by decide) t3403 q503 (by decide +kernel) (by decide +kernel)
lemma q3404 : Good s t3404 := shift hs t3404 35184374185986 0x4ee0074e50003000a0b0057d7000e000aa300583a0019000b2800585e00130028f80031a5001a0025ca003202001a0029300032040015002b77003333001a002bb20032ea0001002e5c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3405 : Good s t3405 := shift hs t3405 35184374186016 0x23b00587b00100002b10057d7000a0002d50057fa00180004bf00583a00170003a100585e000a00055600349f000700075100323f00120009960031ac001d0007ba0031a800030007de00319200120009330031cd00090008150031ba0012000a040031a60018000a1a0031a5000d000b2c0031db0019000abb0031f900020009f4003290001e0008b70031f4000f0009e300320200160008e800320400100009f70032a90003000a8b00321e000d0009030032480018000b1b0033330008000a970032ea000d000aa30033b6001d002a020016ab00060028f900127c00030025e20012fc00060029320012d800120025ed00130d0017002e4d001a5b0009002bc60015e2001b002ba6001a8900020025dd0013d100020025ca0017f6000b0029620017f400010025ef0013bb00030025fb001826000b002e3c00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def cells57 : List ℕ := [rawCell3648, rawCell3649, rawCell3650, rawCell3651, rawCell3652, rawCell3653, rawCell3654, rawCell3655, rawCell3656, rawCell3657, rawCell3658, rawCell3659, rawCell3660, rawCell3661, rawCell3662, rawCell3663, rawCell3664, rawCell3665, rawCell3666, rawCell3667, rawCell3668, rawCell3669, rawCell3670, rawCell3671, rawCell3672, rawCell3673, rawCell3674, rawCell3675, rawCell3676, rawCell3677, rawCell3678, rawCell3679, rawCell3680, rawCell3681, rawCell3682, rawCell3683, rawCell3684, rawCell3685, rawCell3686, rawCell3687, rawCell3688, rawCell3689, rawCell3690, rawCell3691, rawCell3692, rawCell3693, rawCell3694, rawCell3695, rawCell3696, rawCell3697, rawCell3698, rawCell3699, rawCell3700, rawCell3701, rawCell3702, rawCell3703, rawCell3704, rawCell3705, rawCell3706, rawCell3707, rawCell3708, rawCell3709, rawCell3710, rawCell3711]
noncomputable def group57 : Short.Bucket s stream stride := ⟨cells57,by decide +kernel,directPush (x:=rawCell3648) (by decide +kernel) q3343 (directPush (x:=rawCell3649) (by decide +kernel) q3344 (directPush (x:=rawCell3650) (by decide +kernel) q3345 (directPush (x:=rawCell3651) (by decide +kernel) q3346 (directPush (x:=rawCell3652) (by decide +kernel) q3347 (directPush (x:=rawCell3653) (by decide +kernel) q3348 (directPush (x:=rawCell3654) (by decide +kernel) q3349 (directPush (x:=rawCell3655) (by decide +kernel) q3350 (directPush (x:=rawCell3656) (by decide +kernel) q3351 (directPush (x:=rawCell3657) (by decide +kernel) q3352 (directPush (x:=rawCell3658) (by decide +kernel) q3353 (directPush (x:=rawCell3659) (by decide +kernel) q3354 (directPush (x:=rawCell3660) (by decide +kernel) q3355 (directPush (x:=rawCell3661) (by decide +kernel) q3356 (directPush (x:=rawCell3662) (by decide +kernel) q3357 (directPush (x:=rawCell3663) (by decide +kernel) q3358 (directPush (x:=rawCell3664) (by decide +kernel) q3359 (directPush (x:=rawCell3665) (by decide +kernel) q3360 (directPush (x:=rawCell3666) (by decide +kernel) q3361 (directPush (x:=rawCell3667) (by decide +kernel) q3362 (directPush (x:=rawCell3668) (by decide +kernel) q3363 (directPush (x:=rawCell3669) (by decide +kernel) q3364 (directPush (x:=rawCell3670) (by decide +kernel) q3365 (directPush (x:=rawCell3671) (by decide +kernel) q3366 (directPush (x:=rawCell3672) (by decide +kernel) q3367 (directPush (x:=rawCell3673) (by decide +kernel) q3368 (directPush (x:=rawCell3674) (by decide +kernel) q3369 (directPush (x:=rawCell3675) (by decide +kernel) q3370 (directPush (x:=rawCell3676) (by decide +kernel) q3371 (directPush (x:=rawCell3677) (by decide +kernel) q3372 (directPush (x:=rawCell3678) (by decide +kernel) q3373 (directPush (x:=rawCell3679) (by decide +kernel) q3374 (directPush (x:=rawCell3680) (by decide +kernel) q3375 (directPush (x:=rawCell3681) (by decide +kernel) q3376 (directPush (x:=rawCell3682) (by decide +kernel) q3377 (directPush (x:=rawCell3683) (by decide +kernel) q3378 (directPush (x:=rawCell3684) (by decide +kernel) q3379 (directPush (x:=rawCell3685) (by decide +kernel) q3380 (directPush (x:=rawCell3686) (by decide +kernel) q3381 (directPush (x:=rawCell3687) (by decide +kernel) q3382 (directPush (x:=rawCell3688) (by decide +kernel) q3383 (directPush (x:=rawCell3689) (by decide +kernel) q3384 (directPush (x:=rawCell3690) (by decide +kernel) q3385 (directPush (x:=rawCell3691) (by decide +kernel) q3386 (directPush (x:=rawCell3692) (by decide +kernel) q3387 (directPush (x:=rawCell3693) (by decide +kernel) q3388 (directPush (x:=rawCell3694) (by decide +kernel) q3389 (directPush (x:=rawCell3695) (by decide +kernel) q3390 (directPush (x:=rawCell3696) (by decide +kernel) q3391 (directPush (x:=rawCell3697) (by decide +kernel) q3392 (directPush (x:=rawCell3698) (by decide +kernel) p305 (directPush (x:=rawCell3699) (by decide +kernel) q3393 (directPush (x:=rawCell3700) (by decide +kernel) q3394 (directPush (x:=rawCell3701) (by decide +kernel) q3395 (directPush (x:=rawCell3702) (by decide +kernel) q3396 (directPush (x:=rawCell3703) (by decide +kernel) q3397 (directPush (x:=rawCell3704) (by decide +kernel) q3398 (directPush (x:=rawCell3705) (by decide +kernel) q3399 (directPush (x:=rawCell3706) (by decide +kernel) q3400 (directPush (x:=rawCell3707) (by decide +kernel) q3401 (directPush (x:=rawCell3708) (by decide +kernel) q3402 (directPush (x:=rawCell3709) (by decide +kernel) q3403 (directPush (x:=rawCell3710) (by decide +kernel) q3404 (directPush (x:=rawCell3711) (by decide +kernel) q3405 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q3406 : Good s t3406 := shift hs t3406 35184374187008 0x1d30074e500080002ba0057d700050004040057fa001c0002d500583a000900030b00585e00120005ed00323f0015000934003192000a0009eb003290000f000a0e0031f400180008b7003202000d0008bd003204001a000ad50032a900070009f700321e0005000a0d0032480002000a8b00333300160009030032ea000d000a0c0033b6000d0028e10016ab00180028f40012d8001700292d00130d000f0025670017b800090021590013d1001300251f0017f6001300290b0017f4001b0026130013bb001300292b001826001400296200235e00050025ef001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3407 : Good s t3407 := shift hs t3407 35184374218752 0x1c00074e500080003ee0057d700050002ba0057fa001c0002b100583a00090002e000585e001200060300323f00150007db003192000a000ac7003290000f0009eb0031f400180009f4003202000d0009f6003204001a000a0e0032a900070008b700321e00050008bd00324800020009e300333300160008e80032ea000d000a0b0033b6000d002c270016ab00180025640012d8001700256b00130d000f0028f10017b800090025e60013d100130028d70017f600130025670017f4001b0021590013bb001300251f001826001400293f00235e00050025dd001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3408 : Good s t3408 := shift hs t3408 35184375267328 0x3f20074e50003000abf0057d7000e000a0400583a00190009f500585e00130028e10031a5001a0028b5003202001a0028ec00320400150028f9003333001a0025e20032ea00010029330033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3409 : Good s t3409 := Bundle.recover ready fiveMask_ok wiredM25R28S0 5 (by decide) t3409 p44 (by decide +kernel) (by decide +kernel)
lemma q3410 : Good s t3410 := shift hs t3410 35185445863456 0x10e00587b00100001f50057d7000a00014d0057fa001800020f00583a001700015f00585e000a00038800349f000700058100323f001200057c0031ac001d0007060031a800030005af00319200120007160031cd00090005d60031ba00120007290031a600180005cd0031a5000d00074a0031db00190005f30031f90002000919003290001e0007fd0031f4000f0008b5003202001600079600320400100007cb0032a9000300076800321e000d00062700324800180008b200333300080007ae0032ea000d0007ad0033b6001d0021410016ab000600211200127c0003001cc30012fc0006001c580012d8001200186800130d001700215a001a5b0009001d0a0015e2001b001d45001a89000200220a0013d1000200221e0017f6000b0021f30017f40001001df70013bb0003001d7a001826000b00266800235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3411 : Good s t3411 := shift hs t3411 35185445928960 0x2c30074e50003000a540057d7000e00091900583a001900092f00585e00130024780031a5001a002855003202001a00284d003204001500266e003333001a0022bc0032ea000100275a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3412 : Good s t3412 := shift hs t3412 35185447960576 0x1c30074e500030008510057d7000e00073600583a001900072700585e00130020bf0031a5001a002141003202001a0020d300320400150020f0003333001a001cd20032ea00010020df0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p306 : Good s v306 := Short.verify (d:=stride) hs stream_ok v306 [(0x4c268a34038ab989837de8112d3680f52d955f35eb2504d9c976f5f69872bd80d787aac80000000,packedGroup1), (0x1e00140,packedGroup2), (0x101b501e0f5c0e0347700c13e028da000068455db7aa9ba72340910300001400000000000000000,packedGroup3), (0xdd3abca94ad01a071f9202bc0002c006800000000032004ae0d0160000150018007800000808e81a,group4), (0x1566f324617079a61fd4837530c0ed522d9b8d833536e22fb4e9f3c7c80e0800d066b37805a05c63,group5), (0xbb3207c64003800db400324000024298274c72f639bc6dbf6c159fd18e76702ee2e66543a2d35954,group6), (0x924979b5f1db55d9f2e0c1c008b01306da0270185628e7aabd,group7), (0x480c070000000010500201385b2000000000000000000,group9), (0x3000000000000000000000000000000000000000000000000000000000000000000000,group10), (0xf03b462626cf1d3d1a00f00800004005e9d0000000000,group11), (0xe734f5b0e2f75077aeea5007eb1f95b201311d49ee692a8801f081600000000000000004c0048000,group13), (0x921fd400067c89a773dd386351266d7cf9b6d64eebc61525cb0b907c8b0c9ec7eb1bc3cb2b501a82,group14), (0xd535082dc8bd4e72d8a9c92b8852dcdf177600c0a3f83229be8b8805800a06000050000030000000,group15), (0x4c000100002000001a0082e000006e8a319f7534d436821a46ef146645b174a146f9816eb5cc322,group16), (0xc9cc9a5710dc88e232e5a2d47dac3a02a1d710bc5ec0f70f903f548b800039400003200000000200,group17), (0x498004000d00320060400631a3d400002c8b922bf39b6029ec729a089ab7d203e466d789d319b4c7,group18), (0xa3813e691c9741ba81da074173800806b450f0000001c067a0038044033200ce00ef9e02748040a0,group19), (0x3a0002800000005940801006801b58a265c43eee0154f506a09b74a2e5a3ade630cddf60254260,group20), (0x48c1604540103c40781a282fc140a0cc011065e018c0603b80e002050c106252e9f820000001800a,group21), (0x24ca04635a4d03b3c5b5385fd84765cec0e15800c45e00120007600008c0a82e6054205940a07580,group22), (0x923c26e68e5249c882bc9845491ddb3ea2840a687db45bb969390b94a80df500f91f2f924ac81,group23), (0x68090008000043eece098000d8000a44000001a05400383c55e5948cc08,group24), (0xcae0371a37b5a81e88333698962e1be800c0000000000a000b00350aa4db05000e00c00000f01000,group25), (0xbd01cdf50151f6020b1e1d2269a1e06401a2cc05b59727018f69e74a92ac658824cb63cec5e0d781,group26), (0x2fb00748dd43d505b04ec72576c061ea2ec72159c50095e862075a331234c5b0f518dbf5632888c3,group27), (0x83d293940133259d1c15014080747a02c80bf80ef4c3a1e983070a0261f70516e4824ee3fcbbf172,group28), (0x4e511585bad84b00438496cc864048667463c7c590d82814987e14c124c4ce68f0a76e10e698a4ce,group29), (0xbfa3bb6a78a9985dbc595a5bbc6413b51b12373286042e6b3ee8ba9e72eda85a4b4cc2cb5e352e25,group30), (0x3898876ce1b3056597cd0e6c100c0b351301bb8e690fab45c0d81972946e211d6b3b118946bf2c9d,group31), (0x4000e06800f01cf18afd015d000cc00b9d8319fd04c23202d641400981207582c37393b1c17215ac,group32), (0x280d800100000000090026cc048078000583600100000c1b00220280030000000100002c001c00,group33), (0x400f0080024000032f0001501800b0000881200000207800800001018006400680072800078142,group34), (0x6000000000000a000200a001c05c00eb00f0000068000700000580b000e0c800c,group35), (0xed4cce161b000000000000000000000000000000,group36), (0x59269348670f91c29f471b28010000e8000000000031600000000000000000000002600000000000,group37), (0x3df424e617038250000d989a967a4d4183eca4486a1fcf28d2d3e90dec8cb9058ef06a872be0bcd8,group38), (0xc2e601b5ee75acdcb573ea28eba305add2fe800f2979203d590dfd9bd98d22c1c3003202286c0322,group39), (0xa456d3a5e7222c09154dba73692b4d567978f83270ef7056d0893cd6220736faeb06e3b98dbde5e0,group40), (0x2929eaf11d0f87c9d864037b6850bc65cfd4898fb2f46c98a41e5f0c4155f184445acb02e72207db,group41), (0x36000260d4a4e5a80e73a82106e03d2f3486e4bd9de897377d75c182c1e2991837a8a344bb5977,group42), (0x2cdec5859bcc11c0057ad0fd853d19ef4939fa6d3aefc72e00000150000be5f2f80000a000000000,group43), (0x4d20ee58b693c000240a000000030028f875aaf22a5602d19ae5c1e5e01b8c701a8bccb8cac34770,group44), (0x157552e672b7567ee9bb72a4e9c94fc16edc25380bb120c3cb0594a664858001238e3313dec048d7,group45), (0xd3d0eb4e1beb1145c4b0df0ab20a6c2b88c5c5540a1a78de0b9a59ce878bb5f964d9b845f582a50f,group46), (0x203a149ccff5e804d933b6fcedc3560a13870654891a81e7cc2db4c8b212ab81720cbead23a502b1,group47), (0x500d0181b07410051138c2e1470e0e30cf450b05937834e8b9800c3edf676f4b34b382f748be537,group48), (0x8187bda0118c0074005001401400091a0ef00080000b80de1c7a0001a0003c0a70000180d06817,group49), (0xe80a59b22a04d0208f14a81c606811cde40b82ee001756d881cf01d401c015cfc0780a2001e07720,group50), (0xd02d420420451b8aa7b1b46586c329412cfef9a054da8bbe38249800b3730802b1fa7e24b409f31e,group51), (0xbd5b58d2141724ce2f950693318da2bad2260b868dbac3a12e8f964378876112eab3e47984c16a1,group52), (0x4deac1f44509fb2444db2b7ba32384be5deed8fd6a7cbb890be35412240855e5428cb8a39e2700b2,group53), (0xec6be667cf921483c717d9dc9c19446f0af3e4f3f4973cdfd09d2ed5d892dce38b97aea8d596159e,group54), (0x58458efbcd5ed9428e2385e724072b09aa487ab82ba0125378b60763a42bcc8b9700e74c5f9c55b6,group55), (0x2e79060f7081632ed766eae02d220b9e85c691e6c9593078473ad09609cc6e6c9ead00b28ef64279,group56), (0xea79a3cf00d52da2f92a126e5e11f6112e7ed47c7842fef3124cd13b0dba4d333d96bd6a1dbd1150,group57)] (Packet.add 5 q3406 (Packet.add 29 q3407 (Packet.add 20 q3408 (Packet.add 26 q3409 (Packet.add 7 q3410 (Packet.add 10 q3411 (Packet.add 9 q3412 (partial_zero s)))))))) (by decide +kernel)
lemma q3413 : Good s t3413 := Bundle.recover ready fiveMask_ok wiredM25R0S0 0 (by decide) t3413 p289 (by decide +kernel) (by decide +kernel)
lemma q3414 : Good s t3414 := shift hs t3414 2148532256 0x13050074e50002001c7e0057e4001c0017ee0057d700040017c30057fa001b001cbf00583a001600187000585e000d00220400349f001500283600323f000a002b600031ac000a0027880031920015002bfd0031a60018002ebd0031db0005002c4b0031f90002002bfb00329000130028560031f40009002bf100320200180028790032040011002be60032a90014002beb00321e000200287e003248000c002ed00033330006002c590032ea000b002c350033b6000b004a330016ab0007004a360016fc00180050be001a5b001b004ae90015e20013004ad1001a89001400453300139a00180040810013970011004ad50017b8000e0045a80013d1000b00458b0017f6000b004ade0017f4001c0045b60013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3415 : Good s t3415 := Bundle.recover ready fiveMask_ok wiredM25R28S0 10 (by decide) t3415 q479 (by decide +kernel) (by decide +kernel)
lemma q3416 : Good s t3416 := Bundle.recover ready fiveMask_ok wiredM25R28S0 15 (by decide) t3416 p86 (by decide +kernel) (by decide +kernel)
lemma q3417 : Good s t3417 := Bundle.recover ready fiveMask_ok wiredM25R28S0 20 (by decide) t3417 p92 (by decide +kernel) (by decide +kernel)
lemma p307 : Good s v307 := Short.verify (d:=stride) hs stream_ok v307 [(0x2ecbe1ce0d22d4a2ad186ddb76a1e812f3e2960a75a7459615db6e0634b08db1112e553ba000000,packedGroup1), (0x800000,packedGroup2), (0x7409c80808e00407abc0300a002c3b8000e0f007f53c32546a8d3bd000001400000000000000000,packedGroup3), (0x20679a7b06a0240e546406d20002c004c00000000012005140e00200001d000000640000000d101d,group4), (0x53f0220f68f6b8f22e1b7600f62bb54582b1eb58e5d7da1133f4883d0015b801dd79582cf420174a,group5), (0x739409bea007800502a045000001c6782286d7aa479fa6df25cdee6544617368a06c6515524b2aad,group6), (0xa705a4ae2014794beeea5cc00f400b059a03740fca57ba0f75,group7), (0xa0200680000000106c09002075c800000000000000000,group9), (0x6814555f522294b02860580a0001c0061110000000000,group11), (0xec781941765a4fd1866460934b889ac6298972a528234ec01d94c0400000000000000006000a0000,group13), (0x634ba7804b5607840e24707d0f50be1c853b620f9fb0b46b7cad42a899452792fb061dccd37ef676,group14), (0xd667ec0570ef7b378f8d5a2d8f4fcc54e3d87a180c3499bddc81f208801600c00060000024000000,group15), (0x1800054000480000180a80800000ff32c1cf758a1e72f0afa7344f80499db5ce3e1792612328e84,group16), (0x2d186e2385a6d0c3f809b9a321b75b012650127e94baac24e4dd6da9800000800000600000000380,group17), (0xa1000100130014004ac006502348004b9e338728a81904ab784f08dc9e9b42d6f69331b1dcdf0d56,group18), (0xec40e88c3c634119019c0481e2000e053cd70800f0018009e006c003802a01a00f4e1004da704580,group19), (0xb5e6300000050000238020100f001771446639eec790d8438b2a6133499250189a6609e8508bf500,group20), (0x52c1201760b0001058074037652f209c816063205bc0d047604038016c099f767992e000000e8017,group21), (0x111891212f491e8d2cad2859eaea6fcd803848004d36005e80073b4017401033c026607c40103480,group22), (0x651b7b86e3eec2bc4fe500621b053cc29bd4d0e11a1a16a7040815c8d72a590e63932b27a67653b,group23), (0x6c000000000000000000000000000000000000303800b82ec4408667416,group24), (0x81195122662b5a5cc3a977068f5b8930000000000000078000000000000000000380000001e00000,group25), (0x80d95008ed8e1e00c0f9d3b6f6e540190164f009ad7549d9b00970fe441d5e8b3c0ead3dd8225d91,group26), (0x748d318266a669d38ad8f73704d1d42c2c62aecb895944a4004a331a8b016d3855c7c41201b88476,group27), (0xdacb61a06146c99d994506a9a0124a04ca0cec0b3cfa15e00b057c090b9e06db9000be311c52ea36,group28), (0xba7c4eebe50f2f069a099f0c8cdbd1506171f2a827897049c64db8482cb63f02dc5e8826616e651,group29), (0x3f7cd84087388928fdd7b7c512759baa13965763e4c9ba616da6194c6afc08fc72cf638153d8724,group30), (0xaba0c75bbe5fbc19705639b1eca329f17cf2eeb0a36d610522900000000eea254eed68db6c0a77dc,group31), (0x5c000024bddece0580f03c007e6b2280333eee576b65b12e0212002677b90a6faf1db7c589,group32), (0x680000000000018000000000000000000a000000000140000098000000000024c0000000000,group33), (0x3c00003000000000000000000500000000001c0000000080000000000e000000100000000000220,group34), (0x600000000000000000005800001800000160000000000600000001a00000a0000,group35), (0xa64608e68c000000000000000000000000000000,group36), (0x88000000000017600000000000000000000001600000000000,group37), (0xb20000000000000000000000000000001e0c8015a74ec873966a0af701c76b400000000000000000,group39), (0x4b0184181a39377b5e31a48966692c3e50579e4048ec1158426ec2f2e8f4526c08e9631238609855,group40), (0x975874c6716f79b10738924370c195f2a274cc091e212c52cfbbc05ad9547903840a227970e72d4d,group41), (0x1a0639186c00000038551b174000000000000000000000031fca28620bcd0be8c3ed5ee6,group42), (0x903d85251d44097ae16ed3693bb59c0f71e84671a6cfcf34000018000117878d980006000000000,group43), (0xa229559659933aa9b46fad6a8d5900000000001012d956badd0534bf024d707c0ea884cbbdda2096,group44), (0xb9ade91be3f5b7f68c57cf696a155333d9432de19546157093f658f1548c6ad255a9cd299688499,group45), (0x5584ee0b2c4a9e4f27905c59b5c3da561bdaa56757b0e8bd83b28a5396894862632759920e7d6db5,group46), (0xf24836fb5b1a8a549038d9f5ad3b41ba5be24d8fa7bda3e39cdc9c4dcf0fc6390eb38582b0d1445e,group47), (0x74050201402414070a8f2b5428a185da6cd130e887566365d0c564346bcaae303e0eda5d61f1ca2,group48), (0x401becaad1bcc007400d801b02c001c921c200068000a02585a3a0001a0000a0ba8000340b0701d,group49), (0x6d84c021643882823074b033802c063b540502ce0011bf3dd371418e024038de50301ea001603500,group50), (0x9fbaf638d24209b432a3a8fcb1c52f637832cabc8f3ac221f32ec3595535f36a632a63c3503116a4,group51), (0x1f515cdd404a4f85c54a763626df1ea19f220e87952200e34ab709526e38973c9a22040422878dc0,group52), (0x2fad165d14272ea09b0fa56ebc0670f6253cc8dee5dcef6b79a906075d88191162e0839326870a33,group53), (0x4efc41e95879969af70a8a88da7063c17d0e64c3765c73ef57f37d389901c38c3f52f9b31278d23b,group54), (0xb677edaaf6ad0d67c5ace906aa8e22f1afbd61b39b87736059523c6b87c5dbcd74977c5d21ae5178,group55), (0xa1e628b1e2150cabd9f8bb4485844d72d13ac3b83c0cc42a544dd512102ae4d5248c83269c42844a,group56), (0xacce480000000104ca9417d49c3ba443dcbd993e909dbcc6a2b82ed32ab2c8ee7d2d7a872f5c122,group57)] (Packet.add 10 q3413 (Packet.add 21 q3414 (Packet.add 9 q3406 (Packet.add 19 q3407 (Packet.add 30 q3408 (Packet.add 15 q3409 (Packet.add 4 q3410 (Packet.add 30 q3411 (Packet.add 8 q3415 (Packet.add 27 q3412 (Packet.add 9 q3416 (Packet.add 13 q3417 (Packet.add 4 p306 (partial_zero s)))))))))))))) (by decide +kernel)
lemma q3418 : Good s t3418 := Bundle.recover ready fiveMask_ok wiredM25R9S0 0 (by decide) t3418 p287 (by decide +kernel) (by decide +kernel)
lemma q3419 : Good s t3419 := Bundle.recover ready fiveMask_ok wiredM25R18S0 0 (by decide) t3419 q446 (by decide +kernel) (by decide +kernel)
lemma q3420 : Good s t3420 := shift hs t3420 2148532226 0x1c2b0074e50003002bec0057d7000e002c3500583a0019002ea600585e0013004a400031a5001a00458b003202001a004aad0032040015004b32003333001a004b220032ea00010050630033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3421 : Good s t3421 := shift hs t3421 2148532257 0x18700074e500030028790057d7000e002c5900583a0019002c3500585e00130044ed0031a5001a0045a8003202001a00458b0032040015004b56003333001a004b320032ea0001004b220033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3422 : Good s t3422 := shift hs t3422 2148532288 0x1cbf0074e50003002bf10057d7000e002ed000583a0019002c5900585e0013004a5b0031a5001a004ad5003202001a0045a80032040015005081003333001a004b560032ea0001004b320033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3423 : Good s t3423 := shift hs t3423 2148532256 0x13050074e500080017ee0057d700050017c30057fa001c001cbf00583a000900187000585e001200283600323f0015002788003192000a002bfb003290000f0028560031f40018002bf1003202000d002879003204001a002be60032a90007002beb00321e000500287e0032480002002ed00033330016002c590032ea000d002c350033b6000d004a330016ab0018004a5b0012d800170044ed00130d000f004ad50017b800090045a80013d1001300458b0017f60013004ade0017f4001b0045b60013bb0013004574001826001400508100235e0005004b56001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3424 : Good s t3424 := shift hs t3424 2148532256 0x173800587b00100017ee0057d7000a0017c30057fa0018001cbf00583a001700187000585e000a00220400349f000700283600323f0012002b600031ac001d0027b00031a800030027880031920012002b380031cd000900281b0031ba0012002bfd0031a60018002c000031a5000d002ebd0031db0019002c4b0031f90002002bfb003290001e0028560031f4000f002bf100320200160028790032040010002be60032a90003002beb00321e000d00287e0032480018002ed00033330008002c590032ea000d002c350033b6001d004a330016ab0006004a5e00127c000300452b0012fc0006004a5b0012d800120044ed00130d00170050be001a5b0009004ae90015e2001b004ad1001a8900020045a80013d1000200458b0017f6000b004ade0017f400010045b60013bb0003004574001826000b00508100235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3425 : Good s t3425 := shift hs t3425 2148533249 0x17860074e500030028480057d7000e00287e00583a0019002bb400585e0013004a4c0031a5001a004081003202001a00452c00320400150045b6003333001a0045740032ea0001004ad30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3426 : Good s t3426 := shift hs t3426 2148533280 0x17c30074e500030028560057d7000e002beb00583a001900287e00585e0013004a360031a5001a004533003202001a0040810032040015004ade003333001a0045b60032ea00010045740033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p308 : Good s v308 := Short.verify (d:=stride) hs stream_ok v308 [(0x110f1f423b3e01665af0d63c05000000000000000000000000000000000000000000000000000000,group37), (0x80d829c1e301d11000089c556e8ca0db198f60c5d194ba73d12c6eda757703697587c72935116379,group38), (0x827a0d50b56b0c051136b91d283bce20f31c0010f2e7d04d32470d31487ed880156341bf03928362,group39), (0x4873,group40), (0x3f010c000006c0ad3400000000000000000000000000000000000000000000000000000000000000,group42), (0x220b800602677b0106a04030035e5cefe,group43), (0x1e000000000000000000000000000000000000000000000000000,group44), (0x1e00000000000000000000000000000000000000000000000000000000000000000,group57)] (Packet.add 7 q3418 (Packet.add 24 q3419 (Packet.add 25 q3420 (Packet.add 6 q3421 (Packet.add 28 q3422 (Packet.add 29 q3423 (Packet.add 4 q3424 (Packet.add 10 q3425 (Packet.add 22 q3426 (partial_zero s)))))))))) (by decide +kernel)
lemma q3427 : Good s t3427 := Bundle.recover ready fiveMask_ok wiredM25R6S0 0 (by decide) t3427 p287 (by decide +kernel) (by decide +kernel)
lemma q3428 : Good s t3428 := Bundle.recover ready fiveMask_ok wiredM25R9S0 5 (by decide) t3428 q2098 (by decide +kernel) (by decide +kernel)
lemma q3429 : Good s t3429 := shift hs t3429 2148533248 0x12270074e500080016de0057d70005001ba20057fa001c0017c300583a000900178600585e001200245d00323f0015002ae8003192000a002be1003290000f002b850031f40018002856003202000d002848003204001a002e900032a90007002be600321e0005002bdc0032480002002beb003333001600287e0032ea000d002bb40033b6000d0048d30016ab0018004a360012d80017004a4c00130d000f0045330017b800090040810013d1001300452c0017f60013004a840017f4001b00458d0013bb0013004aba0018260014004ade00235e00050045b6001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p309 : Good s v309 := Short.verify (d:=stride) hs stream_ok v309 [(0xb6e86d1636b07acc28a93c0c0e800000000000000000000000000000000000000000000000000000,group37), (0xbaedba47730545c00002c15f212fd9b2bd70e9a560e23c94e933ada897b341f6e21b2bf31235e3d3,group38), (0xad1806d4909c2b5b4c3877707809e1186afe80102e0d36420158c051c18e12c186f607aaed190396,group39), (0x59ac,group40), (0x6c5e128000049d43c800000000000000000000000000000000000000000000000000000000000000,group42), (0x3a02abd7028c7051853f010f02e1bd2a0,group43), (0x8000000000000000000000000000000000000000000000000000,group44), (0x1700000000000000000000000000000000000000000000000000000000000000000,group57)] (Packet.add 7 q3427 (Packet.add 24 q3428 (Packet.add 2 q3419 (Packet.add 15 q3420 (Packet.add 16 q3421 (Packet.add 23 q3422 (Packet.add 5 q3423 (Packet.add 21 q3424 (Packet.add 23 q3425 (Packet.add 27 q3426 (Packet.add 29 q3429 (Packet.add 11 p308 (partial_zero s))))))))))))) (by decide +kernel)
lemma q3430 : Good s t3430 := Bundle.recover ready fiveMask_ok wiredM25R3S0 5 (by decide) t3430 p287 (by decide +kernel) (by decide +kernel)
lemma q3431 : Good s t3431 := Bundle.recover ready fiveMask_ok wiredM25R9S0 10 (by decide) t3431 q2094 (by decide +kernel) (by decide +kernel)
lemma p310 : Good s v310 := Short.verify (d:=stride) hs stream_ok v310 [(0x849964205ec6a14e7b4400cbcce0ebb04e2ac72d681061e72821308de881880c2aa04640000000,packedGroup1), (0xb000c0,packedGroup2), (0x5805c8180c040d0074b05809502bae800046b538afc543cd001c374bc0004000000000000000000,packedGroup3), (0x789367dce7581003194404d60001a0060000000000180017c0a8240000040008007400000e052c04,group4), (0x7098ca07972d7adddfacdbe6751b4ae0fa1041e9db13a057c444c6e75c0e280151f5e6c824c035b3,group5), (0xf694042240070005480056400000dd0017cb3577a4adbba89067b0154ef6741f2494f7e47ae27336,group6), (0x53cc2f382498a7ebae80c3c008540c066609b806cdc03bbe89,group7), (0xb030000000000070580c006ad8a800000000000000000,group9), (0xb800000000000000000000000000000000000000000000000000000000000000000000,group10), (0xb02128d9e508984a01409838000060039650000000000,group11), (0x9ced369a1ea7579a4d3ea9eceaf1c20ac7d8ef126a45b264064680000000000000000003400e8000,group13), (0xf4e2d7835d3e4dd1cbc6888bcd92d04823cd07be214c99c7a2dabaa165f826707dca7b621851f7d1,group14), (0xa8fc5066c1910947137dd79c1d3ce28a7574b6a4e1e899a328c9e404000a0180006c000004000000,group15), (0x40004c0005400000e0583600000a357129bee829129bf6f4c0460b818b59674be602d238865056,group16), (0xa512012b0ade02e929f52a548863bac32b87d20a2fa92baf17a1a3618000e04000020000000000c0,group17), (0x44001800500100011c00618d98800d830b91890c649dcab630c584c888345296afb44681894a25c,group18), (0xc6401168d0a4c138007800805e801e00c7ae8c0048002035400180148137065c0684b907915014c0,group19), (0x260001800240004b40780a0a801a117cf1bc9d2bf83d579771d0e73656b525972fa336aae42fc0,group20), (0x19c01034e0981330180d5038956fa0d7414022e09d81707b20c82408f01b46c292ce000000038019,group21), (0x2186fabf34d3ec798a8c65b2e5acad3e4007b00063e8005380066d806a60f02fc059c04541e00da0,group22), (0x367e49b856bbce02cdd57664920acd180c8664fb4b4d40ae4051cab2f9c8ed0da0b3803a9ea428d,group23), (0x1c0d002e00037922220c000040000b700000005008008806cb3ce76680c,group24), (0x9d5b57f3cf18b311a574d4ed9169ea180070000000000900090015ea366805800882600000405c00,group25), (0x29a905ae79b8e60e3a5eaf9ca72a80b4c1b22404f79e22c6e61afa4658a957700eaabc84b4792c39,group26), (0x23495f11604edb4a31cb011d400d0e868de59cb7cd80e5d9dd19851b4d779a22196fcad643ac1020,group27), (0x7811525107ccc40b901502f930361600800d341036e1dc9ace0128095afe007a82804cc95b93ee05,group28), (0xc31a0cc5265a8260017b3894ef05f4c6f234b64e750cc3d95c0c0d1275fd939d05459b2057dc6ef1,group29), (0xa5d445fb0df2e5a032719c5e4e124182e779df75ccea8852b66a12bb31d862847cbb86d3bafb8f30,group30), (0x265b0157cb2364c92f7e410eb1f00f254ac3f463c0a4d13da0d80f0ad7239ba59d8ef8de0269a679,group31), (0x7800302400102ba23728001ba03dc0146bd5b9f401671d80dd8a000166a0586205211dd733e1e568,group32), (0x2c0c801d000000000400307776e008000482e005c000641b00380b801900000001600024004400,group33), (0xc00103200340000181000140240090000e00400001b02800f0000d81a00300030011a800008312,group34), (0x7000000000002a0003c0100060600021c0d000002800090000048140022090007,group35), (0xdc549f6f32000000000000000000000000000000,group36), (0x4df0d9eb31e89e6ac551c9ec0d80009000000000000c900000000000000000000002200000000000,group37), (0x8c15b6b3d000fb500005c6cad38b457cfa26376f2bc2612e7a506de422e785f6e21b2bf1a82e866e,group38), (0xeea00c94231ca456153823ec383dd5a4381d001b2e65aae546b9da47d84720c06983ba03ed37019b,group39), (0x59215edf8426c73bd4b469886e70ad0016bbe450c121459451f468c1f9ed9cc43e756f4bea4426ac,group40), (0xbeb5c1d3a811579d4c592f0f6928c510359b3537db0161dd02008b3146a6e2f59a473e1ce69218f9,group41), (0x220003082170f7900318ecb72b2bdb2186f61784862e55900d146dca88793acbf7353d658b8c0b,group42), (0x56fd8c46f24de92b8d871a2651e98a260647fb5585650987200000f00004b437c860001000000000,group43), (0xeafd2b6cbc5300001c0300000001a0ae4d14ae0ee1592e5a85c0bbdd71f2bec655c8548ee52da6a9,group44), (0x75f7725122f45f28efa32a0454890c690dd6842d395a23cf0f07908b538498002957497319601337,group45), (0xdb325f26638db307e8931a88fe3936217967e9103e7b2d1a6f486ca89d4ff195e0fbadc9b6d2072c,group46), (0xe02270c96cc1a000f829f0f051cf7e3e42d29c50d73b9ad31627b76d5a62b9406e5498bc35b402fa,group47), (0x401d02c030441304329d4cc7caa405596ccc0937f06d5a60f4801690d9e28f6f58a8d2477935026,group48), (0x380d633a072d600440040010010003f3a08a8009800030178aea20003a0003008280002c1d06c06,group49), (0xf039c4ccae0272e3d5b0b80ab06c1aa1840300c5001f7efb87a2811c80a071a4a06008e001804680,group50), (0xe80675a56004cd90410c6cc3110478720e9a0c0030550156ea98e0009f06b00b25eb6d32b00876bb,group51), (0x7ecd74f02ebd9d7bc77e3bc24912364eda1199350394fcc6d4de9d55bdb4d1a5d01d86ae9d981adc,group52), (0x575a3c3e09465f41323e4adf6888e1eba7a8da5755b303e6b5eed70d4ee9a11ec592262d4106119d,group53), (0x1055c19dd363570584dad0738ecb9a0150ccd4ba9853571b3d03a8c362addf186ea5f36e24e1a477,group54), (0x7e6271e2afb0986c6298cdda980df952336700b80906a56f36c89cbef8b43c66932b3beaf6161641,group55), (0x4b8e41e3c4225947b7d17e890b089ae5a075877171dbb27b36592927168b5299ae0793e2275ecda3,group56), (0xc2a07625a0dc3c803d5282ba938775807b97b707da11b79cd45705cae176515dcf25af58a7eb0644,group57)] (Packet.join (Packet.add 30 q3430 (Packet.add 1 q3431 (Packet.add 6 q3428 (Packet.add 18 q3419 (Packet.add 11 q3420 (Packet.add 22 q3421 (Packet.add 27 q3422 (Packet.add 1 q3423 (Packet.add 20 q3424 (Packet.add 23 q3425 (Packet.add 15 q3426 (Packet.add 23 q3429 (Packet.add 18 q3406 (Packet.add 5 q3407 (Packet.add 18 q3409 (Packet.add 24 q3410 (partial_zero s))))))))))))))))) (Packet.add 9 q3411 (Packet.add 11 q3415 (Packet.add 5 q3412 (Packet.add 24 q3416 (Packet.add 14 q3417 (Packet.add 13 p306 (Packet.add 29 p307 (partial_zero s))))))))) (by decide +kernel)
lemma q3432 : Good s t3432 := Bundle.recover ready fiveMask_ok wiredM25R0S0 5 (by decide) t3432 p287 (by decide +kernel) (by decide +kernel)
lemma q3433 : Good s t3433 := shift hs t3433 2147581952 0x21180074e500030030a10057d7000e002ecb00583a0019002ef100585e0013004a3b0031a5001a005045003202001a0050600032040015005069003333001a004afa0032ea00010050350033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3434 : Good s t3434 := Bundle.recover ready fiveMask_ok wiredM25R9S0 15 (by decide) t3434 q2096 (by decide +kernel) (by decide +kernel)
lemma p311 : Good s v311 := Short.verify (d:=stride) hs stream_ok v311 [(0x734ec8d001d777d6d3e35a0f1cda0930f67b4581e59dca82d2aa9ddca57e2209627d24d7a000000,packedGroup1), (0xf00200,packedGroup2), (0x701dc81a06d80d0059a07811502fbe000041f0c44e42bf90e7cb76f2c0000400000000000000000,packedGroup3), (0x1b6379e176a83207347105000003a004800000000006003400f01600001300180038000028069402,group4), (0x1e9d54f4ae49fd834cf2aaf93e438e78c706e0f76460170b1c59b8c23406b8006c190f2167a04e10,group5), (0x56f401d1e0004006f6a0d98000022f48230d0c77c73305a12483bc3c13a8b6208e1c9ad94cd7f7c3,group6), (0x137ccaf13395f81b00aca68001a01d03b8080c1558c3313a0d,group7), (0x700c0500000001b00c150108eee800000000000000000,group9), (0x9000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x601ceac225035d80bca0700200014001cf30000000000,group11), (0x69fc0b00667afc620753350aef1c1c6cf60d5a0cb00a0441974c1500000000000000007800d8000,group13), (0x39376002db03a585794b208a4245cf404e8c92c0a057a2dc055d8500e7b811ba60958f534caec5bd,group14), (0x3b8e0ab8accf381331f2b8da21ac2a58e00262319bb875daaadbe40e000302800024000004000000,group15), (0x14000680003c0000000e82000001cc92e2e18da6ee010ea2f3f2a4786922bbc421970a9f07a070f,group16), (0xab4c0eb05630eac801d5705b724a1c99eaf74ca7c6d9e8d8b496e01900008f800000200000000340,group17), (0x504001001600340019e00437e7c0000975088abd46e69460cacf76e4ddb8409908bcc60dc717d31e,group18), (0xb0816a300550013482f4074111001c02940930002801a05d8004801403ac054a0c74e103a9901c80,group19), (0x83e670012001c0000040181e0d80007ea9343823a93cb31720dfa0d36bc87d38e3b6207158693720,group20), (0xb8c1804a601818b00c05382f5c0ba03ac0703300eb814008e0b8080bdc0552eabdaf2000000b001c,group21), (0xb3b0df6cdd934ac2b78cbf6ef8f40cce414a64005d360061e0042d203820b836a065204481100e20,group22), (0x20760a4a460d1a717a138538c5ceb24dc2366f2645e9cacb2c96110b729a868ae78bc7c7d93d706,group23), (0x28000000000000000000000000000000000001e01000e8362c1e05f5016,group24), (0x6263c7bd09036b9a251ce5bd91efe80000000000000008000000000000000000d80000000d00000,group25), (0x92cdd5d1b2a0f206dbb336d82df0c045407c5c18ce78cf1e9cb3b697e5e45eb1a2a1eeeb602ad1ed,group26), (0x701cfee07b3642684dd9a5e9c456fb03b7d36606ac518b73b980ebc7c1a00d2332b5d7c0c4f63727,group27), (0xdc00962522a062cb28170600a036b7006003a406531b3b171a04f60b016f01244a00a03094227a23,group28), (0x83d90b446edcc820251e97086ba58166d655de60d926a06368f1959546201fa15b4eaac165ab70d2,group29), (0x25575340bdeeb81a2454ba43d638fa1ade8be67ebe18a620b6db0888a45414815acc8e76a24415d,group30), (0xc371e20bb41e767f6319b4f367e5abf1dc080fdcb1382f11b0980000001b2ae2c2aa6b538e061657,group31), (0x58000000e8e9450475b05a208b2635dd55cb34fbb666f3d403cf6070face8bc536b9a15fc9,group32), (0x80000000000000c000000000000000002e0000000000e000003000000000002500000000000,group33), (0x74000006000000000000000001c0000000000a00000001000000000008000000c00000000000308,group34), (0x500000000000000000007000002400000010000000000000000001a0000040000,group35), (0x3da66f2d45000000000000000000000000000000,group36), (0x80000000000025000000000000000000000003a00000000000,group37), (0x34a600000000000000000000000000000203000faeab3e3d7822e6485edd1d400000000000000000,group39), (0xc2bb3638634aba97814f954561a404df36aba6865f67c63bc93959383db317238a68dee80c8536a8,group40), (0xe8035431daeda8ad4c7bd4b134650e7c495ed720d6297371a55556b8b8516c04143a6b9628d57529,group41), (0xe00000d2c48c8ec0000008b656ad140000000000000000000000876461b480a79782a3b25d097,group42), (0xbcea948eefd3c7cb8ac7284e8d1d8c5d50ecae6a7c69af60a00001a0001806d0d3b8002000000000,group43), (0x603836d030684a6295ac8e7d9a74800000000016d35339e097f6eb12b84b3c2caf4c67f68594a5e0,group44), (0x6edce2d5d2e95d4972034f95872cd98064f584f240cd0d6458e962290ccb170f131d97e1827231d6,group45), (0x31f5bbe9e1c1935962f69902a9da5c309c5ce27d3485b2242839863e8d98c34908638f8afbde29d9,group46), (0x962a874b8a41863c55a25779ce6f8da61d2af82964a5ce8af7547755784910af6286e3b184ed1352,group47), (0x140302c0c0600c05c6b91b8c1eac299fc1e545b237870ba256927581337ccc96e8bae6526d9747a,group48), (0x580a2c72e42600014005000a04c004470d12c0070000602229aca0001c000060a18000381305c05,group49), (0x3dcb08bfb7469aba850c381e204c10eb8c0300fb0016a9277ed8c02b8220ea123004126000703960,group50), (0x55bb6662aae5347b48f6ab982542a0d82c81c0a4ad0dec40ddc8f98b88d81a565e501b59730a1af9,group51), (0x6028d7e96e4ac14b473ca8fac7301903ab92001b49aaa1ef60e070e94303b10e040aa740557a58ca,group52), (0xf95f3ede44efa700eac4ee2612d09fbd189980002a0b3039,group53), (0xb41f8cb6eb11267a21231baa785196d3e280666308098055ca68e2d4090158000000000000000000,group54), (0x106d58acd056b7412d80e3007aab68f6f3e8577ad02dbbe377b585e4dca24eda4f788a486aebf9a1,group55), (0x18239a8b1316f775d06ee67ce2335f1b48bc49a,group56), (0x9758fa80000000706000000000000000000000000000000000000000000000000000000000000000,group57)] (Packet.join (Packet.add 2 q3432 (Packet.add 29 q3433 (Packet.add 1 q3431 (Packet.add 5 q3434 (Packet.add 7 q3428 (Packet.add 26 q3419 (Packet.add 5 q3420 (Packet.add 10 q3421 (Packet.add 15 q3422 (Packet.add 11 q3423 (Packet.add 22 q3424 (Packet.add 10 q3425 (Packet.add 9 q3426 (Packet.add 20 q3429 (Packet.add 12 q3406 (Packet.add 25 q3407 (partial_zero s))))))))))))))))) (Packet.add 3 q3408 (Packet.add 2 q3409 (Packet.add 29 q3410 (Packet.add 26 q3411 (Packet.add 23 q3415 (Packet.add 11 q3412 (Packet.add 22 q3416 (Packet.add 18 q3417 (Packet.add 4 p306 (Packet.add 13 p307 (Packet.add 19 p310 (partial_zero s))))))))))))) (by decide +kernel)
lemma q3435 : Good s t3435 := Bundle.recover ready fiveMask_ok wiredM25R9S0 20 (by decide) t3435 p285 (by decide +kernel) (by decide +kernel)
lemma q3436 : Good s t3436 := Bundle.recover ready fiveMask_ok wiredM25R6S0 5 (by decide) t3436 q2098 (by decide +kernel) (by decide +kernel)
lemma p312 : Good s v312 := Short.verify (d:=stride) hs stream_ok v312 [(0xdaf57a1914aaae7dae73be8e0d000000000000000000000000000000000000000000000000000000,group37), (0x17638e9859003da0001ab1ad4bc5f97e81ece77586f2335f81af6e94ee9d9f058ef06a85a4a1b390,group38), (0xbb200d16e3322fcce591c864760787a207878014cc2cd696e999f77f4072f2018ab11aad80560167,group39), (0x683,group40), (0x38d0998000005f7e4c00000000000000000000000000000000000000000000000000000000000000,group42), (0x3a0af725073890dd08a8417e03a2e2cc1,group43), (0x26000000000000000000000000000000000000000000000000000,group44), (0x1300000000000000000000000000000000000000000000000000000000000000000,group57)] (Packet.join (Packet.add 27 q3435 (Packet.add 4 q3436 (Packet.add 11 q3433 (Packet.add 16 q3431 (Packet.add 18 q3434 (Packet.add 9 q3428 (Packet.add 28 q3419 (Packet.add 24 q3420 (Packet.add 7 q3421 (Packet.add 12 q3422 (Packet.add 8 q3423 (Packet.add 15 q3424 (Packet.add 4 q3425 (Packet.add 3 q3426 (Packet.add 26 q3429 (Packet.add 23 p308 (partial_zero s))))))))))))))))) (Packet.add 1 p309 (partial_zero s))) (by decide +kernel)
lemma q3437 : Good s t3437 := Bundle.recover ready fiveMask_ok wiredM25R6S0 10 (by decide) t3437 p285 (by decide +kernel) (by decide +kernel)
lemma q3438 : Good s t3438 := Bundle.recover ready fiveMask_ok wiredM25R18S0 5 (by decide) t3438 q947 (by decide +kernel) (by decide +kernel)
lemma q3439 : Good s t3439 := Bundle.recover ready fiveMask_ok wiredM25R18S0 10 (by decide) t3439 q941 (by decide +kernel) (by decide +kernel)
lemma q3440 : Good s t3440 := shift hs t3440 2147549185 0x1c610074e50003002ef10057d7000e002c4f00583a0019002eb400585e00130045040031a5001a004afa003202001a0050350032040015004b24003333001a004b310032ea00010050510033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3441 : Good s t3441 := shift hs t3441 2147549216 0x1cc20074e50003002ecb0057d7000e002eb700583a0019002c4f00585e001300453f0031a5001a005069003202001a004afa0032040015005071003333001a004b240032ea0001004b310033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3442 : Good s t3442 := shift hs t3442 2147549184 0x171f0074e500080021180057d70005001c890057fa001c001cc200583a0009001c6100585e00120028c600323f0015002c75003192000a0030a1003290000f002ec70031f40018002ecb003202000d002ef1003204001a002eda0032a90007002c8400321e0005002c420032480002002eb70033330016002c4f0032ea000d002eb40033b6000d004f850016ab001800453f0012d8001700450400130d000f0050690017b80009004afa0013d100130050350017f60013004b020017f4001b0045b80013bb0013004aed001826001400507100235e0005004b24001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3443 : Good s t3443 := shift hs t3443 2147549184 0x1b6400587b00100021180057d7000a001c890057fa0018001cc200583a0017001c6100585e000a0021f200349f00070028c600323f0012002b210031ac001d002ee60031a80003002c750031920012002b8e0031cd0009002b550031ba0012002e980031a60018002be10031a5000d002bfb0031db0019002bce0031f900020030a1003290001e002ec70031f4000f002ecb0032020016002ef10032040010002eda0032a90003002c8400321e000d002c420032480018002eb70033330008002c4f0032ea000d002eb40033b6001d004f850016ab0006004ac900127c0003004a7d0012fc000600453f0012d8001200450400130d0017004aa3001a5b000900453b0015e2001b004a68001a890002004afa0013d100020050350017f6000b004b020017f400010045b80013bb0003004aed001826000b00507100235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3444 : Good s t3444 := shift hs t3444 2147550208 0x1c890074e50003002ec70057d7000e002c8400583a0019002c4200585e0013004a6f0031a5001a004b07003202001a004afc0032040015004b02003333001a0045b80032ea0001004aed0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3445 : Good s t3445 := shift hs t3445 2147549184 0x171f0074e50002001bc80057e4001c0021180057d70004001c890057fa001b001cc200583a0016001c6100585e000d0021f200349f00150028c600323f000a002b210031ac000a002c750031920015002e980031a60018002bfb0031db0005002bce0031f900020030a10032900013002ec70031f40009002ecb0032020018002ef10032040011002eda0032a90014002c8400321e0002002c42003248000c002eb70033330006002c4f0032ea000b002eb40033b6000b004f850016ab0007004a6f0016fc0018004aa3001a5b001b00453b0015e20013004a68001a890014004b0700139a0018004afc00139700110050690017b8000e004afa0013d1000b0050350017f6000b004b020017f4001c0045b80013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3446 : Good s t3446 := Bundle.recover ready fiveMask_ok wiredM25R9S0 25 (by decide) t3446 q2081 (by decide +kernel) (by decide +kernel)
lemma q3447 : Good s t3447 := Bundle.recover ready fiveMask_ok wiredM25R18S0 15 (by decide) t3447 q948 (by decide +kernel) (by decide +kernel)
lemma q3448 : Good s t3448 := Bundle.recover ready fiveMask_ok wiredM25R18S0 20 (by decide) t3448 q951 (by decide +kernel) (by decide +kernel)
lemma q3449 : Good s t3449 := Bundle.recover ready fiveMask_ok wiredM25R18S0 25 (by decide) t3449 q954 (by decide +kernel) (by decide +kernel)
lemma p313 : Good s v313 := Short.verify (d:=stride) hs stream_ok v313 [(0xedca9e1111ef7c7c94de7c0407000000000000000000000000000000000000000000000000000000,group37), (0x701ddca2b706d8d0000e8b305d076c36a7e940145e33cdd4ed383ca1bd169a7093e8bb3057df4e49,group38), (0x8dce04d1d95db89113d3ba89d002b8b2cd3b8019ddb47831c3f0c5b5e68ec301daa7a60a68790191,group39), (0xb83,group40), (0x83331b00000335d16c00000000000000000000000000000000000000000000000000000000000000,group42), (0x140d35340797a1adab4341578113a3982,group43), (0x1a000000000000000000000000000000000000000000000000000,group44), (0x500000000000000000000000000000000000000000000000000000000000000000,group57)] (Packet.join (Packet.add 23 q3437 (Packet.add 8 q3438 (Packet.add 29 q3439 (Packet.add 15 q3440 (Packet.add 18 q3441 (Packet.add 26 q3442 (Packet.add 30 q3443 (Packet.add 4 q3444 (Packet.add 30 q3445 (Packet.add 8 q3446 (Packet.add 29 q3436 (Packet.add 1 q3447 (Packet.add 15 q3433 (Packet.add 6 q3431 (Packet.add 4 q3434 (Packet.add 28 q3448 (partial_zero s))))))))))))))))) (Packet.add 21 q3419 (Packet.add 15 q3449 (Packet.add 21 q3420 (Packet.add 22 q3421 (Packet.add 23 q3422 (Packet.add 18 q3423 (Packet.add 9 q3424 (Packet.add 9 q3425 (Packet.add 3 q3426 (Packet.add 13 q3429 (Packet.add 9 p308 (Packet.add 16 p309 (Packet.add 13 p312 (partial_zero s))))))))))))))) (by decide +kernel)
lemma q3450 : Good s t3450 := Bundle.recover ready fiveMask_ok wiredM25R3S0 10 (by decide) t3450 p285 (by decide +kernel) (by decide +kernel)
lemma q3451 : Good s t3451 := shift hs t3451 2147517440 0x12c80074e500020016de0057e4001c001c890057d70004001c840057fa001b00186700583a001600184800585e000d001d4200349f001500263500323f000a00273f0031ac000a002c8e0031920015002be10031a600180028560031db00050028480031f90002002ec70032900013002eda0031f40009002c840032020018002c420032040011002ec40032a90014002c3c00321e0002002c8d003248000c002c56003333000600291f0032ea000b002c250033b6000b004a050016ab0007004a990016fc0018004533001a5b001b0040810015e2001300452c001a890014004adf00139a0018004af90013970011004b020017b8000e0045b80013d1000b004aed0017f6000b004b3b0017f4001c0046150013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3452 : Good s t3452 := Bundle.recover ready fiveMask_ok wiredM25R9S0 30 (by decide) t3452 q2073 (by decide +kernel) (by decide +kernel)
lemma p314 : Good s v314 := Short.verify (d:=stride) hs stream_ok v314 [(0x661d799408a12a1309a1c0055a417b4434c4bd061ce0055c5822fa6375136100e0862d540000000,packedGroup1), (0x1800140,packedGroup2), (0x200688360cd41b02b8203c10000cd88000a02e1c70137b383c05325d40000400000000000000000,packedGroup3), (0xc84471e97e982a093e9b06d20001a00000000000002a002d40600000001a0010000400001e01ec02,group4), (0x96da7997931dca1f2ac8b04743e504d13ae361eed6dcbe2fcfc870e7f4165801ce9b2b40a430334e,group5), (0xcf0800a000060008400033c00003a4e032c9cc0002e9dcb3675717273ac87c9bc3984af4dc862185,group6), (0xebaf14a8c2921ba6d40a6c003281307a60cf8062e9c9bf4c9,group7), (0x90300c8000000050580500d4c64400000000000000000,group9), (0x8800000000000000000000000000000000000000000000000000000000000000000000,group10), (0xb00abb2cf8184246cee08020000240000900000000000,group11), (0xf3330bf0ea5bf9c72ba38bb3140ae5ccc34e9b2b64a9481c0b19c0100000000000000001400e8000,group13), (0x197cf880bb4b8383321bec6e7ea5cb24ba2de9e4bc13cabe10e993bd7b9524636d48533df272664c,group14), (0x4acf1d7645bd987df8a0367578921188fc770b635aaccf21f54d620c001004800038000006000000,group15), (0x70000240003c0000140c00000001ca598d03f36b57126831c76ccf0de0634481389553540d9c611,group16), (0xd0fda1ee415ae81edb14b452ddade0952910c3c054dd2078e5650bc7000035800002a00000000320,group17), (0xab8009001a002800138003cac1c000c81da32301389cfea61c7476f679c7a8e01d52f4d87d626cca,group18), (0xa080cc41d726807703bb0100b58014068a7b00006801c045c004c1b500c207100f4dd80410205f40,group19), (0x40002400380006520d036020000855781f9e2620ca6aaa6df188c55faeda7bf45cd16c4994400,group20), (0x4281c020207838803004a80675d8607a81b03ee05b00a058c078320ea40b04ca62d4400000080014,group21), (0x3323a1e951f00844358ae7aedccfdcca8043bc00e4c40031c00528604b809025403f00ed00400ba0,group22), (0x5ea280dc0baa030479a5c5ce378413a803a0cbcf63de26bd715d74d7631eac64c4971b38ca108f2,group23), (0x201b00180000c9ccea0d000098000ed0000000a044000011180a3d97019,group24), (0xb854a3cd8bf1aa0068815d04acede0e8005000000000048002002110ee5307400a82400001803000,group25), (0xacc1282a7d3a120bef2a4726b668003f80aae0159493a1e5e7b31287e4f6dc9e22e5fce470d819ae,group26), (0x497b390a595b33473a1ebc1514884678ddeb0217c70084e873a47d26e006a2c0e1c8f695211e4c28,group27), (0x8f6913e6a6cee567a01a0643e06e4c056408b8145fbb4dcf80056e07fa4a04300202b2ebd4a2bd43,group28), (0x4c1d54647a453270199691d640f1580e9e28f5efe062b63a7edcef824d817af25b4ee1b4860d51a8,group29), (0xb1bc40f74ebcefaa04f8c2fc483ab962dc9e75ec357d469f0b2a1f085cc6723d4a7515721d06218d,group30), (0xeac7c8897d93723ea2d26a44404171d48b6904bcae37400c0a80a77bd2be45a7f2ca5c0d8eb0b83,group31), (0xc000b06000e02b4b374f07a3c020009c5de9184b07a22a83747180091300379f6b94c7c8e7a4547a,group32), (0x3a048003000000001a0034550d8070000100000300002416002808800900000002800008005400,group33), (0x6000e000006c00001ae0000102c0020000a0340000060200088000301a0034006001578000703a4,group34), (0x7000000000001e000220e001602400c941b0000040000280000101d002a0b8005,group35), (0x6ae0055398000000000000000000000000000000,group36), (0x1335b95d351f3167d615497a03000088000000000006c00000000000000000000000800000000000,group37), (0xa9e06db62702c6f00008d191b2f2e8c487c6ecd8461d6e7a5783bb19cd853b0cacd93e8d83c1ba4a,group38), (0x719204a1cb590886a05ace3ab3e14f09eae080134bbdb147c81964af34bc4cc1690077063b2501a6,group39), (0x5fb8d0e69619c0081ceca27e6cf1e296a8993553689a7a22035d06df9ac5e5f1c1bde1f7ac9dbc6,group40), (0x9bc0b93a10b089417b1681912974a1de86a6fa744752388bd15257c05eed126545795f62b7955a,group41), (0x38000341f6f767d80b5afa8dc45261cfad8cec3917ca3da7706160d7798ed5671468d9ae468978,group42), (0x25456abc56349e4801e6894f1247143887dc14f51a66589400001800015950ec5f8002000000000,group43), (0x1df3e99c957040005c0300000001607a6d5178e9939193042298483eee6dcdf7bd6f0a2989a80000,group44), (0xdd154ab31a91131228a81af43c696175605735aee8ddaef8490496b3b2f5f001a8e798d842705fa6,group45), (0x505e3963c821df64f2be41aa9bef07a8ee74f176ebcb1e43c9c34e6274c9940d26c8ae7c14eab5e1,group46), (0xb809d6c661142c06c9b89204347952ebdae1f756e5cafcb047ac947e1fdaa0c10be6a2a5b8a5829c,group47), (0x580504c080101e059f8e7a1d79a2031e617dabe4dd0e9e2c9c00078a0321a1499e98ea914f831b0,group48), (0x6c0e084a0dce60010005801605400edca021800f000080262cf080000a000040b180004c0502810,group49), (0x1037658e06061fbee5d6a00730281c6434080203001342cafd6180478060dc2260080bb800201180,group50), (0x902b271460ae2cc4cf52aa72245a04ba02da49809dadb7d5c4d93800a484283d6985da5cc80f0e23,group51), (0x7bb7cb10d3845ae655503568eef24878c6a4a9f0a0fc1228f79cc99f09c55001d9645068e23a8ce5,group52), (0xd9c254e4cf1d737c52537a330962cc3c6cfc3794ad0eb9922f268aa4e07d9809c6522aea5c6441cc,group53), (0x4e17cde3371ce651b11e612a85c0f4d834aaf2f192f276be07da74b19090bea8a3bf2b0a7cd2bcbc,group54), (0x80cf98711cae2bb1abc93815dd5ccf7d5650146006a9ab324d142dc7ebab951383936331fd0bdcaa,group55), (0x7b6d12a6718be97c8672c8a2686222d40d6431d26e990496836c327796c632356ba29c5c881eb201,group56), (0x377087e1c055a560737e36cefb31c4330f5c853670c6ecd957deb1a22510df5ba9bc3946173833d1,group57)] (Packet.join (Packet.add 20 q3450 (Packet.add 11 q3451 (Packet.add 23 q3452 (Packet.add 19 q3440 (Packet.add 1 q3441 (Packet.add 17 q3442 (Packet.add 14 q3443 (Packet.add 26 q3444 (Packet.add 25 q3445 (Packet.add 25 q3446 (Packet.add 14 q3436 (Packet.add 26 q3433 (Packet.add 7 q3431 (Packet.add 8 q3434 (Packet.add 24 q3428 (Packet.add 21 q3419 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 18 q3420 (Packet.add 20 q3421 (Packet.add 27 q3422 (Packet.add 2 q3423 (Packet.add 1 q3424 (Packet.add 2 q3426 (Packet.add 29 q3429 (Packet.add 19 q3406 (Packet.add 1 q3407 (Packet.add 24 q3408 (Packet.add 8 q3409 (Packet.add 19 q3410 (Packet.add 16 q3411 (Packet.add 8 q3415 (Packet.add 2 q3412 (Packet.add 9 q3416 (partial_zero s))))))))))))))))) (Packet.add 13 q3417 (Packet.add 25 p306 (Packet.add 5 p307 (Packet.add 21 p311 (partial_zero s))))))) (by decide +kernel)
lemma q3453 : Good s t3453 := Bundle.recover ready fiveMask_ok wiredM25R0S0 10 (by decide) t3453 p285 (by decide +kernel) (by decide +kernel)
lemma q3454 : Good s t3454 := shift hs t3454 2147518464 0x1c840074e50003002eda0057d7000e002c3c00583a0019002c8d00585e0013004a990031a5001a004adf003202001a004af90032040015004b3b003333001a0046150032ea0001004aea0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p315 : Good s v315 := Short.verify (d:=stride) hs stream_ok v315 [(0x6b0689fa03d1b63f2f8bb3c47a996b3cbdaf9714f2024cec027302b2952bbe97c2aabe45e000000,packedGroup1), (0x700360,packedGroup2), (0x1c1ae0360d280401f1203401b82e0500004f67444e621c8e6f26349cc0005c00000000000000000,packedGroup3), (0xa58b431ead501409507d00480000c002400000000000006f4070120000090010006c000036075c11,group4), (0x64e4fc5057189b1c38e4327a86bca16f8e896a3c246614e54c0b0f4ea815a8006a4415b9c6c06428,group5), (0x7c320cf76006800c4a608f00000120580aabab1a09efc4e5105b6bea9367c854ef0e53ca08cd66b4,group6), (0x5ecd40dcb8d5781ceaa8440007dc1600d207bc01acc6d67411,group7), (0x302e0d0000000030301505de99e000000000000000000,group9), (0x5000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x1017a7d8b385d9c22380283c000260025270000000000,group11), (0x606e30030c65772be199ccc4cdca211b8aece7c83bb922b80cee4000000000000000000780008000,group13), (0xa91b18004da20e7ca3a65a49de4d055ee49aead1793b6b3240387d5b05dc7cefca6fa15093e485bc,group14), (0x644fd7a6a68d94654aae9303b8e679005d94fb99d6c946c96113e404001406000054000012000000,group15), (0x480006c000700000180400000000ae9e818cd3676fac9551b63e54ac4e123c926cc6305bc13d5e9,group16), (0x312b2b12935a60cde034a8384ea612d396942430baf75d3b2997127b0000a38000026000000000c0,group17), (0x7ac00b80120016002c80026e38c000b470e4a198291f8f1e6dca9c30df4ddb2ca92cfb51af12ae04,group18), (0xf8188fbd7dac0fc01ec00c07b800306f2ee6400480160216006016c01300160051de50629d071c0,group19), (0xc79a90014005c00000a08032050015016a980e845ed001f2613cb4f1609554a772700a578a2b27a0,group20), (0x7180406180880600101bb0168648c0bc80d01c007280702b00c832099818c31e66f800000002000b,group21), (0xa19b44a6de9f2b8bd6078576df45e14c12b140035040035a0051c0004c000243051e05ec1401800,group22), (0x50b12935c28161588128330d5e841634daa85a10218a44ca0999f0ed928b4497b81eb4870dd5fce,group23), (0xc000000000000000000000000000000000001c03800f00db1a66955003,group24), (0x76cb35a52b74c712b4b6a2c1dc794e58000000000000000000000000000000000780000000d00000,group25), (0x4c3a6a9d48802203ce4cc97c020500af01e0a801bdf704fa8f0904cd1e7eb92c93d69d918a4e1a7e,group26), (0x43217b82359d1b7538b7f4e97031435d1fae623dd08cd125a57a59d9d08d4e9ac0ea6c826775da11,group27), (0x31dacf1a6a95480a0bc401f60007c6000201100e51224ee25b05320090790598048301367d64d3dc,group28), (0x6b6b9e66d194eb005b7418381d4c2dd51946a7638ed0d5a6382dde5699588698c434fe20d0ebd647,group29), (0x306a19c192978125711677047077432269151fe95161306498337bf1396f11a1cd0149421308df5,group30), (0x7cb44dc376ac6cfce389e4597122863e6780178270882dab4ab8000000058e45088df91f7c08470a,group31), (0x540000115f708b03911035004e60d923837e83932c17e68c07f20044f5ad9d733a3c20ab15,group32), (0x68000000000001e00000000000000000260000000000600000d800000000002270000000000,group33), (0x800001000000000000000000180000000000e00000000000000000018000000280000000000205,group34), (0xc000000000000000000040000014000001c0000000000d0000000140000028000,group35), (0x238d5d8c2d000000000000000000000000000000,group36), (0xc0000000000011400000000000000000000002600000000000,group37), (0xc38c00000000000000000000000000003a0b0016bb01050ca8f7a89a1b456d000000000000000000,group39), (0x2400ea73afd98fc34e3ed9d0203dafd457634e2ed740330cc898dd251df89a8cff1b16bec0208c3e,group40), (0x152c310d605902372b7756e8d3784b69f5dd699c9a1e90d93d344fd1a0ab5df44347190b8c711caa,group41), (0x320000054c995d1000000159df2374400000000000000000000005cb0821f40327328d53821b22,group42), (0xc238f3147028a076a9408a2176addb727a5b3cc18d9a56f440000120000b1b9d3e8c006000000000,group43), (0xdebcd0dccc1da28cc0081dc938e7a0000000001373cdc996bd25b525db7390404a23170aaf96792d,group44), (0x397bd8f3b8947a6c6d6462461ee5175db14cdbd8a910b75da19444dc11196efc247a0ada2ded3eda,group45), (0x479c553a960a19cc05537eac37cf1b437b1b85f2461a5d32d5f20849120109f4b5877416652d8fb7,group46), (0xc0795ee363aa0840f0ed1cb7bd9767307b8e26cc8631b9354a188bc1a5ac6b5538d9449a1bd769d8,group47), (0x4404064100041002899c237023a6d7f936df1a5d1f7eb74513e9fc5eaeabbf539365d819e7c488e,group48), (0x4c0388afdab160044001800303c00a88276e400e80008004d7e620003a000080320000740f02811,group49), (0x86ac52479cb8f9e5ab0f028d03c0b97500403c500323c30a92900d5004095584058188001e07720,group50), (0xf38965bbac3dc2e2f0aaeecc8842a62b263d40d13b0499720de2907a20a8c36d14a4e2e02f42482d,group51), (0x6154787b47587aed4ca4c438ba64596428ad2198eba560258654e43499e1104c91ca453baf712f85,group52), (0x1c8e40d16cade866c04966693137d6945205016d9e5105457b65b6971895a2e65ab0c889e8b2d2ab,group53), (0xbfa47bd7dc5a382d3b4505c5751d1ce1a73bd22ae538aef3c854b508d28566e089328f3871d2308a,group54), (0x468f4f3ca9cad695d01e9322f7a235f93d950131b5850a2b5c99c4c818b6abba1d0043da10f1af1,group55), (0x677da2053ad3206a1d22a3b4b9b74edcd7ecd8a2e8786b0a07ece519a36fc893ac1abceb8ce40041,group56), (0xcb83bd80000000c06c7858e4cf58bc5da57a1c3e2d6a5a79061edbbe07331c7bb4b0f4cb5e99db1a,group57)] (Packet.join (Packet.add 2 q3453 (Packet.add 29 q3454 (Packet.add 1 q3451 (Packet.add 24 q3452 (Packet.add 15 q3440 (Packet.add 10 q3441 (Packet.add 14 q3442 (Packet.add 9 q3443 (Packet.add 12 q3444 (Packet.add 26 q3445 (Packet.add 8 q3446 (Packet.add 11 q3436 (Packet.add 20 q3433 (Packet.add 9 q3431 (Packet.add 22 q3434 (Packet.add 15 q3428 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 14 q3419 (Packet.add 22 q3420 (Packet.add 27 q3421 (Packet.add 18 q3422 (Packet.add 13 q3423 (Packet.add 7 q3424 (Packet.add 28 q3425 (Packet.add 14 q3426 (Packet.add 23 q3429 (Packet.add 23 q3406 (Packet.add 5 q3408 (Packet.add 22 q3409 (Packet.add 23 q3410 (Packet.add 19 q3411 (Packet.add 2 q3415 (Packet.add 14 q3412 (partial_zero s))))))))))))))))) (Packet.add 10 q3416 (Packet.add 11 q3417 (Packet.add 13 p306 (Packet.add 14 p307 (Packet.add 23 p310 (Packet.add 4 p311 (Packet.add 6 p314 (partial_zero s)))))))))) (by decide +kernel)
lemma q3455 : Good s t3455 := Bundle.recover ready fiveMask_ok wiredM25R15S0 0 (by decide) t3455 p283 (by decide +kernel) (by decide +kernel)
lemma q3456 : Good s t3456 := Bundle.recover ready fiveMask_ok wiredM25R18S0 30 (by decide) t3456 p208 (by decide +kernel) (by decide +kernel)
lemma q3457 : Good s t3457 := Bundle.recover ready fiveMask_ok wiredM25R18S0 35 (by decide) t3457 p209 (by decide +kernel) (by decide +kernel)
lemma q3458 : Good s t3458 := Bundle.recover ready fiveMask_ok wiredM25R18S0 40 (by decide) t3458 p210 (by decide +kernel) (by decide +kernel)
lemma q3459 : Good s t3459 := shift hs t3459 1174437888 0x1eb20074e50003002f900057d7000e002d7b00583a0019002d4700585e001300464c0031a5001a004b99003202001a004bbb0032040015004bba003333001a00474c0032ea0001004bf10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def cells58 : List ℕ := [rawCell3712, rawCell3713, rawCell3714, rawCell3715, rawCell3716, rawCell3717, rawCell3718, rawCell3719, rawCell3720, rawCell3721, rawCell3722, rawCell3723, rawCell3724, rawCell3725, rawCell3726, rawCell3727, rawCell3728, rawCell3729, rawCell3730, rawCell3731, rawCell3732, rawCell3733, rawCell3734, rawCell3735, rawCell3736, rawCell3737, rawCell3738, rawCell3739, rawCell3740, rawCell3741, rawCell3742, rawCell3743, rawCell3744, rawCell3745, rawCell3746, rawCell3747, rawCell3748, rawCell3749, rawCell3750, rawCell3751, rawCell3752, rawCell3753, rawCell3754, rawCell3755, rawCell3756, rawCell3757, rawCell3758, rawCell3759, rawCell3760, rawCell3761, rawCell3762, rawCell3763, rawCell3764, rawCell3765, rawCell3766, rawCell3767, rawCell3768, rawCell3769, rawCell3770, rawCell3771, rawCell3772, rawCell3773, rawCell3774, rawCell3775]
noncomputable def group58 : Short.Bucket s stream stride := ⟨cells58,by decide +kernel,directPush (x:=rawCell3712) (by decide +kernel) q3406 (directPush (x:=rawCell3713) (by decide +kernel) q3407 (directPush (x:=rawCell3714) (by decide +kernel) q3408 (directPush (x:=rawCell3715) (by decide +kernel) q3409 (directPush (x:=rawCell3716) (by decide +kernel) q3410 (directPush (x:=rawCell3717) (by decide +kernel) q3411 (directPush (x:=rawCell3718) (by decide +kernel) q3412 (directPush (x:=rawCell3719) (by decide +kernel) p306 (directPush (x:=rawCell3720) (by decide +kernel) q3413 (directPush (x:=rawCell3721) (by decide +kernel) q3414 (directPush (x:=rawCell3722) (by decide +kernel) q3415 (directPush (x:=rawCell3723) (by decide +kernel) q3416 (directPush (x:=rawCell3724) (by decide +kernel) q3417 (directPush (x:=rawCell3725) (by decide +kernel) p307 (directPush (x:=rawCell3726) (by decide +kernel) q3418 (directPush (x:=rawCell3727) (by decide +kernel) q3419 (directPush (x:=rawCell3728) (by decide +kernel) q3420 (directPush (x:=rawCell3729) (by decide +kernel) q3421 (directPush (x:=rawCell3730) (by decide +kernel) q3422 (directPush (x:=rawCell3731) (by decide +kernel) q3423 (directPush (x:=rawCell3732) (by decide +kernel) q3424 (directPush (x:=rawCell3733) (by decide +kernel) q3425 (directPush (x:=rawCell3734) (by decide +kernel) q3426 (directPush (x:=rawCell3735) (by decide +kernel) p308 (directPush (x:=rawCell3736) (by decide +kernel) q3427 (directPush (x:=rawCell3737) (by decide +kernel) q3428 (directPush (x:=rawCell3738) (by decide +kernel) q3429 (directPush (x:=rawCell3739) (by decide +kernel) p309 (directPush (x:=rawCell3740) (by decide +kernel) q3430 (directPush (x:=rawCell3741) (by decide +kernel) q3431 (directPush (x:=rawCell3742) (by decide +kernel) p310 (directPush (x:=rawCell3743) (by decide +kernel) q3432 (directPush (x:=rawCell3744) (by decide +kernel) q3433 (directPush (x:=rawCell3745) (by decide +kernel) q3434 (directPush (x:=rawCell3746) (by decide +kernel) p311 (directPush (x:=rawCell3747) (by decide +kernel) q3435 (directPush (x:=rawCell3748) (by decide +kernel) q3436 (directPush (x:=rawCell3749) (by decide +kernel) p312 (directPush (x:=rawCell3750) (by decide +kernel) q3437 (directPush (x:=rawCell3751) (by decide +kernel) q3438 (directPush (x:=rawCell3752) (by decide +kernel) q3439 (directPush (x:=rawCell3753) (by decide +kernel) q3440 (directPush (x:=rawCell3754) (by decide +kernel) q3441 (directPush (x:=rawCell3755) (by decide +kernel) q3442 (directPush (x:=rawCell3756) (by decide +kernel) q3443 (directPush (x:=rawCell3757) (by decide +kernel) q3444 (directPush (x:=rawCell3758) (by decide +kernel) q3445 (directPush (x:=rawCell3759) (by decide +kernel) q3446 (directPush (x:=rawCell3760) (by decide +kernel) q3447 (directPush (x:=rawCell3761) (by decide +kernel) q3448 (directPush (x:=rawCell3762) (by decide +kernel) q3449 (directPush (x:=rawCell3763) (by decide +kernel) p313 (directPush (x:=rawCell3764) (by decide +kernel) q3450 (directPush (x:=rawCell3765) (by decide +kernel) q3451 (directPush (x:=rawCell3766) (by decide +kernel) q3452 (directPush (x:=rawCell3767) (by decide +kernel) p314 (directPush (x:=rawCell3768) (by decide +kernel) q3453 (directPush (x:=rawCell3769) (by decide +kernel) q3454 (directPush (x:=rawCell3770) (by decide +kernel) p315 (directPush (x:=rawCell3771) (by decide +kernel) q3455 (directPush (x:=rawCell3772) (by decide +kernel) q3456 (directPush (x:=rawCell3773) (by decide +kernel) q3457 (directPush (x:=rawCell3774) (by decide +kernel) q3458 (directPush (x:=rawCell3775) (by decide +kernel) q3459 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q3460 : Good s t3460 := Bundle.recover ready fiveMask_ok wiredM25R18S0 45 (by decide) t3460 p211 (by decide +kernel) (by decide +kernel)
lemma q3461 : Good s t3461 := Bundle.recover ready fiveMask_ok wiredM25R18S0 50 (by decide) t3461 p212 (by decide +kernel) (by decide +kernel)
lemma q3462 : Good s t3462 := Bundle.recover ready fiveMask_ok wiredM25R18S0 55 (by decide) t3462 p213 (by decide +kernel) (by decide +kernel)
lemma q3463 : Good s t3463 := Bundle.recover ready fiveMask_ok wiredM25R18S1 0 (by decide) t3463 p215 (by decide +kernel) (by decide +kernel)
lemma q3464 : Good s t3464 := Bundle.recover ready fiveMask_ok wiredM25R18S1 5 (by decide) t3464 p216 (by decide +kernel) (by decide +kernel)
lemma q3465 : Good s t3465 := shift hs t3465 1175453696 0x1e8d0074e50003002d260057d7000e002d5400583a0019002d5b00585e0013004b4f0031a5001a004676003202001a00469d0032040015004bc0003333001a0046c10032ea0001004bcf0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3466 : Good s t3466 := Bundle.recover ready fiveMask_ok wiredM25R18S1 10 (by decide) t3466 p217 (by decide +kernel) (by decide +kernel)
lemma q3467 : Good s t3467 := Bundle.recover ready fiveMask_ok wiredM25R18S1 15 (by decide) t3467 p218 (by decide +kernel) (by decide +kernel)
lemma q3468 : Good s t3468 := Bundle.recover ready fiveMask_ok wiredM25R18S1 20 (by decide) t3468 p306 (by decide +kernel) (by decide +kernel)
lemma q3469 : Good s t3469 := Bundle.recover ready fiveMask_ok wiredM25R18S1 25 (by decide) t3469 p307 (by decide +kernel) (by decide +kernel)
lemma q3470 : Good s t3470 := Bundle.recover ready fiveMask_ok wiredM25R18S1 30 (by decide) t3470 p310 (by decide +kernel) (by decide +kernel)
lemma q3471 : Good s t3471 := Bundle.recover ready fiveMask_ok wiredM25R18S1 35 (by decide) t3471 p311 (by decide +kernel) (by decide +kernel)
lemma q3472 : Good s t3472 := Bundle.recover ready fiveMask_ok wiredM25R18S1 40 (by decide) t3472 p314 (by decide +kernel) (by decide +kernel)
lemma q3473 : Good s t3473 := Bundle.recover ready fiveMask_ok wiredM25R18S1 45 (by decide) t3473 p315 (by decide +kernel) (by decide +kernel)
lemma p316 : Good s v316 := Short.verify (d:=stride) hs stream_ok v316 [(0x6df08b80000000000000000000000000000000000000000000000000000000000000000000000000,group58)] (Packet.add 13 q3460 (Packet.add 22 q3461 (Packet.add 5 q3462 (Packet.add 30 q3463 (Packet.add 28 q3464 (Packet.add 13 q3465 (Packet.add 2 q3466 (Packet.add 20 q3467 (Packet.add 14 q3468 (Packet.add 28 q3469 (Packet.add 5 q3470 (Packet.add 28 q3471 (Packet.add 15 q3472 (Packet.add 4 q3473 (partial_zero s))))))))))))))) (by decide +kernel)
lemma q3474 : Good s t3474 := Bundle.recover ready fiveMask_ok wiredM25R15S0 5 (by decide) t3474 p281 (by decide +kernel) (by decide +kernel)
lemma q3475 : Good s t3475 := Bundle.recover ready fiveMask_ok wiredM25R18S1 50 (by decide) t3475 p206 (by decide +kernel) (by decide +kernel)
lemma q3476 : Good s t3476 := shift hs t3476 1174405121 0x1ecb0074e50003002d470057d7000e002db600583a0019002f9900585e00130047000031a5001a00474c003202001a004bf10032040015004c2c003333001a004c310032ea00010050a10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3477 : Good s t3477 := shift hs t3477 1174405152 0x1ee60074e50003002d7b0057d7000e002f8900583a0019002db600585e00130046b80031a5001a004bba003202001a00474c00320400150050bb003333001a004c2c0032ea0001004c310033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3478 : Good s t3478 := shift hs t3478 1174405120 0x19820074e50008001eb20057d70005001e660057fa001c001ee600583a0009001ecb00585e0012002ec600323f00150031c1003192000a002f90003290000f002d660031f40018002d7b003202000d002d47003204001a002f740032a90007002da000321e0005002d870032480002002f890033330016002db60032ea000d002f990033b6000d004b170016ab00180046b80012d8001700470000130d000f004bba0017b8000900474c0013d10013004bf10017f60013004bb20017f4001b0047170013bb0013004bdc00182600140050bb00235e0005004c2c001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3479 : Good s t3479 := shift hs t3479 1174405120 0x33c000587b0010001eb20057d7000a001e660057fa0018001ee600583a0017001ecb00585e000a00286b00349f0007002ec600323f00120031b40031ac001d0032680031a800030031c100319200120032650031cd00090032400031ba0012002d260031a60018002ce70031a5000d002d540031db0019002d5b0031f90002002f90003290001e002d660031f4000f002d7b0032020016002d470032040010002f740032a90003002da000321e000d002d870032480018002f890033330008002db60032ea000d002f990033b6001d004b170016ab000600467600127c000300469d0012fc00060046b80012d8001200470000130d0017004bc0001a5b00090046c10015e2001b004bcf001a89000200474c0013d10002004bf10017f6000b004bb20017f400010047170013bb0003004bdc001826000b0050bb00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3480 : Good s t3480 := shift hs t3480 1174406144 0x1e660074e50003002d660057d7000e002da000583a0019002d8700585e0013004b370031a5001a0046b1003202001a0046d70032040015004bb2003333001a0047170032ea0001004bdc0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3481 : Good s t3481 := shift hs t3481 1174405120 0x19820074e50002001e8d0057e4001c001eb20057d70004001e660057fa001b001ee600583a0016001ecb00585e000d00286b00349f0015002ec600323f000a0031b40031ac000a0031c10031920015002d260031a60018002d540031db0005002d5b0031f90002002f900032900013002d660031f40009002d7b0032020018002d470032040011002f740032a90014002da000321e0002002d87003248000c002f890033330006002db60032ea000b002f990033b6000b004b170016ab0007004b370016fc0018004bc0001a5b001b0046c10015e20013004bcf001a8900140046b100139a00180046d70013970011004bba0017b8000e00474c0013d1000b004bf10017f6000b004bb20017f4001c0047170013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3482 : Good s t3482 := shift hs t3482 2147483651 0x21a90074e50003002ecc0057d7000e002f5300583a00190030b700585e0013004ad30031a5001a004b49003202001a00505f00320400150050de003333001a0050c90032ea00010055f20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3483 : Good s t3483 := shift hs t3483 2147483682 0x1d6e0074e50003002c5d0057d7000e002f1a00583a0019002f5300585e00130045740031a5001a004b35003202001a004b4900320400150050c8003333001a0050de0032ea00010050c90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3484 : Good s t3484 := shift hs t3484 2147483713 0x1d780074e50003002c770057d7000e002f2800583a0019002f1a00585e00130045b60031a5001a004b50003202001a004b350032040015005130003333001a0050c80032ea00010050de0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3485 : Good s t3485 := shift hs t3485 2147483744 0x21c40074e50003002eb80057d7000e0030e300583a0019002f2800585e0013004ade0031a5001a00509c003202001a004b5000320400150055f4003333001a0051300032ea00010050c80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3486 : Good s t3486 := shift hs t3486 2147483712 0x182b0074e50008001d0d0057d70005001d0c0057fa001c0021c400583a0009001d7800585e0012002c0800323f0015002b78003192000a002eb7003290000f002c560031f40018002eb8003202000d002c77003204001a002eb10032a90007002eed00321e0005002c9400324800020030e30033330016002f280032ea000d002f1a0033b6000d004a5e0016ab0018004ade0012d800170045b600130d000f00509c0017b80009004b500013d10013004b350017f6001300508b0017f4001b004b780013bb0013004b5100182600140055f400235e0005005130001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3487 : Good s t3487 := shift hs t3487 2147483712 0x1be800587b0010001d0d0057d7000a001d0c0057fa00180021c400583a0017001d7800585e000a00267c00349f0007002c0800323f0012002b380031ac001d002b820031a80003002b780031920012002e4c0031cd0009002be20031ba0012002bf10031a60018002beb0031a5000d002ed00031db0019002c590031f90002002eb7003290001e002c560031f4000f002eb80032020016002c770032040010002eb10032a90003002eed00321e000d002c9400324800180030e30033330008002f280032ea000d002f1a0033b6001d004a5e0016ab0006004ad500127c00030045a80012fc0006004ade0012d800120045b600130d0017005081001a5b0009004b560015e2001b004b32001a890002004b500013d10002004b350017f6000b00508b0017f40001004b780013bb0003004b51001826000b0055f400235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3488 : Good s t3488 := shift hs t3488 2147484674 0x1cf60074e50003002c250057d7000e002c7400583a0019002f1300585e0013004aba0031a5001a00461d003202001a004ada0032040015004b51003333001a004b5f0032ea00010050620033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3489 : Good s t3489 := shift hs t3489 2147484705 0x189f0074e5000300291f0057d7000e002c9400583a0019002c7400585e001300458d0031a5001a004602003202001a00461d0032040015004b78003333001a004b510032ea0001004b5f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3490 : Good s t3490 := shift hs t3490 2147484736 0x1d0c0074e50003002c560057d7000e002eed00583a0019002c9400585e0013004a840031a5001a004b52003202001a004602003204001500508b003333001a004b780032ea0001004b510033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3491 : Good s t3491 := shift hs t3491 2147484704 0x12e40074e500080018670057d70005001cc50057fa001c001d0c00583a000900189f00585e00120028a000323f0015002b65003192000a002c84003290000f002c3c0031f40018002c56003202000d00291f003204001a002ede0032a90007002eb100321e0005002ca00032480002002eed0033330016002c940032ea000d002c740033b6000d0044760016ab0018004a840012d8001700458d00130d000f004b520017b800090046020013d1001300461d0017f600130050b40017f4001b004bab0013bb0013004b2d001826001400508b00235e0005004b78001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3492 : Good s t3492 := shift hs t3492 2147485697 0x1c900074e50003002c8d0057d7000e002ca000583a0019002ecd00585e0013004ace0031a5001a004615003202001a004aea0032040015004bab003333001a004b2d0032ea00010050440033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3493 : Good s t3493 := shift hs t3493 2147485728 0x1cc50074e50003002c3c0057d7000e002eb100583a0019002ca000585e0013004ac80031a5001a004b3b003202001a00461500320400150050b4003333001a004bab0032ea0001004b2d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3494 : Good s t3494 := shift hs t3494 2147485696 0x176c0074e50008001c840057d7000500218e0057fa001c001cc500583a0009001c9000585e00120028ae00323f0015002ee4003192000a002eda003290000f002ec40031f40018002c3c003202000d002c8d003204001a0030bf0032a90007002ede00321e0005002f3d0032480002002eb10033330016002ca00032ea000d002ecd0033b6000d0049a00016ab0018004ac80012d80017004ace00130d000f004b3b0017b800090046150013d10013004aea0017f600130050a20017f4001b004b630013bb001300505500182600140050b400235e0005004bab001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3495 : Good s t3495 := shift hs t3495 2147485696 0x1b5100587b0010001c840057d7000a00218e0057fa0018001cc500583a0017001c9000585e000a0021c500349f00070028ae00323f0012002ae80031ac001d002c8e0031a80003002ee40031920012002b650031cd0009002b810031ba0012002b850031a60018002e900031a5000d002be60031db0019002bdc0031f90002002eda003290001e002ec40031f4000f002c3c0032020016002c8d00320400100030bf0032a90003002ede00321e000d002f3d0032480018002eb10033330008002ca00032ea000d002ecd0033b6001d0049a00016ab000600454600127c000300455b0012fc0006004ac80012d80012004ace00130d0017004a84001a5b000900458d0015e2001b004aba001a8900020046150013d10002004aea0017f6000b0050a20017f40001004b630013bb0003005055001826000b0050b400235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3496 : Good s t3496 := shift hs t3496 2147486720 0x218e0074e50003002ec40057d7000e002ede00583a0019002f3d00585e0013004ffc0031a5001a004b06003202001a004b0c00320400150050a2003333001a004b630032ea00010050550033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3497 : Good s t3497 := shift hs t3497 2147485696 0x176c0074e50002001ba20057e4001c001c840057d7000400218e0057fa001b001cc500583a0016001c9000585e000d0021c500349f00150028ae00323f000a002ae80031ac000a002ee40031920015002b850031a60018002be60031db0005002bdc0031f90002002eda0032900013002ec40031f40009002c3c0032020018002c8d00320400110030bf0032a90014002ede00321e0002002f3d003248000c002eb10033330006002ca00032ea000b002ecd0033b6000b0049a00016ab0007004ffc0016fc0018004a84001a5b001b00458d0015e20013004aba001a890014004b0600139a0018004b0c0013970011004b3b0017b8000e0046150013d1000b004aea0017f6000b0050a20017f4001c004b630013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3498 : Good s t3498 := Bundle.recover ready fiveMask_ok wiredM25R6S0 15 (by decide) t3498 q2073 (by decide +kernel) (by decide +kernel)
lemma q3499 : Good s t3499 := Bundle.recover ready fiveMask_ok wiredM25R18S1 55 (by decide) t3499 q939 (by decide +kernel) (by decide +kernel)
lemma q3500 : Good s t3500 := Bundle.recover ready fiveMask_ok wiredM25R18S2 0 (by decide) t3500 q940 (by decide +kernel) (by decide +kernel)
lemma q3501 : Good s t3501 := Bundle.recover ready fiveMask_ok wiredM25R18S2 5 (by decide) t3501 p127 (by decide +kernel) (by decide +kernel)
lemma q3502 : Good s t3502 := shift hs t3502 2147516418 0x1ce10074e50003002eb40057d7000e002c5d00583a0019002ecc00585e001300452c0031a5001a004b31003202001a0050510032040015004b35003333001a004b490032ea000100505f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3503 : Good s t3503 := shift hs t3503 2147516449 0x18cd0074e50003002c4f0057d7000e002c7700583a0019002c5d00585e00130040810031a5001a004b24003202001a004b310032040015004b50003333001a004b350032ea0001004b490033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3504 : Good s t3504 := shift hs t3504 2147516480 0x1d0d0074e50003002eb70057d7000e002eb800583a0019002c7700585e00130045330031a5001a005071003202001a004b24003204001500509c003333001a004b500032ea0001004b350033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3505 : Good s t3505 := shift hs t3505 2147516448 0x13160074e50008001cc20057d700050018670057fa001c001d0d00583a00090018cd00585e00120028c400323f00150027e6003192000a002ecb003290000f002c840031f40018002eb7003202000d002c4f003204001a002c3c0032a90007002c5600321e000500291f0032480002002eb80033330016002c770032ea000d002c5d0033b6000d004a0b0016ab00180045330012d8001700408100130d000f0050710017b80009004b240013d10013004b310017f60013004b520017f4001b0046020013bb001300461d001826001400509c00235e0005004b50001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3506 : Good s t3506 := shift hs t3506 2147516448 0x175100587b0010001cc20057d7000a0018670057fa0018001d0d00583a00170018cd00585e000a00222200349f00070028c400323f00120027b00031ac001d002b8e0031a800030027e60031920012002b820031cd000900281f0031ba0012002bfb0031a600180028560031a5000d002bf10031db00190028790031f90002002ecb003290001e002c840031f4000f002eb70032020016002c4f0032040010002c3c0032a90003002c5600321e000d00291f0032480018002eb80033330008002c770032ea000d002c5d0033b6001d004a0b0016ab0006004aa300127c000300453b0012fc00060045330012d8001200408100130d0017004ad5001a5b00090045a80015e2001b00458b001a890002004b240013d10002004b310017f6000b004b520017f400010046020013bb000300461d001826000b00509c00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3507 : Good s t3507 := shift hs t3507 2147517441 0x18480074e50003002c420057d7000e00291f00583a0019002c2500585e001300455b0031a5001a0045b8003202001a004aed0032040015004602003333001a00461d0032ea0001004ada0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3508 : Good s t3508 := shift hs t3508 2147517440 0x12c80074e50008001c890057d70005001c840057fa001c00186700583a000900184800585e001200263500323f0015002c8e003192000a002ec7003290000f002eda0031f40018002c84003202000d002c42003204001a002ec40032a90007002c3c00321e0005002c8d0032480002002c56003333001600291f0032ea000d002c250033b6000d004a050016ab00180045460012d8001700455b00130d000f004b020017b800090045b80013d10013004aed0017f60013004b3b0017f4001b0046150013bb0013004aea0018260014004b5200235e0005004602001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3509 : Good s t3509 := Bundle.recover ready fiveMask_ok wiredM25R18S2 10 (by decide) t3509 p126 (by decide +kernel) (by decide +kernel)
lemma q3510 : Good s t3510 := Bundle.recover ready fiveMask_ok wiredM25R18S2 15 (by decide) t3510 p128 (by decide +kernel) (by decide +kernel)
lemma q3511 : Good s t3511 := Bundle.recover ready fiveMask_ok wiredM25R18S2 20 (by decide) t3511 p129 (by decide +kernel) (by decide +kernel)
lemma q3512 : Good s t3512 := Bundle.recover ready fiveMask_ok wiredM25R18S2 25 (by decide) t3512 p130 (by decide +kernel) (by decide +kernel)
lemma q3513 : Good s t3513 := Bundle.recover ready fiveMask_ok wiredM25R18S2 30 (by decide) t3513 p131 (by decide +kernel) (by decide +kernel)
lemma q3514 : Good s t3514 := Bundle.recover ready fiveMask_ok wiredM25R18S2 35 (by decide) t3514 p132 (by decide +kernel) (by decide +kernel)
lemma q3515 : Good s t3515 := Bundle.recover ready fiveMask_ok wiredM25R18S2 40 (by decide) t3515 p133 (by decide +kernel) (by decide +kernel)
lemma q3516 : Good s t3516 := Bundle.recover ready fiveMask_ok wiredM25R18S2 45 (by decide) t3516 p189 (by decide +kernel) (by decide +kernel)
lemma p317 : Good s v317 := Short.verify (d:=stride) hs stream_ok v317 [(0x26b63ae491906c20f58806c60e000000000000000000000000000000000000000000000000000000,group37), (0x3a60220b4906d6f0000814a9442228d322590f4e29e73864aae74c304d0af6ccacd93e8b74abf969,group38), (0x7b7c098c33c90fd9c75d110f853c80942219000accbbd6a0c6be563d86491b4087d681dcda178301,group39), (0x6371,group40), (0xc811d900000713811c00000000000000000000000000000000000000000000000000000000000000,group42), (0x2a0bee4e015f3e91f9b98109031ce4a83,group43), (0x20000000000000000000000000000000000000000000000000000,group44), (0xf00000000000000000000000000000000000000000000000000000000000000000,group57), (0x8c5807824002480bc8a7916e1bf70f201da0026a003c0042e0468ade8e72b8000000000000000000,group58)] (Packet.join (Packet.join (Packet.add 6 q3474 (Packet.add 25 q3475 (Packet.add 12 q3476 (Packet.add 29 q3477 (Packet.add 12 q3478 (Packet.add 28 q3479 (Packet.add 21 q3480 (Packet.add 1 q3481 (Packet.add 5 q3460 (Packet.add 28 q3461 (Packet.add 10 q3462 (Packet.add 7 q3463 (Packet.add 30 q3464 (Packet.add 24 q3465 (Packet.add 11 q3466 (Packet.add 25 q3467 (partial_zero s))))))))))))))))) (Packet.add 4 q3468 (Packet.add 8 q3469 (Packet.add 28 q3470 (Packet.add 8 q3471 (Packet.add 22 q3472 (Packet.add 10 q3473 (Packet.add 13 p316 (Packet.add 1 q3482 (Packet.add 27 q3483 (Packet.add 5 q3484 (Packet.add 28 q3485 (Packet.add 5 q3486 (Packet.add 1 q3487 (Packet.add 25 q3488 (Packet.add 29 q3489 (Packet.add 19 q3490 (partial_zero s)))))))))))))))))) (Packet.join (Packet.add 6 q3491 (Packet.add 6 q3492 (Packet.add 5 q3493 (Packet.add 28 q3494 (Packet.add 11 q3495 (Packet.add 16 q3496 (Packet.add 10 q3497 (Packet.add 3 q3498 (Packet.add 26 q3499 (Packet.add 20 q3500 (Packet.add 11 q3501 (Packet.add 21 q3502 (Packet.add 25 q3503 (Packet.add 28 q3504 (Packet.add 2 q3505 (Packet.add 23 q3506 (partial_zero s))))))))))))))))) (Packet.add 27 q3507 (Packet.add 29 q3508 (Packet.add 29 q3509 (Packet.add 15 q3510 (Packet.add 7 q3511 (Packet.add 13 q3512 (Packet.add 10 q3513 (Packet.add 18 q3514 (Packet.add 22 q3515 (Packet.add 12 q3516 (partial_zero s))))))))))))) (by decide +kernel)
lemma q3517 : Good s t3517 := Bundle.recover ready fiveMask_ok wiredM25R15S0 10 (by decide) t3517 p279 (by decide +kernel) (by decide +kernel)
lemma q3518 : Good s t3518 := Bundle.recover ready fiveMask_ok wiredM25R18S2 50 (by decide) t3518 p207 (by decide +kernel) (by decide +kernel)
lemma q3519 : Good s t3519 := shift hs t3519 2147484704 0x174e00587b00100018670057d7000a001cc50057fa0018001d0c00583a001700189f00585e000a0021ea00349f00070028a000323f00120027880031ac001d0027e60031a80003002b650031920012002b780031cd000900284a0031ba00120028560031a60018002be60031a5000d002beb0031db001900287e0031f90002002c84003290001e002c3c0031f4000f002c56003202001600291f0032040010002ede0032a90003002eb100321e000d002ca00032480018002eed0033330008002c940032ea000d002c740033b6001d0044760016ab000600453300127c00030040810012fc0006004a840012d8001200458d00130d0017004ade001a5b00090045b60015e2001b004574001a8900020046020013d1000200461d0017f6000b0050b40017f40001004bab0013bb0003004b2d001826000b00508b00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3520 : Good s t3520 := shift hs t3520 2147517472 0x18670074e50003002c840057d7000e002c5600583a001900291f00585e00130045460031a5001a004b02003202001a0045b80032040015004b52003333001a0046020032ea000100461d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3521 : Good s t3521 := shift hs t3521 2147517440 0x16dc00587b0010001c890057d7000a001c840057fa001800186700583a001700184800585e000a001d4200349f000700263500323f001200273f0031ac001d002c750031a80003002c8e00319200120027e60031cd00090027d30031ba0012002be10031a60018002b850031a5000d0028560031db00190028480031f90002002ec7003290001e002eda0031f4000f002c840032020016002c420032040010002ec40032a90003002c3c00321e000d002c8d0032480018002c56003333000800291f0032ea000d002c250033b6001d004a050016ab000600453f00127c00030045040012fc00060045460012d8001200455b00130d0017004533001a5b00090040810015e2001b00452c001a8900020045b80013d10002004aed0017f6000b004b3b0017f400010046150013bb0003004aea001826000b004b5200235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def cells59 : List ℕ := [rawCell3776, rawCell3777, rawCell3778, rawCell3779, rawCell3780, rawCell3781, rawCell3782, rawCell3783, rawCell3784, rawCell3785, rawCell3786, rawCell3787, rawCell3788, rawCell3789, rawCell3790, rawCell3791, rawCell3792, rawCell3793, rawCell3794, rawCell3795, rawCell3796, rawCell3797, rawCell3798, rawCell3799, rawCell3800, rawCell3801, rawCell3802, rawCell3803, rawCell3804, rawCell3805, rawCell3806, rawCell3807, rawCell3808, rawCell3809, rawCell3810, rawCell3811, rawCell3812, rawCell3813, rawCell3814, rawCell3815, rawCell3816, rawCell3817, rawCell3818, rawCell3819, rawCell3820, rawCell3821, rawCell3822, rawCell3823, rawCell3824, rawCell3825, rawCell3826, rawCell3827, rawCell3828, rawCell3829, rawCell3830, rawCell3831, rawCell3832, rawCell3833, rawCell3834, rawCell3835, rawCell3836, rawCell3837, rawCell3838, rawCell3839]
noncomputable def group59 : Short.Bucket s stream stride := ⟨cells59,by decide +kernel,directPush (x:=rawCell3776) (by decide +kernel) q3460 (directPush (x:=rawCell3777) (by decide +kernel) q3461 (directPush (x:=rawCell3778) (by decide +kernel) q3462 (directPush (x:=rawCell3779) (by decide +kernel) q3463 (directPush (x:=rawCell3780) (by decide +kernel) q3464 (directPush (x:=rawCell3781) (by decide +kernel) q3465 (directPush (x:=rawCell3782) (by decide +kernel) q3466 (directPush (x:=rawCell3783) (by decide +kernel) q3467 (directPush (x:=rawCell3784) (by decide +kernel) q3468 (directPush (x:=rawCell3785) (by decide +kernel) q3469 (directPush (x:=rawCell3786) (by decide +kernel) q3470 (directPush (x:=rawCell3787) (by decide +kernel) q3471 (directPush (x:=rawCell3788) (by decide +kernel) q3472 (directPush (x:=rawCell3789) (by decide +kernel) q3473 (directPush (x:=rawCell3790) (by decide +kernel) p316 (directPush (x:=rawCell3791) (by decide +kernel) q3474 (directPush (x:=rawCell3792) (by decide +kernel) q3475 (directPush (x:=rawCell3793) (by decide +kernel) q3476 (directPush (x:=rawCell3794) (by decide +kernel) q3477 (directPush (x:=rawCell3795) (by decide +kernel) q3478 (directPush (x:=rawCell3796) (by decide +kernel) q3479 (directPush (x:=rawCell3797) (by decide +kernel) q3480 (directPush (x:=rawCell3798) (by decide +kernel) q3481 (directPush (x:=rawCell3799) (by decide +kernel) q3482 (directPush (x:=rawCell3800) (by decide +kernel) q3483 (directPush (x:=rawCell3801) (by decide +kernel) q3484 (directPush (x:=rawCell3802) (by decide +kernel) q3485 (directPush (x:=rawCell3803) (by decide +kernel) q3486 (directPush (x:=rawCell3804) (by decide +kernel) q3487 (directPush (x:=rawCell3805) (by decide +kernel) q3488 (directPush (x:=rawCell3806) (by decide +kernel) q3489 (directPush (x:=rawCell3807) (by decide +kernel) q3490 (directPush (x:=rawCell3808) (by decide +kernel) q3491 (directPush (x:=rawCell3809) (by decide +kernel) q3492 (directPush (x:=rawCell3810) (by decide +kernel) q3493 (directPush (x:=rawCell3811) (by decide +kernel) q3494 (directPush (x:=rawCell3812) (by decide +kernel) q3495 (directPush (x:=rawCell3813) (by decide +kernel) q3496 (directPush (x:=rawCell3814) (by decide +kernel) q3497 (directPush (x:=rawCell3815) (by decide +kernel) q3498 (directPush (x:=rawCell3816) (by decide +kernel) q3499 (directPush (x:=rawCell3817) (by decide +kernel) q3500 (directPush (x:=rawCell3818) (by decide +kernel) q3501 (directPush (x:=rawCell3819) (by decide +kernel) q3502 (directPush (x:=rawCell3820) (by decide +kernel) q3503 (directPush (x:=rawCell3821) (by decide +kernel) q3504 (directPush (x:=rawCell3822) (by decide +kernel) q3505 (directPush (x:=rawCell3823) (by decide +kernel) q3506 (directPush (x:=rawCell3824) (by decide +kernel) q3507 (directPush (x:=rawCell3825) (by decide +kernel) q3508 (directPush (x:=rawCell3826) (by decide +kernel) q3509 (directPush (x:=rawCell3827) (by decide +kernel) q3510 (directPush (x:=rawCell3828) (by decide +kernel) q3511 (directPush (x:=rawCell3829) (by decide +kernel) q3512 (directPush (x:=rawCell3830) (by decide +kernel) q3513 (directPush (x:=rawCell3831) (by decide +kernel) q3514 (directPush (x:=rawCell3832) (by decide +kernel) q3515 (directPush (x:=rawCell3833) (by decide +kernel) q3516 (directPush (x:=rawCell3834) (by decide +kernel) p317 (directPush (x:=rawCell3835) (by decide +kernel) q3517 (directPush (x:=rawCell3836) (by decide +kernel) q3518 (directPush (x:=rawCell3837) (by decide +kernel) q3519 (directPush (x:=rawCell3838) (by decide +kernel) q3520 (directPush (x:=rawCell3839) (by decide +kernel) q3521 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma p318 : Good s v318 := Short.verify (d:=stride) hs stream_ok v318 [(0x6f0bd3c1d6f07270d334014603800000000000000000000000000000000000000000000000000000,group37), (0x5dedec5d1100b2b000188909351aebb6a056ca83935fcf10f41bd4e5dcb1f73d30c5dabef270e52d,group38), (0xc56c026ef40b104108e249ce6d9b56a00ad2800eee177be3b6cce5d9e08d338064b9fec33b648178,group39), (0x6450,group40), (0x53fc18000007b0aa9000000000000000000000000000000000000000000000000000000000000000,group42), (0x3c00e8020083e43d2095813f03d389ad0,group43), (0x12000000000000000000000000000000000000000000000000000,group44), (0x1b00000000000000000000000000000000000000000000000000000000000000000,group57), (0x7a9008018004d603a64db1aebf4ca1e00a30010300000240c01468ac1d9178000000000000000000,group58), (0x15044d86a9eeea5dc776dad2bc7a8b04f5b55b5b5393c3ba1370de70da00f35564710433aa83efc2,group59)] (partial_zero s) (by decide +kernel)
lemma q3522 : Good s t3522 := Bundle.recover ready fiveMask_ok wiredM25R15S0 15 (by decide) t3522 p277 (by decide +kernel) (by decide +kernel)
lemma q3523 : Good s t3523 := Bundle.recover ready fiveMask_ok wiredM25R18S2 55 (by decide) t3523 p205 (by decide +kernel) (by decide +kernel)
lemma p319 : Good s v319 := Short.verify (d:=stride) hs stream_ok v319 [(0x9c09e6a9746f6c0933d965606000000000000000000000000000000000000000000000000000000,group37), (0xf046012fa7050da00008802e606ba261eb22680d1d00e512fc5cad3226d544065e2e8fc6cde34821,group38), (0x260a019226bb092bb60126a6ba980b8d7b9700142b30b0657941ef1678d6258088fb794e7a3f01f2,group39), (0x3d3e,group40), (0x2bf5de000000a2a6f800000000000000000000000000000000000000000000000000000000000000,group42), (0x3006154e0140ccd55d68015c83c7c0e94,group43), (0xa000000000000000000000000000000000000000000000000000,group44), (0xd00000000000000000000000000000000000000000000000000000000000000000,group57), (0x3360d8160038a0954e5513994b29e380b500364003a0eeb203f18452c6ca8000000000000000000,group58), (0xcfae0e7477c408e0e87206cb10e80b2923a56dd050f027dd2b9d917dc4e06f88fe178ef4d46cd05c,group59)] (Packet.add 4 q3522 (Packet.add 27 q3523 (Packet.add 13 p318 (partial_zero s)))) (by decide +kernel)
lemma q3524 : Good s t3524 := Bundle.recover ready fiveMask_ok wiredM25R15S0 20 (by decide) t3524 p274 (by decide +kernel) (by decide +kernel)
lemma q3525 : Good s t3525 := Bundle.recover ready fiveMask_ok wiredM25R18S3 0 (by decide) t3525 p204 (by decide +kernel) (by decide +kernel)
lemma p320 : Good s v320 := Short.verify (d:=stride) hs stream_ok v320 [(0xf5a596706f093da4b464197c0e800000000000000000000000000000000000000000000000000000,group37), (0xb373c80e1b079870001a45cb218a0a7a3aaa98b7dfba9bea84b1a5b0aeb295f6e21b2bf6f4fa82a1,group38), (0x942a03226bd19e075ac708730b3bdb4e572200074e25c14a5babec67cc8fbe4084165762eeeb0265,group39), (0x74eb,group40), (0x485d77000001a623d000000000000000000000000000000000000000000000000000000000000000,group42), (0x120cef5d014a3700d75d80e283854f961,group43), (0x2a000000000000000000000000000000000000000000000000000,group44), (0xe00000000000000000000000000000000000000000000000000000000000000000,group57), (0xba6a01820001e4008ab840903b4c2940224002e7001809c600c61852bc0f98000000000000000000,group58), (0x6db004aecb1deac99db896931548585b90978d0c3aa210955e583c2df500cf18eb3ecb10f9a5c848,group59)] (Packet.add 30 q3524 (Packet.add 1 q3525 (Packet.add 20 q3522 (Packet.add 24 p318 (Packet.add 28 p319 (partial_zero s)))))) (by decide +kernel)
lemma q3526 : Good s t3526 := Bundle.recover ready fiveMask_ok wiredM25R15S0 25 (by decide) t3526 p275 (by decide +kernel) (by decide +kernel)
lemma q3527 : Good s t3527 := Bundle.recover ready fiveMask_ok wiredM25R18S3 5 (by decide) t3527 p188 (by decide +kernel) (by decide +kernel)
lemma p321 : Good s v321 := Short.verify (d:=stride) hs stream_ok v321 [(0x171701efcfd6cc888333cc6405800000000000000000000000000000000000000000000000000000,group37), (0x67036ecf4102eab0001df575e362a36816f3a197b879d7f4ec9ee90448567db093e8bb34ec5516a6,group38), (0xeb220e4bcaf65fad89c1eab0a2944503a15b00082ad135b1052e33d6b0b415007c8d8f21750303b3,group39), (0x1ee5,group40), (0x7463238000008c0b6000000000000000000000000000000000000000000000000000000000000000,group42), (0x2001188e007297152aa101b500b80cf3b,group43), (0x38000000000000000000000000000000000000000000000000000,group44), (0x1000000000000000000000000000000000000000000000000000000000000000000,group57), (0x7020002f8055a7184edb8ebbb703820027000360f21e0bbb90f6f7200000000000000000000,group58), (0x146a06c53a2a5d92e5349bf18aa06cef5916ea8bcb8f7e5e5a2362aaa260c8000000000000000000,group59)] (Packet.add 2 q3526 (Packet.add 29 q3527 (Packet.add 23 q3524 (Packet.add 8 p318 (Packet.add 17 p319 (Packet.add 7 p320 (partial_zero s))))))) (by decide +kernel)
lemma q3528 : Good s t3528 := Bundle.recover ready fiveMask_ok wiredM25R15S0 30 (by decide) t3528 p272 (by decide +kernel) (by decide +kernel)
lemma q3529 : Good s t3529 := Bundle.recover ready fiveMask_ok wiredM25R18S3 10 (by decide) t3529 p187 (by decide +kernel) (by decide +kernel)
lemma p322 : Good s v322 := Short.verify (d:=stride) hs stream_ok v322 [(0xaed6a57620e760329b7bcbd000800000000000000000000000000000000000000000000000000000,group37), (0x86ae4cdd6606fcf0001e844fad04fe6900fa9ed7e2f37294dccd90351d0236f35326c1760a0798e4,group38), (0xaea802011987025c47ceb704e2596de04cb18011e91e3337200cd73755059d00b2362fa7150380e2,group39), (0x43b5,group40), (0xe8aa370000043bd6d000000000000000000000000000000000000000000000000000000000000000,group42), (0x360681ba03305425727cc07a806edd6f9,group43), (0xe000000000000000000000000000000000000000000000000000,group44), (0x1100000000000000000000000000000000000000000000000000000000000000000,group57), (0x70160076a0666461672960a4b881490003800300645c0756336a00e20000000000000000000,group58), (0x74ea0d822c276b6bda2dc2fcb8303a2c36d4c6028c9ba39679bb62aaa260d8000000000000000000,group59)] (Packet.add 10 q3528 (Packet.add 21 q3529 (Packet.add 19 q3526 (Packet.add 17 q3524 (Packet.add 23 q3522 (Packet.add 10 p318 (Packet.add 27 p319 (Packet.add 4 p320 (Packet.add 3 p321 (partial_zero s)))))))))) (by decide +kernel)
lemma q3530 : Good s t3530 := Bundle.recover ready fiveMask_ok wiredM25R15S0 35 (by decide) t3530 p271 (by decide +kernel) (by decide +kernel)
lemma q3531 : Good s t3531 := Bundle.recover ready fiveMask_ok wiredM25R18S3 15 (by decide) t3531 p184 (by decide +kernel) (by decide +kernel)
lemma p323 : Good s v323 := Short.verify (d:=stride) hs stream_ok v323 [(0xb2915c59458ea19484b6bde0b000000000000000000000000000000000000000000000000000000,group37), (0x134af293780546e00006e0f3b8b0d1296a16ba714232a3c5591b72e79d968b465e2e8fc7b400b350,group38), (0x4956004b140a879d033186d888726ee46ae68011689132ce058421dedab46c410e7186857832017d,group39), (0x3b24,group40), (0xc2de4100000030b7e800000000000000000000000000000000000000000000000000000000000000,group42), (0x220c045b073da5027351002c02d4bef68,group43), (0xa00000000000000000000000000000000000000000000000000000000000000000,group57), (0x283c002c20dcb048d26aaef8058351002da002a0668e0704263941610000000000000000000,group58), (0xa48c040f47d000000346244e0300bc2c28fb2619d8559be2cd5f748be520a8000000000000000000,group59)] (Packet.add 17 q3530 (Packet.add 14 q3531 (Packet.add 1 q3528 (Packet.add 29 q3526 (Packet.add 22 q3524 (Packet.add 24 q3522 (Packet.add 6 p318 (Packet.add 4 p319 (Packet.add 23 p320 (Packet.add 4 p321 (Packet.add 27 p322 (partial_zero s)))))))))))) (by decide +kernel)
lemma q3532 : Good s t3532 := Bundle.recover ready fiveMask_ok wiredM25R15S0 40 (by decide) t3532 p270 (by decide +kernel) (by decide +kernel)
lemma q3533 : Good s t3533 := Bundle.recover ready fiveMask_ok wiredM25R18S3 20 (by decide) t3533 p183 (by decide +kernel) (by decide +kernel)
lemma q3534 : Good s t3534 := Bundle.recover ready fiveMask_ok wiredM25R6S0 20 (by decide) t3534 p122 (by decide +kernel) (by decide +kernel)
lemma q3535 : Good s t3535 := Bundle.recover ready fiveMask_ok wiredM25R6S0 25 (by decide) t3535 p123 (by decide +kernel) (by decide +kernel)
lemma q3536 : Good s t3536 := Bundle.recover ready fiveMask_ok wiredM25R6S0 30 (by decide) t3536 p124 (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
