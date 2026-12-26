module
public import FirstSliceBulk019M00005
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
def rawCell827 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 275)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t716 : ℕ := Short.expand stream stride rawCell827
def rawCell828 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 154)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t717 : ℕ := Short.expand stream stride rawCell828
def rawCell829 : ℕ := by
  run_tac
    let w := short (thin 10 0x78a51ba04ae6f7972ee32cd654ad23621a42f42a9ba86926100a49201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t718 : ℕ := Short.expand stream stride rawCell829
def rawCell830 : ℕ := by
  run_tac
    let w := short (thin 10 0x21e6a1c9aeae971d73347acc89a5d12ccba28396acb12e8ca250bc44a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t719 : ℕ := Short.expand stream stride rawCell830
def rawCell831 : ℕ := by
  run_tac
    let w := short (thin 10 0x248f5192d4ae26f9724e92ccefa5d0ce4ba19296a9012e88a650a6cca1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t720 : ℕ := Short.expand stream stride rawCell831
def rawCell832 : ℕ := by
  run_tac
    let w := short (thin 10 0x1472519b34ae4a09728c32cc028ad30e4ba64596b55b2e9c965081a941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t721 : ℕ := Short.expand stream stride rawCell832
def rawCell833 : ℕ := by
  run_tac
    let w := short (thin 10 0x1f7251d184ae0412b215454ea590d1cb21a47442af6286919d00c33201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t722 : ℕ := Short.expand stream stride rawCell833
def rawCell834 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x87b8100c000000000000000000000000000000000000000000000000000000000000000000000,1), (0x260,2), (0x15603c01781206cac0240dd006690000926f5bd2492d510723b4c480004c00000000000000000,3), (0x9a299a3b31f0300e623704ce0000e00440000000003200600030220000030024001800001406ec0f,4), (0x9f1546b6f84b54d9733c638d8e0bc0bf8752dc9a0f984a0d3188fb71101378000a27b641eb6000d5,5), (0x3f0000482000c0082b60e2c00000f37834964b3213ae50d1b9893053ee53f64292c7cae32b14888b,6), (0x3c87ac9dbec1ebbccb7587b7ef64003e63b2081be38ee1d2b5d4c0020417050009e018a1f612d9a2,7), (0x9540ec1b1860e6c88050968aa1522b47773f318934ea3a96d07af7d7909c2b249134dbd5a189a573,8), (0x188cc68644d8c8d4da54cad756a7868f00a25860d4000e0312b94eb0100b0001b002c00222000018,9), (0xe81ed000136a8b255e3974814163227f291dba1556eafd92602cb242edfe76fa8684e2ace6369b41,10), (0xace9cbe587a3b0ee3346c5dcb3635d3801c000000000000000000000184004a200010006c00280a0,11), (0x2ae894387e5aa5c5f91970038019c8d27ea0ab93d1c870cbdcf62583c9dd7b99dcac492a6d31c2,12), (0x2c0,13)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v111 : ℕ := Short.expand stream stride rawCell834
def rawCell835 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 273)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t723 : ℕ := Short.expand stream stride rawCell835
def rawCell836 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 267)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t724 : ℕ := Short.expand stream stride rawCell836
def rawCell837 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x5b9e506a02d1f5a6b0f6a5200000000000000000000000000000000000000000000000000000000,1), (0x3000a0,2), (0x1803381e03c8020459e0281ec037608000e3d5dc9a095a62c3f8933f40006400000000000000000,3), (0x1673a942b400280f52f205c4000340048000000000080016c0201c00000b0016005000001a0ca013,4), (0x9de04914862e991f03d2f2407e9e8a96273dbb9a606110b7a95deb400c05a000448aca5cd8602760,5), (0x18ce08e5e002000100003900000082f0026cf6fd10602f2d2b2eef402e28ecbd68044b9d38c20667,6), (0xc102d12c04a69604ea21df2b06840002c41439ed814000000031400ac40906260e08016425eb3993,7), (0xccc0c3336320a747ca66224e8bde0297b90c008f663ce929eec0f75ca3b7811c7511855700193342,8), (0x8e670b9b70a29a66e33edc48ca27ad9af848422046000d029a62d5a05a4a2041300020059000001c,9), (0x702f4000071b0db7177da296bb8363c5009946b067a7d80313bf928bf08118675e80025464b85ba5,10), (0x54624c31500b9e5455ee2840e5d82098013c01e592e7192ac896a80a73c007a2001cde05400f02a0,11), (0x3a004524590f37a9d5dd1f60c29bd3cd19b9502e514c3f5c4ac217b19464d53933a15fbb330894,12), (0x6c8ea0,13)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v112 : ℕ := Short.expand stream stride rawCell837
def rawCell838 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 270)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t725 : ℕ := Short.expand stream stride rawCell838
def rawCell839 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 264)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t726 : ℕ := Short.expand stream stride rawCell839
def rawCell840 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x75ec9994079b9ae19f315fa00000000000000000000000000000000000000000000000000000000,1), (0x1b00140,2), (0x5400583c0d04030601900c17200a6900008e5fe2b88a73262deab48240002000000000000000000,3), (0x39362570b870040d6e1b07300001c007000000000028005fa0c8360000190022005c000022036c0b,4), (0x78a36a013186eecea241bc242ca2f3cb1cf854c819babc712cdc7a4dac0f80004135165068002910,5), (0xeb7007af8006400b0000ae40000334102d69d6d4acd01768ea08a1a86c4c36424989b671ec2e42c5,6), (0x246efb6d58225cb4508ef3a8d568007b62795c0a2c80000000be400af016060207641645b8de6ef5,7), (0x9581cc27aa13c8acaf8605ad92ec0320e1cf6516d8e2fb5a553313a759f85212279ecc39dd1ce1ba,8), (0x10762f5ea371983a878ed12f5458a360148ad8e018000280b1068f30561be14090014002ba00001e,9), (0x781b9000126e247950a3a757a16f440a900cf758596464365a20e454332abb9a534906f798ea206f,10), (0x69c2a060af48e0575e89ca191ae1db400016827bec2c5edc26e91e061b40022000370300000c02a0,11), (0x80031c9878226e756bc4a68ed07ac5907f1318edda21d82ab31e7a44a091008c758421fbf62a5,12), (0x45f80a22e0,13)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v113 : ℕ := Short.expand stream stride rawCell840
def rawCell841 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 273)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t727 : ℕ := Short.expand stream stride rawCell841
def rawCell842 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 204)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t728 : ℕ := Short.expand stream stride rawCell842
def rawCell843 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x6719a6100d3ba9c0059618000000000000000000000000000000000000000000000000000000000,1), (0x9002a0,2), (0x400ed02209cc0f0050704c0c1038760000dba3125a3170a22096011500001000000000000000000,3), (0x6c2ecf37d7601c0debc8032a000240018000000000000044a0c0120000070016000c0000160f501d,4), (0xd2c14a3e86311073cbb1b2df2055dd46eacf4debc51e5bab23ce799ab00460000cf3724095203868,5), (0xd5840370e00640051c001180000345202a4053116964e88de40032fa9407c1859b8bbe5d2d765de4,6), (0xd9d43882830510def82107385d50005c421e2539d83a691cc028c008c00e00180be41261f0758ecd,7), (0x4cc1d75f2a5ab9325f69b0b1e71f4fd3f3df57db72445ad08d34fd537ab7b2c1d63f3b6856112f66,8), (0x575279a7091682369b86c472b788a05ae5b3eac0ce0007828d19fb4058050000f000c00544000016,9), (0x5006000019de67ba973604c033b09dee4403951b112562043177a5d36f2495a05f10ef641d634439,10), (0x4cd782db9a700a57dad97482a7cd6c58008d800000000000000000002e40076400036000c0088320,11), (0x38006b0849212cc40d76817378012afabaeeeab79a0b1f211665317b51e082b8ad919b6f65c618,12), (0x26cc000a007aa0,13)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v114 : ℕ := Short.expand stream stride rawCell843
def rawCell844 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 270)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t729 : ℕ := Short.expand stream stride rawCell844
def rawCell845 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x109c2006016ac31f93e3bc14d000000000000000000000000000000000000000000000000000000,1), (0xe00140,2), (0x4c1b300a0eb80f056900640d5010ad8000a835555df4c6a67bf351d200002c00000000000000000,3), (0xf6cbb93307d8200e2eb5043a000140038000000000220030809028000018001a0064000020003009,4), (0x419d3b1ec10873f0181e5e1caf5be7786154d47cf60951c6888452cac0308000695f9d4fa304ce3,5), (0x58e0088ce004800a58007600000157903bba041e896e8040debb398c032a4bb0be4a84d7849828a2,6), (0x21d57c0d44e0fcfdad167db3c6cc00cd522e2ccff03c3073409d4002c802059206a4186b722f3a03,7), (0xba8136661e4a23c45903ea675836fd2204ef2354489e1e30f74714250d3ba3f4d34ae013ebccc9a1,8), (0x5cfa4324fd24cc60c332e833d401115b878d8220a8000e030d81e6203c010000800120049e00000c,9), (0x500980000876349c7bcd9a8e5719e045694511b09be1105c77ac0cb8f5af32c12be3c0437134be6e,10), (0x7843b86ea09301262ad4dc1b7eb5486800d08000000000000000000063c0019000002005c0030140,11), (0x24003887b880392f811c6ae462cb22b0360fbb48f32304db25e1d465acd431ab28169a4db3be3b,12), (0x588019000c001660,13)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v115 : ℕ := Short.expand stream stride rawCell845
def rawCell846 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 273)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t730 : ℕ := Short.expand stream stride rawCell846
def rawCell847 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x60de94806553009c54417740000000000000000000000000000000000000000000000000000000,1), (0x16003c0,2), (0x1812f01600381804f34028024830208000e8e5bd868e337a6dac9bf180005000000000000000000,3), (0x2cdd677058700202815206c600036005800000000002007bc0f01200001a0028005400002c0f0815,4), (0xb945b930263e396ba907d31a716691cc40c64137901555860cccad175c0818000b1b8c4b380075de,5), (0x25da040060000005f5e0f4400001f4081c2412b3e1102677b7bb2803a1aa891b4e2df9acc2f79cc7,6), (0xd996944719714a6bc6c944416500001be5d5c43d4b4f5d92dbe040046806013806200798e96ee9dd,7), (0xc6c049c0793f8c058532ae9bee4798d3f6cded0957abcaf287a4a035772d49f5dde2b7c792a29609,8), (0xe842bc8c2fbf50483b716a4017a5a13c16a56c807980078044d8dd706813000080018002ba000011,9), (0x9825600007600139e582e0fa39d0f090322e4d5e9e5caf223bb6f0c72f6b60a549ce664559d6e4ac,10), (0xe47189d68702f193fac424902d4bc238000480000000000000000000498001900003a004400f02a0,11), (0x160058c1c3011046e498d9cf07947eb03a42c31872818739c779a53c91bb0e4a68806b23bf037c,12), (0x18b9100000028006340,13)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v116 : ℕ := Short.expand stream stride rawCell847
def rawCell848 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 270)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t731 : ℕ := Short.expand stream stride rawCell848
def rawCell849 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x46eb51800ab55676ded8311e5c80000000000000000000000000000000000000000000000000000,1), (0xe00340,2), (0x1815502401201c00caa0780fe81b6080000116bd66b3c3eacddfb0d6c0005c00000000000000000,3), (0x19fc081916e00e0c537d070000016007800000000020002ec0601c0000160004005800001400d411,4), (0xa43108b7694a8a9cd379b49bad1e7ed77b3602bb0f34dda4ba163de7101808000bf60d49c9c013cc,5), (0xc3ca07d9e005800e81a0e3000003cb001b29bb450e14893e7d8a28859143c137073f45ab40644554,6), (0xd1600e07daf1d6a8f929bb7d544000848c9518083428a702322c8002881305740ec804ee5d540017,7), (0xed405ae340201fb4b04f576368f19ec01551e2a856c5b435f0278fc0699e004f145980564b093af5,8), (0x332781f38da22350b54eea80f6e8fcc3dabc82c04b800d01ace7b980100400008003a002ba00001a,9), (0x20036000011c6dab06fc501bdbdbcbec6907e05848c8bcc5644f2fea0b8f5e2cee33bcb16fc2e4e5,10), (0x83ba57c575c494628a21685ce6afb6b000cb000000000000000000007260034600026002c0070120,11), (0x30004d44284680c13a20f1c693d9ad6a615f98ca87e2299bd82e4545fa16c9387456aef407c59d,12), (0xdc8180a801a00120002e0,13)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v117 : ℕ := Short.expand stream stride rawCell849
def rawCell850 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 267)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t732 : ℕ := Short.expand stream stride rawCell850
def rawCell851 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x50ee896200d67018a7956c15bd320f3633c3411f6a5204c00000000000000000000000000000000,1), (0x13003a0,2), (0x40073832088c1100d7c00003a0271c0000d36ae376da75035498e56240005400000000000000000,3), (0x534e8ac535981c0d23a7051e00026007800000000032007b20901e000001001e004400003c05c817,4), (0x9281e78119de7af8aefa8e12b1b8bd6248b32af6a78309a9bc9f414f0c055800b234e880e9e06128,5), (0x89b400020002800058000ec0000230a82d8d97d723db627974844172ec8dd6a589605abed53d487a,6), (0x73a036ab45ab4812aa486ab27eb4003c96519bc8da78ddde60e3800b340f025808f4126d634689b6,7), (0xc3c160de4eea65c1e4ee79f30b09fbb206047697d5fd584015abaf08eac69db6269bb4b39d114063,8), (0x92a3aaecc0f1b4d7ea5a19d322e2525110716560f0400800c35f46805696be81a002e0022200001a,9), (0x300560001d2be0413241c651d2559ea8586de298e5a2fc39033b878604e34b18654643e20edf68db,10), (0xe2ca87780452b6beb40fefac6613bde000660000000000000000000e108007700066a900800a82c0,11), (0x32004a43998902400ededfb8fb8289a52cf8b5b578fe7b8d585364a8680e1eb60f92d17b9a8398,12), (0x3240a01e0f001c01e2036620,13)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v118 : ℕ := Short.expand stream stride rawCell851
def rawCell852 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 849)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t733 : ℕ := Short.expand stream stride rawCell852
def rawCell853 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 718)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t734 : ℕ := Short.expand stream stride rawCell853
def rawCell854 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 851)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t735 : ℕ := Short.expand stream stride rawCell854
def rawCell855 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x409b0000000000000000000000000,13)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v119 : ℕ := Short.expand stream stride rawCell855
def rawCell856 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 847)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t736 : ℕ := Short.expand stream stride rawCell856
def rawCell857 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 710)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t737 : ℕ := Short.expand stream stride rawCell857
def rawCell858 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 722)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t738 : ℕ := Short.expand stream stride rawCell858
def rawCell859 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 740)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t739 : ℕ := Short.expand stream stride rawCell859
def rawCell860 : ℕ := by
  run_tac
    let w := short (thin 10 0x10b4a1a4d20e63b43344684c249ad0b2b5a4816aab0ed6964da0d63b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t740 : ℕ := Short.expand stream stride rawCell860
def rawCell861 : ℕ := by
  run_tac
    let w := short (thin 10 0x281651858a0e605432c7684e45b5d0bdb5a1656aabd4d6961da0ac9b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t741 : ℕ := Short.expand stream stride rawCell861
def rawCell862 : ℕ := by
  run_tac
    let w := short (thin 10 0x2a2e5186120e615432c0a84e3435d0aa35a17b6aaba6d697a9a0ac3b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t742 : ℕ := Short.expand stream stride rawCell862
def rawCell863 : ℕ := by
  run_tac
    let w := short (thin 10 0xef4a1a58a0e961432c2a84c1cdad24135a1546ab378d6974da0af5341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t743 : ℕ := Short.expand stream stride rawCell863
def rawCell864 : ℕ := by
  run_tac
    let w := short (thin 28 0x88e95116f2964f25e1de949a8b96444e8567f8a522d20fac52b09628343090d24120747040a1ae80a5850b30aa0d60541a0d6d601cdabc686af4826922a8d4c5eda9a44b5b10b6a62a0d526f1a2ae9b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t744 : ℕ := Short.expand stream stride rawCell864
def rawCell865 : ℕ := by
  run_tac
    let w := short (thin 40 0x91c96116f2aa4f25c1de957a8b95531881c89d094c115d9b82873fc548e2904d41152a852b15625351f90c845a0245a43d58a53d2c50b0612104824068e083435d0c4b0a0861541ac0a8741ada303e34390cd4c0e6d4a3435ba2d34912a6b620ad08551a10bdb4b489682216d0c541a5cde341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t745 : ℕ := Short.expand stream stride rawCell865
def rawCell866 : ℕ := by
  run_tac
    let w := short (thin 10 0x230e5183720e0934329aa84c2c9ad4b3eba0c86aa2a0d685a9a0a28b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t746 : ℕ := Short.expand stream stride rawCell866
def rawCell867 : ℕ := by
  run_tac
    let w := short (thin 10 0x169a51b8594e0d743212684e46b5d499eba967d6a216d68541a08b5341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t747 : ℕ := Short.expand stream stride rawCell867
def rawCell868 : ℕ := by
  run_tac
    let w := short (thin 10 0x24f251d6294e4704321ae84c24dad071b5a933d6a912d6842da08a8341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t748 : ℕ := Short.expand stream stride rawCell868
def rawCell869 : ℕ := by
  run_tac
    let w := short (thin 28 0x3989509a529644a5e49e4a95a6964f085567d4a502c20f03c43158a535c2cad2a0a0748240a2168091c10b06ba0d09341b161ae024dabc8d6af0e3693267ace59f59a48b5b15b6a6260d51225a2885b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t749 : ℕ := Short.expand stream stride rawCell869
def rawCell870 : ℕ := by
  run_tac
    let w := short (thin 40 0x4e59609a52aa44a5c49e4b75a695489e81de10a927995d5062873ea54a7f8a4af21525932b155a536ac4acb5114205843c07883eb14ab38595054140690483442d0c2382080d741a1268762c35344b6a3705d4c126d4a46b5b839b498d0d7722da8a4cf514b3eab4916822b6d0c4c1a5a44b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t750 : ℕ := Short.expand stream stride rawCell870
def rawCell871 : ℕ := by
  run_tac
    let w := short (thin 10 0x242251875a0e10b43295084c3c1ad4a8eba1466aa2b6d684c1a0a48341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t751 : ℕ := Short.expand stream stride rawCell871
def rawCell872 : ℕ := by
  run_tac
    let w := short (thin 10 0x244a5181e20e48243221684c1d1ad08135a951d6a922d6856da0898341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t752 : ℕ := Short.expand stream stride rawCell872
def rawCell873 : ℕ := by
  run_tac
    let w := short (thin 28 0x66a9510d3294998ae4894a9908964f525553b505259a0f4a14300788343ad0d42f20754140aa548092090b085a0d4a841a0e0d601d1ab87834f1026932a3acc519a9a72b5b18e6a69a0d51245a28adb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t753 : ℕ := Short.expand stream stride rawCell873
def rawCell874 : ℕ := by
  run_tac
    let w := short (thin 40 0x7a59610d32a8998ac4894b79089547c281dea4a94c595d0924069da84a7d4a4d30152a9f2b08c8836ab4ac83ca024b343c94283c0f10b075a1085e406a828354a90c24120810b41a9508741c1a3472ea3920d4c0e8d483c1ab849b4991ad76164d0a547510a334b4e568231cd0d341a5a48b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t754 : ℕ := Short.expand stream stride rawCell874
def rawCell875 : ℕ := by
  run_tac
    let w := short (thin 35 0xcd528a21e5e434ca42662b72252da422569f0a157a92953165293b50ad4f958aad28a0f28092cd09a50a0903c4301d68461790a2a0a0252a41890481842d05a5420b07068e7e4d6024dadc8d6b30b26a82ded6055da888134e951d5628cd2d395ae0c7341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t755 : ℕ := Short.expand stream stride rawCell875
def rawCell876 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 760)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t756 : ℕ := Short.expand stream stride rawCell876
def rawCell877 : ℕ := by
  run_tac
    let w := short (thin 10 0x222a51a47a0e0b143293484e31f5d087b5a4626aa2f6d68595a0a40b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t757 : ℕ := Short.expand stream stride rawCell877
def rawCell878 : ℕ := by
  run_tac
    let w := short (thin 10 0x15365184da0e0c243216284dc175d08f35a10f6aa2a8d685eda08b2b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t758 : ℕ := Short.expand stream stride rawCell878
def rawCell879 : ℕ := by
  run_tac
    let w := short (thin 10 0x22de51a2d20e4b143218484e25b5d24eb5a11e6aa904d68551a08bdb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t759 : ℕ := Short.expand stream stride rawCell879
def rawCell880 : ℕ := by
  run_tac
    let w := short (thin 28 0x31b95105129534a5e45bca954d964df8555418a526420f0584308b483426d0d01e207ac528ae165092c50b06120d0b141a142d6225b5bb82eaf49d69223cd4c43da9871b5b933d672cfad1209a28aa341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t760 : ℕ := Short.expand stream stride rawCell880
def rawCell881 : ℕ := by
  run_tac
    let w := short (thin 40 0x42e9610512a934a5c45bcb754d95474e81dbf0a924315d99c286a0c54a6e0a4ac2152aaa2b0b26536a14acb039424c843c0b083d1690b04da1003c40758a535c2cac258a080c241a162874285a304b343910d4d12dac9c175b83e34990cd771f7a88479a1087b4b0e3683267a8e59f55a41341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t761 : ℕ := Short.expand stream stride rawCell881
def rawCell882 : ℕ := by
  run_tac
    let w := short (thin 10 0x13e65184b20e70b2b20dc84e4835d4b7eba1166ab267aea59f50864341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t762 : ℕ := Short.expand stream stride rawCell882
def rawCell883 : ℕ := by
  run_tac
    let w := short (thin 10 0x134a5182c20eac52b2e1654e3975d070b5a96fd6a1c6d6a4cf50cb3ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t763 : ℕ := Short.expand stream stride rawCell883
def rawCell884 : ℕ := by
  run_tac
    let w := short (thin 28 0x2d09510712961a65e2694a94f99644a255424905253a0f4b34300b08342590d250a0703c40a1d680ab14ab38594d06e41a0ced623975bc906af0e16932dfacc459a988135b951d6628cd5038da2c99ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t764 : ℕ := Short.expand stream stride rawCell884
def rawCell885 : ℕ := by
  run_tac
    let w := short (thin 40 0x3dc9610712aa1a65c2694b74f99553b651c944a923295d0ca406124849418a4abc152aa02b153e53564cacb121424a743c96683c1610b04b2104a14060788343ad0c56294870b29a0dc87419da34666a38e2d4d1cbaca4835bc4b6a9705d7718fa8a5bf5108b34b1026832a3a8c519a5871b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t765 : ℕ := Short.expand stream stride rawCell885
def rawCell886 : ℕ := by
  run_tac
    let w := short (thin 10 0x21a651a59a0e03c4321d684c291ad0bcb5a1516aa204d6a547508a3341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t766 : ℕ := Short.expand stream stride rawCell886
def rawCell887 : ℕ := by
  run_tac
    let w := short (thin 35 0x5a12891425e41c4a48699769a52d93e656ced9552512948ca5282490ad5015859328ac4850929d09a59a0905843012c8452850a01e2020eb41958a519c2ca583720b06768e148d6225b5db82eb38c7d682f2d60545a8870b4e96fd5622cd2c409ae4a8ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t767 : ℕ := Short.expand stream stride rawCell887
def rawCell888 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 771)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t768 : ℕ := Short.expand stream stride rawCell888
def rawCell889 : ℕ := by
  run_tac
    let w := short (thin 10 0x22c651a5ca0e09b43291e84e38b5d0a6b5a4ae6aa23cd6843da0a31341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t769 : ℕ := Short.expand stream stride rawCell889
def rawCell890 : ℕ := by
  run_tac
    let w := short (thin 10 0x20a251a6420e45a43213684e3335d24f35a14d6aa93ad68479a0887b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t770 : ℕ := Short.expand stream stride rawCell890
def rawCell891 : ℕ := by
  run_tac
    let w := short (thin 28 0x5c695038e5160e25e4144a98b1964eae5543290542da0f4a74309908352e50d259a0705840a12c8091690b04da0d48f41a7b6d623335bc716af49e69229ad4d2b9a9870b5b96fd6622cd51275a288f341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t771 : ℕ := Short.expand stream stride rawCell891
def rawCell892 : ℕ := by
  run_tac
    let w := short (thin 40 0x74896038e52a0e25c4144b78b195461881dd5ca947115d4cd40619484a670a4d0895240f431540536aa8acd5914285b43c94e83d3210b25ca104b34060b08342590c22d20809b41a91e874f6da3078b430c968d199aca38b5b84b349910d7616cd08535a125734b0e16832dfa8c459a5a4eb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t772 : ℕ := Short.expand stream stride rawCell892
def rawCell893 : ℕ := by
  run_tac
    let w := short (thin 10 0x20e251a53a0e05843212c84c275ad0a235a16c6aa1c2d6a5bf5088b341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t773 : ℕ := Short.expand stream stride rawCell893
def rawCell894 : ℕ := by
  run_tac
    let w := short (thin 35 0xb8d289ed25e0e39448389770512da2c6569862157572951c45283290aa07a18aaa28b56450a16d09a53a094c84309728452cd0a02c2020964188b481826d05a47a0b3db68e13ad60259adc886b30b66a8288d605b1a8a4f34e14d69695cd2c385ae4b7ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t774 : ℕ := Short.expand stream stride rawCell894
def rawCell895 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 778)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t775 : ℕ := Short.expand stream stride rawCell895
def rawCell896 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 779)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t776 : ℕ := Short.expand stream stride rawCell896
def rawCell897 : ℕ := by
  run_tac
    let w := short (thin 10 0x71ca1c2da0e4c843297284c33dad25e35a4b06aa93cd68535a0a57341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t777 : ℕ := Short.expand stream stride rawCell897
def rawCell898 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 781)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t778 : ℕ := Short.expand stream stride rawCell898
def rawCell899 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 783)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t779 : ℕ := Short.expand stream stride rawCell899
def rawCell900 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 784)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t780 : ℕ := Short.expand stream stride rawCell900
def rawCell901 : ℕ := by
  run_tac
    let w := short (thin 10 0x253651801a0e095432a3084c1e9ad47deba0996aa20ad6852da0a74341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t781 : ℕ := Short.expand stream stride rawCell901
def rawCell902 : ℕ := by
  run_tac
    let w := short (thin 10 0x16d651b0394e08b43212a84e39f5d4866ba8fbd6a254d68415a08a5b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t782 : ℕ := Short.expand stream stride rawCell902
def rawCell903 : ℕ := by
  run_tac
    let w := short (thin 10 0x255a51d4294e47e43211684c1edad03e35a90cd6a8b4d684a9a0882b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t783 : ℕ := Short.expand stream stride rawCell903
def rawCell904 : ℕ := by
  run_tac
    let w := short (thin 28 0x3e295097729551e5e4ab4a95b5964e665553cca555514f5932b150a53581cad556947ab128ad445091f90b045a0d09541a544d601edabc73eaf07c693219ace3ef59839b5b8d0d6722dad1169a2895341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t784 : ℕ := Short.expand stream stride rawCell904
def rawCell905 : ℕ := by
  run_tac
    let w := short (thin 40 0x4f69609772a951e5c4ab4b75b59548aa81dccca94e815d4862869e654a608a4aa9952aa62b00888351e10c836202aaa2bcb2653ea14ab303950aad287562535a88ac23f20808b41a12a874a89a3035b438dcd4c0f6d4a39f5ba0c3490e56b624ad0a4335147deab0736831a1a8e45b55a2d341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t785 : ℕ := Short.expand stream stride rawCell905
def rawCell906 : ℕ := by
  run_tac
    let w := short (thin 10 0x14d651b1214e6a22b203e84c359ad382eba8c7d6b1a1aea45b50849341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t786 : ℕ := Short.expand stream stride rawCell906
def rawCell907 : ℕ := by
  run_tac
    let w := short (thin 10 0x151e51ac994eab12b2d4454c235ad44b6ba705d6a0e6d6a34350c8b6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t787 : ℕ := Short.expand stream stride rawCell907
def rawCell908 : ℕ := by
  run_tac
    let w := short (thin 28 0x2fc9508a129621e5e2a3ca953596455655662ca555014fa9f2b0b26535890ad232207aad28a0f280aac4ab35114d01f41a0d8d60235ab86b34f896d52e0bace31f59849b5b91ad66164d501cda2c686a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t788 : ℕ := Short.expand stream stride rawCell908
def rawCell909 : ℕ := by
  run_tac
    let w := short (thin 40 0x4899608a12aa21e5c2a3cb75359540d281caaca94fa15d4652873165493cca4a7f152a762b08768341110c841202aa02bd53e53d64cab31215046440755a5341e50c5589486a229a03e8741b1a34586a38d1d4c11ad48359ab83db498e7d760f4d09c1751463eab093683235a8c2c9a5839b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t789 : ℕ := Short.expand stream stride rawCell909
def rawCell910 : ℕ := by
  run_tac
    let w := short (thin 10 0x221e51d4f94eaad2b20f284cfa9ad472eba920d6a126d6a46b50859341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t790 : ℕ := Short.expand stream stride rawCell910
def rawCell911 : ℕ := by
  run_tac
    let w := short (thin 35 0x5f928a3265e2284a4887976a8f2d94d656834a152ab2953e852a62caad3b15804440a10480aa80a9d4f9495932b0c485451910a556942079419562519a88a580fa0b06c68e7d4d601edadc73eb307a6a91cbae248358c4b6ae705d5718faac24dae48d6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t791 : ℕ := Short.expand stream stride rawCell911
def rawCell912 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 796)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t792 : ℕ := Short.expand stream stride rawCell912
def rawCell913 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 797)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t793 : ℕ := Short.expand stream stride rawCell913
def rawCell914 : ℕ := by
  run_tac
    let w := short (thin 10 0x12d651d5914e6072b200684e3475d4886ba0b66ab219aea3ef5084cb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t794 : ℕ := Short.expand stream stride rawCell914
def rawCell915 : ℕ := by
  run_tac
    let w := short (thin 10 0x12ee51d5514ea852b2c0e54e2c35d04b35a910d6a0f8d6a43350c7dea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t795 : ℕ := Short.expand stream stride rawCell915
def rawCell916 : ℕ := by
  run_tac
    let w := short (thin 28 0x2a6950f692951425e25dca94b5964456555194a5207a0faa02b1554536ac8ad54f94759328ac4850aa14ab30394d00341a726d622c35bc68eaf096693221acc2d9a9c4b6bb705d6718fad01f1a2c866a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t796 : ℕ := Short.expand stream stride rawCell916
def rawCell917 : ℕ := by
  run_tac
    let w := short (thin 40 0x3e0960f692a91425c25dcb74b595545851c8aca94a895d8e22868ca549218a4a961523b34314ec536a98acd5994240f43d54053eaa8ab559150a9f286b26535890ac54294860729a006874e4da3050b4308268d161aca3475b835b498dcd7610ed0a4435105b34b896d42e0ba8e31f5583e341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t797 : ℕ := Short.expand stream stride rawCell917
def rawCell918 : ℕ := by
  run_tac
    let w := short (thin 10 0x114251d5014e5932b2c4854c1c1ad4666ba8e2d6b12dae9c1750c63ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t798 : ℕ := Short.expand stream stride rawCell918
def rawCell919 : ℕ := by
  run_tac
    let w := short (thin 35 0x54d289f565e3da4a44509769772d92d656d1615522b2952a2529194aa9d9a18aa628b56650903d09d50149aaa2b1564546a7caa2c994262429950a51981ca5801a0b39368e0e0d601adadc6e6b30876a9199ae238b5884b34e910d5616cd2e25b5e382ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t799 : ℕ := Short.expand stream stride rawCell919
def rawCell920 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 804)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t800 : ℕ := Short.expand stream stride rawCell920
def rawCell921 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 805)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t801 : ℕ := Short.expand stream stride rawCell921
def rawCell922 : ℕ := by
  run_tac
    let w := short (thin 10 0x1ed251a07a0eaaa2b356454c19dad078b5a0c96aa12cd6a4435085b341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t802 : ℕ := Short.expand stream stride rawCell922
def rawCell923 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 807)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t803 : ℕ := Short.expand stream stride rawCell923
def rawCell924 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 808)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t804 : ℕ := Short.expand stream stride rawCell924
def rawCell925 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 809)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t805 : ℕ := Short.expand stream stride rawCell925
def rawCell926 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 810)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t806 : ℕ := Short.expand stream stride rawCell926
def rawCell927 : ℕ := by
  run_tac
    let w := short (thin 10 0x25b651d5994e06c432a0684cc4dad46e6ba0876aa1cad68495a0a52341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t807 : ℕ := Short.expand stream stride rawCell927
def rawCell928 : ℕ := by
  run_tac
    let w := short (thin 10 0x248a51d5314e4784320d884cbb5ad035b5a8dcd6a830d68395a0892b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t808 : ℕ := Short.expand stream stride rawCell928
def rawCell929 : ℕ := by
  run_tac
    let w := short (thin 28 0x66b950fab2963265e4914a996d964fa85567d0a51d9a0fa762b154c536accad21da0704440a1048091e10b03620d50341af84d60bb5ab989b4f06b6931b9acc21da983db5b8e7d660f4d51061a2872b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t809 : ℕ := Short.expand stream stride rawCell929
def rawCell930 : ℕ := by
  run_tac
    let w := short (thin 40 0x8dc960fab2aa3265c4914b796d954f1881df50a9042ebd9512873e854a740a4d4e952673430f0a8340435c81c6a23b343d4ec53ea98ab55995043b4060888342090c23c20806c41aa06875f09a31513432d868c5dad48c4dabb2e3494bd6b6cfcd0a37351043b4b07b6831cfa8c1e9a5a0c341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t810 : ℕ := Short.expand stream stride rawCell930
def rawCell931 : ℕ := by
  run_tac
    let w := short (thin 10 0x232651d3b14e04443210484d1adad4586ba8d1d6a0f6d6a39f5083d341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t811 : ℕ := Short.expand stream stride rawCell931
def rawCell932 : ℕ := by
  run_tac
    let w := short (thin 35 0xcd7289f88ae3eaca48c99772452da5b656bc62157d429410baaa7d0aab39a18010d4a071a88ecd09d3b149aa62b15665450ed0a0222020824188f08181b105a81a0b7c268e8d6d61971ada5eb5367e6a9161ae234758835b4e8dcd5610ed2c1edae473ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t812 : ℕ := Short.expand stream stride rawCell932
def rawCell933 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 817)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t813 : ℕ := Short.expand stream stride rawCell933
def rawCell934 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 818)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t814 : ℕ := Short.expand stream stride rawCell934
def rawCell935 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 819)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t815 : ℕ := Short.expand stream stride rawCell935
def rawCell936 : ℕ := by
  run_tac
    let w := short (thin 10 0x1f56519d9a0eaa62b356654c1b1ad050b5a0826aa0d6d6a37350843b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t816 : ℕ := Short.expand stream stride rawCell936
def rawCell937 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 821)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t817 : ℕ := Short.expand stream stride rawCell937
def rawCell938 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 822)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t818 : ℕ := Short.expand stream stride rawCell938
def rawCell939 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 823)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t819 : ℕ := Short.expand stream stride rawCell939
def rawCell940 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 824)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t820 : ℕ := Short.expand stream stride rawCell940
def rawCell941 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 825)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t821 : ℕ := Short.expand stream stride rawCell941
def rawCell942 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 826)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t822 : ℕ := Short.expand stream stride rawCell942
def rawCell943 : ℕ := by
  run_tac
    let w := short (thin 10 0x1f88a1b39a0e010d72071ace5f1ad15135a2d86aacb8d692f5a0b3f341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t823 : ℕ := Short.expand stream stride rawCell943
def rawCell944 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 834)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t824 : ℕ := Short.expand stream stride rawCell944
def rawCell945 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 837)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t825 : ℕ := Short.expand stream stride rawCell945
def rawCell946 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 840)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t826 : ℕ := Short.expand stream stride rawCell946
def rawCell947 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 843)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t827 : ℕ := Short.expand stream stride rawCell947
def rawCell948 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 845)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t828 : ℕ := Short.expand stream stride rawCell948
def rawCell949 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 847)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t829 : ℕ := Short.expand stream stride rawCell949
def rawCell950 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 849)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t830 : ℕ := Short.expand stream stride rawCell950
def rawCell951 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 851)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t831 : ℕ := Short.expand stream stride rawCell951
def rawCell952 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x24799142e2d0f0f35fcec22b37b188df9ca223b01871c81d7490c1e0000000000000000000000000,13), (0xd05a2c24543057b977b8acaea34bb0ee1a94185d3649e3ce89526b365decf647a22e9a,14)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v120 : ℕ := Short.expand stream stride rawCell952
def rawCell953 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 843)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t832 : ℕ := Short.expand stream stride rawCell953
def rawCell954 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 707)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t833 : ℕ := Short.expand stream stride rawCell954
def rawCell955 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 845)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t834 : ℕ := Short.expand stream stride rawCell955
def rawCell956 : ℕ := by
  run_tac
    let w := short (thin 10 0x998a1a50a0e541432a5484cfc9ad0b7b5a1576aa9cad68639a0a68341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t835 : ℕ := Short.expand stream stride rawCell956
def rawCell957 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 782)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t836 : ℕ := Short.expand stream stride rawCell957
def rawCell958 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xb929a6346edc77470d3b6e0fae166d7c5b5f6f7350ddbc1c00618180000000000000000000000000,13), (0x17ee87dc55228b9fc4f67455565a26f4f42d8d907818d9e32bb3ed68ba6dd547ac710412226d12,14)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v121 : ℕ := Short.expand stream stride rawCell958
def rawCell959 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 840)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t837 : ℕ := Short.expand stream stride rawCell959
def rawCell960 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 705)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t838 : ℕ := Short.expand stream stride rawCell960
def rawCell961 : ℕ := by
  run_tac
    let w := short (thin 10 0x1ec65188594e1a62b2bd854e9cd0d377a1aac542a017ae8007509846a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t839 : ℕ := Short.expand stream stride rawCell961
def rawCell962 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 264)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t840 : ℕ := Short.expand stream stride rawCell962
def rawCell963 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 267)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t841 : ℕ := Short.expand stream stride rawCell963
def rawCell964 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x1cbeb07053de4c5b5d9509000000000000000000000000000000000000000000000,9), (0x9ab3e8b642255337d8bb1f546a64d5e482435f04075ed418092e00b0000000000000000000000000,13), (0x8b768600d7aaaa2044f99c4bcb8bbbe48c1bbefa425d10ee602c675d1f23817590727d3f270c8896,14), (0xde14e,15)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v122 : ℕ := Short.expand stream stride rawCell964
def rawCell965 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 837)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t842 : ℕ := Short.expand stream stride rawCell965
def rawCell966 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 703)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t843 : ℕ := Short.expand stream stride rawCell966
def rawCell967 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 270)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t844 : ℕ := Short.expand stream stride rawCell967
def rawCell968 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 273)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t845 : ℕ := Short.expand stream stride rawCell968
def rawCell969 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x557115562a097b0ec9157681580c71919c4000000000000000000000000000000000000000000000,9), (0x6,10), (0x70908ddd4e421f675ad1aa50d74b2bf54642a1d02702544c166c4080000000000000000000000000,13), (0xa5e4f50030bc1f5c3d0797b68e10233a55d558d8b9350d9801c55a9a067ab2ba39a683396b0a6b63,14), (0xeecd96a1280,15)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v123 : ℕ := Short.expand stream stride rawCell969
def rawCell970 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 834)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t846 : ℕ := Short.expand stream stride rawCell970
def rawCell971 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 701)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t847 : ℕ := Short.expand stream stride rawCell971
def rawCell972 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 275)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t848 : ℕ := Short.expand stream stride rawCell972
def rawCell973 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xc079310dae2b070197daa5bc18d80292b3000000000000000000000000000000000000000000000,9), (0x742f082f0a4,10), (0xcde6dcb1843ce832959e12a45369fcc2399e635074d3221412ab4130000000000000000000000000,13), (0x12ba3b02728d20b5f7862b04f17bb7876da5a6c1a92d04d499254998e72da7a7dba05b6bc85c9ef1,14), (0xf2eb732010bf6620,15)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v124 : ℕ := Short.expand stream stride rawCell973
def rawCell974 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 826)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t849 : ℕ := Short.expand stream stride rawCell974
def rawCell975 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 694)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t850 : ℕ := Short.expand stream stride rawCell975
def rawCell976 : ℕ := by
  run_tac
    let w := short (thin 10 0x1e7651cee94ea8e2b210e84cf89ad4ca6ba9c1d6a3e0d6a9735092b341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t851 : ℕ := Short.expand stream stride rawCell976
def rawCell977 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 278)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t852 : ℕ := Short.expand stream stride rawCell977
def rawCell978 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xb8b9c6525e51b6fc83dc7e8ac0ec59732cd000000000000000000000000000000000000000000000,9), (0xb7526fa9e48944b7,10), (0xa82c2388f8df014bc981e24128b4de4bd8e1b246268935e812640060000000000000000000000000,13), (0x2ea5018337c4fced7a38479be2c8ef6b5e63c2f66074af2b5d529d28825900e004e69cb6ee12df78,14), (0x1911f33003d4800184b95a0,15)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v125 : ℕ := Short.expand stream stride rawCell978
def rawCell979 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 851)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t853 : ℕ := Short.expand stream stride rawCell979
def rawCell980 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 603)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t854 : ℕ := Short.expand stream stride rawCell980
def rawCell981 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 606)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t855 : ℕ := Short.expand stream stride rawCell981
def rawCell982 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 610)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t856 : ℕ := Short.expand stream stride rawCell982
def rawCell983 : ℕ := by
  run_tac
    let w := short (thin 10 0x20ca51d5494e15e432a7484e79f5d529eba24c6aa68ad68c3da0b65341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t857 : ℕ := Short.expand stream stride rawCell983
def rawCell984 : ℕ := by
  run_tac
    let w := short (thin 10 0x153e51b3214e1204322bc84deb75d526ebaa53d6a6a6d68d15a0987b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t858 : ℕ := Short.expand stream stride rawCell984
def rawCell985 : ℕ := by
  run_tac
    let w := short (thin 10 0x142a51b3114e11a43224084de7b5d5346baa4dd6a644d68d4da09a2b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t859 : ℕ := Short.expand stream stride rawCell985
def wireM6R0S0 : ℕ × ℕ := by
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
    let x ← collect [275, 273, 270]
    let y ← collect [827, 846, 848]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM6R0S0 : Bundle.Follows s 1 wireM6R0S0.1 wireM6R0S0.2 :=
  Bundle.follow readyGate0 (by decide +kernel) (by decide +kernel)

def wireM6R3S0 : ℕ × ℕ := by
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
    let x ← collect [154, 273, 270, 267]
    let y ← collect [828, 841, 844, 850]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM6R3S0 : Bundle.Follows s 32 wireM6R3S0.1 wireM6R3S0.2 :=
  Bundle.follow readyGate3 (by decide +kernel) (by decide +kernel)

def wireM6R6S0 : ℕ × ℕ := by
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
    let x ← collect [273, 270, 204]
    let y ← collect [835, 838, 842]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM6R6S0 : Bundle.Follows s 1024 wireM6R6S0.1 wireM6R6S0.2 :=
  Bundle.follow readyGate6 (by decide +kernel) (by decide +kernel)

def wireM6R9S0 : ℕ × ℕ := by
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
    let x ← collect [267, 264]
    let y ← collect [836, 839]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM6R9S0 : Bundle.Follows s 32768 wireM6R9S0.1 wireM6R9S0.2 :=
  Bundle.follow readyGate9 (by decide +kernel) (by decide +kernel)

def wireM6R21S0 : ℕ × ℕ := by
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
    let x ← collect [849, 851, 847, 843, 845, 840, 264, 267, 837, 270, 273, 834]
    let y ← collect [852, 854, 856, 953, 955, 959, 962, 963, 965, 967, 968, 970]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM6R21S0 : Bundle.Follows s 34359738368 wireM6R21S0.1 wireM6R21S0.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

def wireM6R21S1 : ℕ × ℕ := by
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
    let x ← collect [275, 826, 278]
    let y ← collect [972, 974, 977]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM6R21S1 : Bundle.Follows s 34359738368 wireM6R21S1.1 wireM6R21S1.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

def wireM6R24S0 : ℕ × ℕ := by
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
    let x ← collect [718, 710, 722, 740, 760, 771, 778, 779, 781, 783, 784, 796]
    let y ← collect [853, 857, 858, 859, 876, 888, 895, 896, 898, 899, 900, 912]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM6R24S0 : Bundle.Follows s 1099511627776 wireM6R24S0.1 wireM6R24S0.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

def wireM6R24S1 : ℕ × ℕ := by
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
    let x ← collect [797, 804, 805, 807, 808, 809, 810, 817, 818, 819, 821, 822]
    let y ← collect [913, 920, 921, 923, 924, 925, 926, 933, 934, 935, 937, 938]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM6R24S1 : Bundle.Follows s 1099511627776 wireM6R24S1.1 wireM6R24S1.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

def wireM6R24S2 : ℕ × ℕ := by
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
    let x ← collect [823, 824, 825, 826, 834, 837, 840, 843, 845, 847, 849, 851]
    let y ← collect [939, 940, 941, 942, 944, 945, 946, 947, 948, 949, 950, 951]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM6R24S2 : Bundle.Follows s 1099511627776 wireM6R24S2.1 wireM6R24S2.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

def wireM6R24S3 : ℕ × ℕ := by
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
    let x ← collect [707, 782, 705, 703, 701, 694, 603, 606, 610]
    let y ← collect [954, 957, 960, 966, 971, 975, 980, 981, 982]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM6R24S3 : Bundle.Follows s 1099511627776 wireM6R24S3.1 wireM6R24S3.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

lemma q716 : Good s t716 := Bundle.recover ready fiveMask_ok wiredM6R0S0 0 (by decide) t716 p57 (by decide +kernel) (by decide +kernel)
lemma q717 : Good s t717 := Bundle.recover ready fiveMask_ok wiredM6R3S0 0 (by decide) t717 q127 (by decide +kernel) (by decide +kernel)
lemma q718 : Good s t718 := shift hs t718 1099511660577 0xcae0074e5000300120c0057d7000e0011c300583a001900123d00585e0013001b2c0031a5001a0024ce003202001a002491003204001500253f003333001a0024fa0032ea00010024f40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q719 : Good s t719 := shift hs t719 1099511627776 0x5ed40074e500030034630057d7000e00349f00583a00190034d100585e0013000cf20031a5001a000d25003202001a000d4f0032040015001124003333001a000df40032ea00010012540033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q720 : Good s t720 := shift hs t720 1099512676352 0x34510074e50003000d260057d7000e000d3b00583a0019000d4000585e0013000e8a0031a5001a000c68003202001a000c5e0032040015000f4c003333001a000cf50032ea0001000fa50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cells12 : List ℕ := [rawCell768, rawCell769, rawCell770, rawCell771, rawCell772, rawCell773, rawCell774, rawCell775, rawCell776, rawCell777, rawCell778, rawCell779, rawCell780, rawCell781, rawCell782, rawCell783, rawCell784, rawCell785, rawCell786, rawCell787, rawCell788, rawCell789, rawCell790, rawCell791, rawCell792, rawCell793, rawCell794, rawCell795, rawCell796, rawCell797, rawCell798, rawCell799, rawCell800, rawCell801, rawCell802, rawCell803, rawCell804, rawCell805, rawCell806, rawCell807, rawCell808, rawCell809, rawCell810, rawCell811, rawCell812, rawCell813, rawCell814, rawCell815, rawCell816, rawCell817, rawCell818, rawCell819, rawCell820, rawCell821, rawCell822, rawCell823, rawCell824, rawCell825, rawCell826, rawCell827, rawCell828, rawCell829, rawCell830, rawCell831]
def group12 : Short.Bucket s stream stride := ⟨cells12,by decide +kernel,directPush (x:=rawCell768) (by decide +kernel) q658 (directPush (x:=rawCell769) (by decide +kernel) q659 (directPush (x:=rawCell770) (by decide +kernel) q660 (directPush (x:=rawCell771) (by decide +kernel) q661 (directPush (x:=rawCell772) (by decide +kernel) q662 (directPush (x:=rawCell773) (by decide +kernel) q663 (directPush (x:=rawCell774) (by decide +kernel) q664 (directPush (x:=rawCell775) (by decide +kernel) q665 (directPush (x:=rawCell776) (by decide +kernel) q666 (directPush (x:=rawCell777) (by decide +kernel) q667 (directPush (x:=rawCell778) (by decide +kernel) q668 (directPush (x:=rawCell779) (by decide +kernel) q669 (directPush (x:=rawCell780) (by decide +kernel) q670 (directPush (x:=rawCell781) (by decide +kernel) q671 (directPush (x:=rawCell782) (by decide +kernel) q672 (directPush (x:=rawCell783) (by decide +kernel) q673 (directPush (x:=rawCell784) (by decide +kernel) q674 (directPush (x:=rawCell785) (by decide +kernel) q675 (directPush (x:=rawCell786) (by decide +kernel) q676 (directPush (x:=rawCell787) (by decide +kernel) q677 (directPush (x:=rawCell788) (by decide +kernel) q678 (directPush (x:=rawCell789) (by decide +kernel) q679 (directPush (x:=rawCell790) (by decide +kernel) q680 (directPush (x:=rawCell791) (by decide +kernel) q681 (directPush (x:=rawCell792) (by decide +kernel) q682 (directPush (x:=rawCell793) (by decide +kernel) q683 (directPush (x:=rawCell794) (by decide +kernel) q684 (directPush (x:=rawCell795) (by decide +kernel) q685 (directPush (x:=rawCell796) (by decide +kernel) q686 (directPush (x:=rawCell797) (by decide +kernel) q687 (directPush (x:=rawCell798) (by decide +kernel) q688 (directPush (x:=rawCell799) (by decide +kernel) q689 (directPush (x:=rawCell800) (by decide +kernel) q690 (directPush (x:=rawCell801) (by decide +kernel) q691 (directPush (x:=rawCell802) (by decide +kernel) q692 (directPush (x:=rawCell803) (by decide +kernel) q693 (directPush (x:=rawCell804) (by decide +kernel) q694 (directPush (x:=rawCell805) (by decide +kernel) q695 (directPush (x:=rawCell806) (by decide +kernel) q696 (directPush (x:=rawCell807) (by decide +kernel) q697 (directPush (x:=rawCell808) (by decide +kernel) q698 (directPush (x:=rawCell809) (by decide +kernel) q699 (directPush (x:=rawCell810) (by decide +kernel) q700 (directPush (x:=rawCell811) (by decide +kernel) q701 (directPush (x:=rawCell812) (by decide +kernel) q702 (directPush (x:=rawCell813) (by decide +kernel) q703 (directPush (x:=rawCell814) (by decide +kernel) q704 (directPush (x:=rawCell815) (by decide +kernel) q705 (directPush (x:=rawCell816) (by decide +kernel) q706 (directPush (x:=rawCell817) (by decide +kernel) q707 (directPush (x:=rawCell818) (by decide +kernel) q708 (directPush (x:=rawCell819) (by decide +kernel) q709 (directPush (x:=rawCell820) (by decide +kernel) q710 (directPush (x:=rawCell821) (by decide +kernel) q711 (directPush (x:=rawCell822) (by decide +kernel) q712 (directPush (x:=rawCell823) (by decide +kernel) q713 (directPush (x:=rawCell824) (by decide +kernel) q714 (directPush (x:=rawCell825) (by decide +kernel) q715 (directPush (x:=rawCell826) (by decide +kernel) p110 (directPush (x:=rawCell827) (by decide +kernel) q716 (directPush (x:=rawCell828) (by decide +kernel) q717 (directPush (x:=rawCell829) (by decide +kernel) q718 (directPush (x:=rawCell830) (by decide +kernel) q719 (directPush (x:=rawCell831) (by decide +kernel) q720 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q721 : Good s t721 := shift hs t721 1099513724928 0xfe80074e50003000e320057d7000e000f6c00583a0019000f2d00585e00130015a10031a5001a0010e8003202001a0011110032040015001579003333001a0011f10032ea00010015cc0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q722 : Good s t722 := shift hs t722 1099514773504 0x12a80074e500030014fc0057d7000e0015d800583a001900164100585e0013002af80031a5001a0023f8003202001a0024d60032040015002813003333001a0024c90032ea00010028c80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p111 : Good s v111 := Short.verify (d:=stride) hs stream_ok v111 [(0x87b8100c000000000000000000000000000000000000000000000000000000000000000000000,packedGroup1), (0x260,packedGroup2), (0x15603c01781206cac0240dd006690000926f5bd2492d510723b4c480004c00000000000000000,packedGroup3), (0x9a299a3b31f0300e623704ce0000e00440000000003200600030220000030024001800001406ec0f,group4), (0x9f1546b6f84b54d9733c638d8e0bc0bf8752dc9a0f984a0d3188fb71101378000a27b641eb6000d5,group5), (0x3f0000482000c0082b60e2c00000f37834964b3213ae50d1b9893053ee53f64292c7cae32b14888b,group6), (0x3c87ac9dbec1ebbccb7587b7ef64003e63b2081be38ee1d2b5d4c0020417050009e018a1f612d9a2,group7), (0x9540ec1b1860e6c88050968aa1522b47773f318934ea3a96d07af7d7909c2b249134dbd5a189a573,group8), (0x188cc68644d8c8d4da54cad756a7868f00a25860d4000e0312b94eb0100b0001b002c00222000018,group9), (0xe81ed000136a8b255e3974814163227f291dba1556eafd92602cb242edfe76fa8684e2ace6369b41,group10), (0xace9cbe587a3b0ee3346c5dcb3635d3801c000000000000000000000184004a200010006c00280a0,group11), (0x2ae894387e5aa5c5f91970038019c8d27ea0ab93d1c870cbdcf62583c9dd7b99dcac492a6d31c2,group12)] (Packet.add 22 q722 (partial_zero s)) (by decide +kernel)
lemma q723 : Good s t723 := Bundle.recover ready fiveMask_ok wiredM6R6S0 0 (by decide) t723 p56 (by decide +kernel) (by decide +kernel)
lemma q724 : Good s t724 := Bundle.recover ready fiveMask_ok wiredM6R9S0 0 (by decide) t724 p54 (by decide +kernel) (by decide +kernel)
lemma p112 : Good s v112 := Short.verify (d:=stride) hs stream_ok v112 [(0x5b9e506a02d1f5a6b0f6a5200000000000000000000000000000000000000000000000000000000,packedGroup1), (0x3000a0,packedGroup2), (0x1803381e03c8020459e0281ec037608000e3d5dc9a095a62c3f8933f40006400000000000000000,packedGroup3), (0x1673a942b400280f52f205c4000340048000000000080016c0201c00000b0016005000001a0ca013,group4), (0x9de04914862e991f03d2f2407e9e8a96273dbb9a606110b7a95deb400c05a000448aca5cd8602760,group5), (0x18ce08e5e002000100003900000082f0026cf6fd10602f2d2b2eef402e28ecbd68044b9d38c20667,group6), (0xc102d12c04a69604ea21df2b06840002c41439ed814000000031400ac40906260e08016425eb3993,group7), (0xccc0c3336320a747ca66224e8bde0297b90c008f663ce929eec0f75ca3b7811c7511855700193342,group8), (0x8e670b9b70a29a66e33edc48ca27ad9af848422046000d029a62d5a05a4a2041300020059000001c,group9), (0x702f4000071b0db7177da296bb8363c5009946b067a7d80313bf928bf08118675e80025464b85ba5,group10), (0x54624c31500b9e5455ee2840e5d82098013c01e592e7192ac896a80a73c007a2001cde05400f02a0,group11), (0x3a004524590f37a9d5dd1f60c29bd3cd19b9502e514c3f5c4ac217b19464d53933a15fbb330894,group12)] (Packet.add 25 q723 (Packet.add 6 q724 (Packet.add 21 q722 (Packet.add 3 p111 (partial_zero s))))) (by decide +kernel)
lemma q725 : Good s t725 := Bundle.recover ready fiveMask_ok wiredM6R6S0 5 (by decide) t725 p55 (by decide +kernel) (by decide +kernel)
lemma q726 : Good s t726 := Bundle.recover ready fiveMask_ok wiredM6R9S0 5 (by decide) t726 p53 (by decide +kernel) (by decide +kernel)
lemma p113 : Good s v113 := Short.verify (d:=stride) hs stream_ok v113 [(0x75ec9994079b9ae19f315fa00000000000000000000000000000000000000000000000000000000,packedGroup1), (0x1b00140,packedGroup2), (0x5400583c0d04030601900c17200a6900008e5fe2b88a73262deab48240002000000000000000000,packedGroup3), (0x39362570b870040d6e1b07300001c007000000000028005fa0c8360000190022005c000022036c0b,group4), (0x78a36a013186eecea241bc242ca2f3cb1cf854c819babc712cdc7a4dac0f80004135165068002910,group5), (0xeb7007af8006400b0000ae40000334102d69d6d4acd01768ea08a1a86c4c36424989b671ec2e42c5,group6), (0x246efb6d58225cb4508ef3a8d568007b62795c0a2c80000000be400af016060207641645b8de6ef5,group7), (0x9581cc27aa13c8acaf8605ad92ec0320e1cf6516d8e2fb5a553313a759f85212279ecc39dd1ce1ba,group8), (0x10762f5ea371983a878ed12f5458a360148ad8e018000280b1068f30561be14090014002ba00001e,group9), (0x781b9000126e247950a3a757a16f440a900cf758596464365a20e454332abb9a534906f798ea206f,group10), (0x69c2a060af48e0575e89ca191ae1db400016827bec2c5edc26e91e061b40022000370300000c02a0,group11), (0x80031c9878226e756bc4a68ed07ac5907f1318edda21d82ab31e7a44a091008c758421fbf62a5,group12)] (Packet.add 23 q725 (Packet.add 8 q726 (Packet.add 20 q723 (Packet.add 23 q722 (Packet.add 8 p111 (Packet.add 28 p112 (partial_zero s))))))) (by decide +kernel)
lemma q727 : Good s t727 := Bundle.recover ready fiveMask_ok wiredM6R3S0 5 (by decide) t727 p56 (by decide +kernel) (by decide +kernel)
lemma q728 : Good s t728 := Bundle.recover ready fiveMask_ok wiredM6R6S0 10 (by decide) t728 q167 (by decide +kernel) (by decide +kernel)
lemma p114 : Good s v114 := Short.verify (d:=stride) hs stream_ok v114 [(0x6719a6100d3ba9c0059618000000000000000000000000000000000000000000000000000000000,packedGroup1), (0x9002a0,packedGroup2), (0x400ed02209cc0f0050704c0c1038760000dba3125a3170a22096011500001000000000000000000,packedGroup3), (0x6c2ecf37d7601c0debc8032a000240018000000000000044a0c0120000070016000c0000160f501d,group4), (0xd2c14a3e86311073cbb1b2df2055dd46eacf4debc51e5bab23ce799ab00460000cf3724095203868,group5), (0xd5840370e00640051c001180000345202a4053116964e88de40032fa9407c1859b8bbe5d2d765de4,group6), (0xd9d43882830510def82107385d50005c421e2539d83a691cc028c008c00e00180be41261f0758ecd,group7), (0x4cc1d75f2a5ab9325f69b0b1e71f4fd3f3df57db72445ad08d34fd537ab7b2c1d63f3b6856112f66,group8), (0x575279a7091682369b86c472b788a05ae5b3eac0ce0007828d19fb4058050000f000c00544000016,group9), (0x5006000019de67ba973604c033b09dee4403951b112562043177a5d36f2495a05f10ef641d634439,group10), (0x4cd782db9a700a57dad97482a7cd6c58008d800000000000000000002e40076400036000c0088320,group11), (0x38006b0849212cc40d76817378012afabaeeeab79a0b1f211665317b51e082b8ad919b6f65c618,group12)] (Packet.add 22 q727 (Packet.add 9 q728 (Packet.add 21 q722 (Packet.add 30 p111 (Packet.add 5 p112 (Packet.add 12 p113 (partial_zero s))))))) (by decide +kernel)
lemma q729 : Good s t729 := Bundle.recover ready fiveMask_ok wiredM6R3S0 10 (by decide) t729 p55 (by decide +kernel) (by decide +kernel)
lemma p115 : Good s v115 := Short.verify (d:=stride) hs stream_ok v115 [(0x109c2006016ac31f93e3bc14d000000000000000000000000000000000000000000000000000000,packedGroup1), (0xe00140,packedGroup2), (0x4c1b300a0eb80f056900640d5010ad8000a835555df4c6a67bf351d200002c00000000000000000,packedGroup3), (0xf6cbb93307d8200e2eb5043a000140038000000000220030809028000018001a0064000020003009,group4), (0x419d3b1ec10873f0181e5e1caf5be7786154d47cf60951c6888452cac0308000695f9d4fa304ce3,group5), (0x58e0088ce004800a58007600000157903bba041e896e8040debb398c032a4bb0be4a84d7849828a2,group6), (0x21d57c0d44e0fcfdad167db3c6cc00cd522e2ccff03c3073409d4002c802059206a4186b722f3a03,group7), (0xba8136661e4a23c45903ea675836fd2204ef2354489e1e30f74714250d3ba3f4d34ae013ebccc9a1,group8), (0x5cfa4324fd24cc60c332e833d401115b878d8220a8000e030d81e6203c010000800120049e00000c,group9), (0x500980000876349c7bcd9a8e5719e045694511b09be1105c77ac0cb8f5af32c12be3c0437134be6e,group10), (0x7843b86ea09301262ad4dc1b7eb5486800d08000000000000000000063c0019000002005c0030140,group11), (0x24003887b880392f811c6ae462cb22b0360fbb48f32304db25e1d465acd431ab28169a4db3be3b,group12)] (Packet.add 5 q729 (Packet.add 19 q722 (Packet.add 5 p111 (Packet.add 6 p112 (Packet.add 25 p113 (Packet.add 17 p114 (partial_zero s))))))) (by decide +kernel)
lemma q730 : Good s t730 := Bundle.recover ready fiveMask_ok wiredM6R0S0 5 (by decide) t730 p56 (by decide +kernel) (by decide +kernel)
lemma p116 : Good s v116 := Short.verify (d:=stride) hs stream_ok v116 [(0x60de94806553009c54417740000000000000000000000000000000000000000000000000000000,packedGroup1), (0x16003c0,packedGroup2), (0x1812f01600381804f34028024830208000e8e5bd868e337a6dac9bf180005000000000000000000,packedGroup3), (0x2cdd677058700202815206c600036005800000000002007bc0f01200001a0028005400002c0f0815,group4), (0xb945b930263e396ba907d31a716691cc40c64137901555860cccad175c0818000b1b8c4b380075de,group5), (0x25da040060000005f5e0f4400001f4081c2412b3e1102677b7bb2803a1aa891b4e2df9acc2f79cc7,group6), (0xd996944719714a6bc6c944416500001be5d5c43d4b4f5d92dbe040046806013806200798e96ee9dd,group7), (0xc6c049c0793f8c058532ae9bee4798d3f6cded0957abcaf287a4a035772d49f5dde2b7c792a29609,group8), (0xe842bc8c2fbf50483b716a4017a5a13c16a56c807980078044d8dd706813000080018002ba000011,group9), (0x9825600007600139e582e0fa39d0f090322e4d5e9e5caf223bb6f0c72f6b60a549ce664559d6e4ac,group10), (0xe47189d68702f193fac424902d4bc238000480000000000000000000498001900003a004400f02a0,group11), (0x160058c1c3011046e498d9cf07947eb03a42c31872818739c779a53c91bb0e4a68806b23bf037c,group12)] (Packet.add 6 q730 (Packet.add 25 q729 (Packet.add 26 q722 (Packet.add 24 p111 (Packet.add 20 p112 (Packet.add 2 p114 (Packet.add 5 p115 (partial_zero s)))))))) (by decide +kernel)
lemma q731 : Good s t731 := Bundle.recover ready fiveMask_ok wiredM6R0S0 10 (by decide) t731 p55 (by decide +kernel) (by decide +kernel)
lemma p117 : Good s v117 := Short.verify (d:=stride) hs stream_ok v117 [(0x46eb51800ab55676ded8311e5c80000000000000000000000000000000000000000000000000000,packedGroup1), (0xe00340,packedGroup2), (0x1815502401201c00caa0780fe81b6080000116bd66b3c3eacddfb0d6c0005c00000000000000000,packedGroup3), (0x19fc081916e00e0c537d070000016007800000000020002ec0601c0000160004005800001400d411,group4), (0xa43108b7694a8a9cd379b49bad1e7ed77b3602bb0f34dda4ba163de7101808000bf60d49c9c013cc,group5), (0xc3ca07d9e005800e81a0e3000003cb001b29bb450e14893e7d8a28859143c137073f45ab40644554,group6), (0xd1600e07daf1d6a8f929bb7d544000848c9518083428a702322c8002881305740ec804ee5d540017,group7), (0xed405ae340201fb4b04f576368f19ec01551e2a856c5b435f0278fc0699e004f145980564b093af5,group8), (0x332781f38da22350b54eea80f6e8fcc3dabc82c04b800d01ace7b980100400008003a002ba00001a,group9), (0x20036000011c6dab06fc501bdbdbcbec6907e05848c8bcc5644f2fea0b8f5e2cee33bcb16fc2e4e5,group10), (0x83ba57c575c494628a21685ce6afb6b000cb000000000000000000007260034600026002c0070120,group11), (0x30004d44284680c13a20f1c693d9ad6a615f98ca87e2299bd82e4545fa16c9387456aef407c59d,group12)] (Packet.add 13 q731 (Packet.add 23 q722 (Packet.add 9 p112 (Packet.add 26 p113 (Packet.add 21 p114 (Packet.add 12 p115 (Packet.add 25 p116 (partial_zero s)))))))) (by decide +kernel)
lemma q732 : Good s t732 := Bundle.recover ready fiveMask_ok wiredM6R3S0 15 (by decide) t732 p54 (by decide +kernel) (by decide +kernel)
lemma p118 : Good s v118 := Short.verify (d:=stride) hs stream_ok v118 [(0x50ee896200d67018a7956c15bd320f3633c3411f6a5204c00000000000000000000000000000000,packedGroup1), (0x13003a0,packedGroup2), (0x40073832088c1100d7c00003a0271c0000d36ae376da75035498e56240005400000000000000000,packedGroup3), (0x534e8ac535981c0d23a7051e00026007800000000032007b20901e000001001e004400003c05c817,group4), (0x9281e78119de7af8aefa8e12b1b8bd6248b32af6a78309a9bc9f414f0c055800b234e880e9e06128,group5), (0x89b400020002800058000ec0000230a82d8d97d723db627974844172ec8dd6a589605abed53d487a,group6), (0x73a036ab45ab4812aa486ab27eb4003c96519bc8da78ddde60e3800b340f025808f4126d634689b6,group7), (0xc3c160de4eea65c1e4ee79f30b09fbb206047697d5fd584015abaf08eac69db6269bb4b39d114063,group8), (0x92a3aaecc0f1b4d7ea5a19d322e2525110716560f0400800c35f46805696be81a002e0022200001a,group9), (0x300560001d2be0413241c651d2559ea8586de298e5a2fc39033b878604e34b18654643e20edf68db,group10), (0xe2ca87780452b6beb40fefac6613bde000660000000000000000000e108007700066a900800a82c0,group11), (0x32004a43998902400ededfb8fb8289a52cf8b5b578fe7b8d585364a8680e1eb60f92d17b9a8398,group12)] (Packet.add 12 q732 (Packet.add 7 q725 (Packet.add 6 q723 (Packet.add 17 q722 (Packet.add 25 p111 (Packet.add 17 p112 (Packet.add 28 p113 (Packet.add 30 p114 (Packet.add 15 p115 (Packet.add 20 p116 (Packet.add 18 p117 (partial_zero s)))))))))))) (by decide +kernel)
lemma q733 : Good s t733 := Bundle.recover ready fiveMask_ok wiredM6R21S0 0 (by decide) t733 p117 (by decide +kernel) (by decide +kernel)
lemma q734 : Good s t734 := Bundle.recover ready fiveMask_ok wiredM6R24S0 0 (by decide) t734 p106 (by decide +kernel) (by decide +kernel)
lemma q735 : Good s t735 := Bundle.recover ready fiveMask_ok wiredM6R21S0 5 (by decide) t735 p118 (by decide +kernel) (by decide +kernel)
lemma p119 : Good s v119 := Short.verify (d:=stride) hs stream_ok v119 [] (Packet.add 27 q733 (Packet.add 4 q734 (Packet.add 16 q735 (partial_zero s)))) (by decide +kernel)
lemma q736 : Good s t736 := Bundle.recover ready fiveMask_ok wiredM6R21S0 10 (by decide) t736 p116 (by decide +kernel) (by decide +kernel)
lemma q737 : Good s t737 := Bundle.recover ready fiveMask_ok wiredM6R24S0 5 (by decide) t737 p104 (by decide +kernel) (by decide +kernel)
lemma q738 : Good s t738 := Bundle.recover ready fiveMask_ok wiredM6R24S0 10 (by decide) t738 p107 (by decide +kernel) (by decide +kernel)
lemma q739 : Good s t739 := Bundle.recover ready fiveMask_ok wiredM6R24S0 15 (by decide) t739 p109 (by decide +kernel) (by decide +kernel)
lemma q740 : Good s t740 := shift hs t740 2199023255555 0x19c40074e500030024fc0057d7000e00269d00583a0019002a8500585e001300368b0031a5001a00375e003202001a003a7a0032040015003b80003333001a003b8c0032ea00010040c00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q741 : Good s t741 := shift hs t741 2199023255586 0x14d10074e500030021130057d7000e00266700583a001900269d00585e00130034440031a5001a003774003202001a00375e0032040015003be3003333001a003b800032ea0001003b8c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q742 : Good s t742 := shift hs t742 2199023255617 0x15570074e500030021240057d7000e00267700583a001900266700585e00130033fe0031a5001a00374d003202001a0037740032040015003bcc003333001a003be30032ea0001003b800033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q743 : Good s t743 := shift hs t743 2199023255648 0x19540074e500030025130057d7000e0029c300583a001900267700585e001300366c0031a5001a003a7b003202001a00374d0032040015003fb5003333001a003bcc0032ea0001003be30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q744 : Good s t744 := shift hs t744 2199023255616 0x135a0074e500080013830057d700050014080057fa001c00195400583a000900155700585e001200228900323f0015001f95003192000a0024bc003290000f00205c0031f40018002513003202000d002124003204001a0024e40032a900070024d200321e000500213900324800020029c300333300160026770032ea000d0026670033b6000d0036640016ab001800366c0012d800170033fe00130d000f003a7b0017b8000900374d0013d100130037740017f60013003a820017f4001b0037040013bb00130037490018260014003fb500235e0005003bcc001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q745 : Good s t745 := shift hs t745 2199023255616 0x13e800587b00100013830057d7000a0014080057fa001800195400583a001700155700585e000a0029ee00349f000700228900323f0012001f190031ac001d001f4f0031a80003001f9500319200120023ec0031cd00090020190031ba001200201c0031a600180020480031a5000d0024e00031db00190020ed0031f900020024bc003290001e00205c0031f4000f002513003202001600212400320400100024e40032a900030024d200321e000d00213900324800180029c300333300080026770032ea000d0026670033b6001d0036640016ab000600367500127c000300343a0012fc000600366c0012d800120033fe00130d0017003a53001a5b00090037230015e2001b0036fe001a89000200374d0013d100020037740017f6000b003a820017f400010037040013bb0003003749001826000b003fb500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q746 : Good s t746 := shift hs t746 2199023256578 0x138f0074e500030020d00057d7000e0020f500583a001900253700585e00130036ab0031a5001a003495003202001a0036c10032040015003749003333001a0037630032ea0001003a4a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q747 : Good s t747 := shift hs t747 2199023256609 0x10720074e50003001ca20057d7000e00213900583a00190020f500585e00130034480031a5001a003461003202001a0034950032040015003704003333001a0037490032ea00010037630033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q748 : Good s t748 := shift hs t748 2199023256640 0x14080074e5000300205c0057d7000e0024d200583a001900213900585e001300368c0031a5001a0036dc003202001a0034610032040015003a82003333001a0037040032ea00010037490033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q749 : Good s t749 := shift hs t749 2199023256608 0xe640074e50008000f9e0057d700050013de0057fa001c00140800583a000900107200585e0012001d1b00323f0015001f8c003192000a0020ba003290000f00209e0031f4001800205c003202000d001ca2003204001a0025a30032a900070024e400321e000500216d00324800020024d200333300160021390032ea000d0020f50033b6000d0033de0016ab001800368c0012d8001700344800130d000f0036dc0017b800090034610013d100130034950017f60013003a8a0017f4001b0037540013bb00130037290018260014003a8200235e0005003704001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q750 : Good s t750 := shift hs t750 2199023256608 0xfb100587b0010000f9e0057d7000a0013de0057fa001800140800583a001700107200585e000a0024b100349f0007001d1b00323f0012001a8a0031ac001d001a9d0031a80003001f8c0031920012001f950031cd0009001b7b0031ba0012001b2a0031a600180020440031a5000d0020480031db0019001c390031f900020020ba003290001e00209e0031f4000f00205c0032020016001ca200320400100025a30032a900030024e400321e000d00216d00324800180024d200333300080021390032ea000d0020f50033b6001d0033de0016ab00060033c400127c00030032330012fc000600368c0012d8001200344800130d001700366c001a5b00090033fe0015e2001b003444001a8900020034610013d100020034950017f6000b003a8a0017f400010037540013bb0003003729001826000b003a8200235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q751 : Good s t751 := shift hs t751 2199023257601 0x13d40074e5000300214d0057d7000e00216d00583a001900250a00585e00130036e90031a5001a00347f003202001a00373f0032040015003754003333001a0037290032ea0001003a890033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q752 : Good s t752 := shift hs t752 2199023257632 0x13de0074e5000300209e0057d7000e0024e400583a001900216d00585e001300366d0031a5001a0036fb003202001a00347f0032040015003a8a003333001a0037540032ea00010037290033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q753 : Good s t753 := shift hs t753 2199023257600 0x11360074e500080013350057d700050017fd0057fa001c0013de00583a00090013d400585e0012001d4000323f001500254f003192000a002515003290000f0025030031f4001800209e003202000d00214d003204001a0028c00032a900070025a300321e000500258c00324800020024e4003333001600216d0032ea000d00250a0033b6000d0036690016ab001800366d0012d800170036e900130d000f0036fb0017b8000900347f0013d1001300373f0017f60013003ade0017f4001b0037870013bb0013003ac90018260014003a8a00235e0005003754001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q754 : Good s t754 := shift hs t754 2199023257600 0x127100587b00100013350057d7000a0017fd0057fa00180013de00583a00170013d400585e000a00244300349f0007001d4000323f0012001f220031ac001d0020f40031a8000300254f0031920012001f8c0031cd0009001ff70031ba00120020360031a600180024c60031a5000d0020440031db00190020db0031f90002002515003290001e0025030031f4000f00209e003202001600214d00320400100028c00032a900030025a300321e000d00258c00324800180024e4003333000800216d0032ea000d00250a0033b6001d0036690016ab000600341300127c000300344e0012fc000600366d0012d800120036e900130d001700368c001a5b00090034480015e2001b0036ab001a89000200347f0013d1000200373f0017f6000b003ade0017f400010037870013bb0003003ac9001826000b003a8a00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q755 : Good s t755 := shift hs t755 2199023257600 0x11360074e500020013530057e4001c0013350057d700040017fd0057fa001b0013de00583a00160013d400585e000d00244300349f0015001d4000323f000a001f220031ac000a00254f00319200150020360031a600180020440031db00050020db0031f9000200251500329000130025030031f4000900209e003202001800214d00320400110028c00032a900140025a300321e000200258c003248000c0024e4003333000600216d0032ea000b00250a0033b6000b0036690016ab00070039eb0016fc001800368c001a5b001b0034480015e200130036ab001a89001400376800139a001800375000139700110036fb0017b8000e00347f0013d1000b00373f0017f6000b003ade0017f4001c0037870013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q756 : Good s t756 := Bundle.recover ready fiveMask_ok wiredM6R24S0 20 (by decide) t756 q650 (by decide +kernel) (by decide +kernel)
lemma q757 : Good s t757 := shift hs t757 2199023288322 0x13560074e500030024f10057d7000e00211300583a00190024fc00585e00130033f50031a5001a003708003202001a003a5b0032040015003774003333001a00375e0032ea0001003a7a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q758 : Good s t758 := shift hs t758 2199023288353 0x10190074e500030020fd0057d7000e00212400583a001900211300585e00130032330031a5001a003717003202001a003708003204001500374d003333001a0037740032ea000100375e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q759 : Good s t759 := shift hs t759 2199023288384 0x13830074e500030024bc0057d7000e00251300583a001900212400585e00130033c40031a5001a003a96003202001a0037170032040015003a7b003333001a00374d0032ea00010037740033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q760 : Good s t760 := shift hs t760 2199023288352 0xde70074e500080012f40057d70005000f9e0057fa001c00138300583a000900101900585e0012001c9300323f0015001a9d003192000a00252a003290000f0020ba0031f400180024bc003202000d0020fd003204001a00209e0032a9000700205c00321e0005001ca2003248000200251300333300160021240032ea000d0021130033b6000d00369a0016ab00180033c40012d8001700323300130d000f003a960017b800090037170013d100130037080017f600130036dc0017f4001b0034610013bb00130034950018260014003a7b00235e000500374d001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q761 : Good s t761 := shift hs t761 2199023288352 0xefa00587b00100012f40057d7000a000f9e0057fa001800138300583a001700101900585e000a00240900349f0007001c9300323f0012001a1d0031ac001d001f330031a80003001a9d0031920012001f4f0031cd0009001b1b0031ba00120020410031a60018001b2a0031a5000d00201c0031db0019001b9e0031f9000200252a003290001e0020ba0031f4000f0024bc00320200160020fd003204001000209e0032a9000300205c00321e000d001ca2003248001800251300333300080021240032ea000d0021130033b6001d00369a0016ab000600368f00127c000300343e0012fc00060033c40012d8001200323300130d0017003675001a5b000900343a0015e2001b003429001a8900020037170013d100020037080017f6000b0036dc0017f400010034610013bb0003003495001826000b003a7b00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q762 : Good s t762 := shift hs t762 2199023289345 0xfc50074e500030020f80057d7000e001ca200583a00190020d000585e001300344e0031a5001a00349d003202001a00370f0032040015003461003333001a0034950032ea00010036c10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q763 : Good s t763 := shift hs t763 2199023289376 0xf9e0074e500030020ba0057d7000e00205c00583a0019001ca200585e00130034130031a5001a0036da003202001a00349d00320400150036dc003333001a0034610032ea00010034950033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q764 : Good s t764 := shift hs t764 2199023289344 0xd9c0074e500080013040057d700050013350057fa001c000f9e00583a0009000fc500585e00120017e800323f00150020f4003192000a002509003290000f0025150031f400180020ba003202000d0020f8003204001a0025030032a9000700209e00321e000500214d003248000200205c0033330016001ca20032ea000d0020d00033b6000d0036600016ab00180034130012d8001700344e00130d000f0036da0017b8000900349d0013d1001300370f0017f600130036fb0017f4001b00347f0013bb001300373f00182600140036dc00235e0005003461001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q765 : Good s t765 := shift hs t765 2199023289344 0xea800587b00100013040057d7000a0013350057fa0018000f9e00583a0017000fc500585e000a001f7200349f00070017e800323f00120019fc0031ac001d00212c0031a800030020f40031920012001a9d0031cd0009001b0f0031ba00120020370031a600180020360031a5000d001b2a0031db0019001bbb0031f90002002509003290001e0025150031f4000f0020ba00320200160020f800320400100025030032a9000300209e00321e000d00214d003248001800205c0033330008001ca20032ea000d0020d00033b6001d0036600016ab00060033fa00127c00030034100012fc00060034130012d8001200344e00130d00170033c4001a5b00090032330015e2001b0033f5001a89000200349d0013d1000200370f0017f6000b0036fb0017f4000100347f0013bb000300373f001826000b0036dc00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q766 : Good s t766 := shift hs t766 2199023290368 0x13350074e500030025150057d7000e00209e00583a001900214d00585e001300369d0031a5001a003772003202001a00374a00320400150036fb003333001a00347f0032ea000100373f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q767 : Good s t767 := shift hs t767 2199023289344 0xd9c0074e50002000f1c0057e4001c0013040057d700040013350057fa001b000f9e00583a0016000fc500585e000d001f7200349f00150017e800323f000a0019fc0031ac000a0020f400319200150020370031a60018001b2a0031db0005001bbb0031f9000200250900329000130025150031f400090020ba00320200180020f800320400110025030032a9001400209e00321e000200214d003248000c00205c0033330006001ca20032ea000b0020d00033b6000b0036600016ab000700369d0016fc00180033c4001a5b001b0032330015e200130033f5001a89001400377200139a001800374a00139700110036da0017b8000e00349d0013d1000b00370f0017f6000b0036fb0017f4001c00347f0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q768 : Good s t768 := Bundle.recover ready fiveMask_ok wiredM6R24S0 25 (by decide) t768 q661 (by decide +kernel) (by decide +kernel)
lemma q769 : Good s t769 := shift hs t769 2199023321089 0x137d0074e5000300251b0057d7000e0020fd00583a00190024f100585e00130034100031a5001a003746003202001a003aa70032040015003717003333001a0037080032ea0001003a5b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q770 : Good s t770 := shift hs t770 2199023321120 0x12f40074e5000300252a0057d7000e0024bc00583a00190020fd00585e00130033fa0031a5001a003a97003202001a0037460032040015003a96003333001a0037170032ea00010037080033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q771 : Good s t771 := shift hs t771 2199023321088 0x10920074e5000800175e0057d700050013040057fa001c0012f400583a000900137d00585e0012001cee00323f001500212c003192000a0028bd003290000f0025090031f4001800252a003202000d00251b003204001a0025150032a900070020ba00321e00050020f800324800020024bc00333300160020fd0032ea000d0024f10033b6000d0039d40016ab00180033fa0012d8001700341000130d000f003a970017b800090037460013d10013003aa70017f600130036da0017f4001b00349d0013bb001300370f0018260014003a9600235e0005003717001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q772 : Good s t772 := shift hs t772 2199023321088 0x121400587b001000175e0057d7000a0013040057fa00180012f400583a001700137d00585e000a00236e00349f0007001cee00323f0012001e790031ac001d00252f0031a8000300212c0031920012001f330031cd0009001fa80031ba00120024710031a600180020370031a5000d0020410031db00190020490031f900020028bd003290001e0025090031f4000f00252a003202001600251b00320400100025150032a900030020ba00321e000d0020f800324800180024bc00333300080020fd0032ea000d0024f10033b6001d0039d40016ab00060036ea00127c00030036c20012fc00060033fa0012d8001200341000130d001700368f001a5b000900343e0015e2001b0036af001a8900020037460013d10002003aa70017f6000b0036da0017f4000100349d0013bb000300370f001826000b003a9600235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q773 : Good s t773 := shift hs t773 2199023322112 0x13040074e500030025090057d7000e0020ba00583a00190020f800585e00130036960031a5001a00373d003202001a00376500320400150036da003333001a00349d0032ea000100370f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q774 : Good s t774 := shift hs t774 2199023321088 0x10920074e500020012800057e4001c00175e0057d700040013040057fa001b0012f400583a001600137d00585e000d00236e00349f0015001cee00323f000a001e790031ac000a00212c00319200150024710031a600180020410031db00050020490031f900020028bd00329000130025090031f4000900252a003202001800251b00320400110025150032a900140020ba00321e00020020f8003248000c0024bc00333300060020fd0032ea000b0024f10033b6000b0039d40016ab00070036960016fc001800368f001a5b001b00343e0015e200130036af001a89001400373d00139a00180037650013970011003a970017b8000e0037460013d1000b003aa70017f6000b0036da0017f4001c00349d0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q775 : Good s t775 := Bundle.recover ready fiveMask_ok wiredM6R24S0 30 (by decide) t775 q668 (by decide +kernel) (by decide +kernel)
def cells13 : List ℕ := [rawCell832, rawCell833, rawCell834, rawCell835, rawCell836, rawCell837, rawCell838, rawCell839, rawCell840, rawCell841, rawCell842, rawCell843, rawCell844, rawCell845, rawCell846, rawCell847, rawCell848, rawCell849, rawCell850, rawCell851, rawCell852, rawCell853, rawCell854, rawCell855, rawCell856, rawCell857, rawCell858, rawCell859, rawCell860, rawCell861, rawCell862, rawCell863, rawCell864, rawCell865, rawCell866, rawCell867, rawCell868, rawCell869, rawCell870, rawCell871, rawCell872, rawCell873, rawCell874, rawCell875, rawCell876, rawCell877, rawCell878, rawCell879, rawCell880, rawCell881, rawCell882, rawCell883, rawCell884, rawCell885, rawCell886, rawCell887, rawCell888, rawCell889, rawCell890, rawCell891, rawCell892, rawCell893, rawCell894, rawCell895]
def group13 : Short.Bucket s stream stride := ⟨cells13,by decide +kernel,directPush (x:=rawCell832) (by decide +kernel) q721 (directPush (x:=rawCell833) (by decide +kernel) q722 (directPush (x:=rawCell834) (by decide +kernel) p111 (directPush (x:=rawCell835) (by decide +kernel) q723 (directPush (x:=rawCell836) (by decide +kernel) q724 (directPush (x:=rawCell837) (by decide +kernel) p112 (directPush (x:=rawCell838) (by decide +kernel) q725 (directPush (x:=rawCell839) (by decide +kernel) q726 (directPush (x:=rawCell840) (by decide +kernel) p113 (directPush (x:=rawCell841) (by decide +kernel) q727 (directPush (x:=rawCell842) (by decide +kernel) q728 (directPush (x:=rawCell843) (by decide +kernel) p114 (directPush (x:=rawCell844) (by decide +kernel) q729 (directPush (x:=rawCell845) (by decide +kernel) p115 (directPush (x:=rawCell846) (by decide +kernel) q730 (directPush (x:=rawCell847) (by decide +kernel) p116 (directPush (x:=rawCell848) (by decide +kernel) q731 (directPush (x:=rawCell849) (by decide +kernel) p117 (directPush (x:=rawCell850) (by decide +kernel) q732 (directPush (x:=rawCell851) (by decide +kernel) p118 (directPush (x:=rawCell852) (by decide +kernel) q733 (directPush (x:=rawCell853) (by decide +kernel) q734 (directPush (x:=rawCell854) (by decide +kernel) q735 (directPush (x:=rawCell855) (by decide +kernel) p119 (directPush (x:=rawCell856) (by decide +kernel) q736 (directPush (x:=rawCell857) (by decide +kernel) q737 (directPush (x:=rawCell858) (by decide +kernel) q738 (directPush (x:=rawCell859) (by decide +kernel) q739 (directPush (x:=rawCell860) (by decide +kernel) q740 (directPush (x:=rawCell861) (by decide +kernel) q741 (directPush (x:=rawCell862) (by decide +kernel) q742 (directPush (x:=rawCell863) (by decide +kernel) q743 (directPush (x:=rawCell864) (by decide +kernel) q744 (directPush (x:=rawCell865) (by decide +kernel) q745 (directPush (x:=rawCell866) (by decide +kernel) q746 (directPush (x:=rawCell867) (by decide +kernel) q747 (directPush (x:=rawCell868) (by decide +kernel) q748 (directPush (x:=rawCell869) (by decide +kernel) q749 (directPush (x:=rawCell870) (by decide +kernel) q750 (directPush (x:=rawCell871) (by decide +kernel) q751 (directPush (x:=rawCell872) (by decide +kernel) q752 (directPush (x:=rawCell873) (by decide +kernel) q753 (directPush (x:=rawCell874) (by decide +kernel) q754 (directPush (x:=rawCell875) (by decide +kernel) q755 (directPush (x:=rawCell876) (by decide +kernel) q756 (directPush (x:=rawCell877) (by decide +kernel) q757 (directPush (x:=rawCell878) (by decide +kernel) q758 (directPush (x:=rawCell879) (by decide +kernel) q759 (directPush (x:=rawCell880) (by decide +kernel) q760 (directPush (x:=rawCell881) (by decide +kernel) q761 (directPush (x:=rawCell882) (by decide +kernel) q762 (directPush (x:=rawCell883) (by decide +kernel) q763 (directPush (x:=rawCell884) (by decide +kernel) q764 (directPush (x:=rawCell885) (by decide +kernel) q765 (directPush (x:=rawCell886) (by decide +kernel) q766 (directPush (x:=rawCell887) (by decide +kernel) q767 (directPush (x:=rawCell888) (by decide +kernel) q768 (directPush (x:=rawCell889) (by decide +kernel) q769 (directPush (x:=rawCell890) (by decide +kernel) q770 (directPush (x:=rawCell891) (by decide +kernel) q771 (directPush (x:=rawCell892) (by decide +kernel) q772 (directPush (x:=rawCell893) (by decide +kernel) q773 (directPush (x:=rawCell894) (by decide +kernel) q774 (directPush (x:=rawCell895) (by decide +kernel) q775 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q776 : Good s t776 := Bundle.recover ready fiveMask_ok wiredM6R24S0 35 (by decide) t776 q669 (by decide +kernel) (by decide +kernel)
lemma q777 : Good s t777 := shift hs t777 2199023353856 0x175e0074e500030028bd0057d7000e00252a00583a001900251b00585e00130036c80031a5001a003ab5003202001a003aa90032040015003a97003333001a0037460032ea0001003aa70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q778 : Good s t778 := Bundle.recover ready fiveMask_ok wiredM6R24S0 40 (by decide) t778 q671 (by decide +kernel) (by decide +kernel)
lemma q779 : Good s t779 := Bundle.recover ready fiveMask_ok wiredM6R24S0 45 (by decide) t779 q673 (by decide +kernel) (by decide +kernel)
lemma q780 : Good s t780 := Bundle.recover ready fiveMask_ok wiredM6R24S0 50 (by decide) t780 q674 (by decide +kernel) (by decide +kernel)
lemma q781 : Good s t781 := shift hs t781 2199024304130 0x14190074e500030020650057d7000e0020f700583a001900257a00585e00130036730031a5001a003429003202001a00369200320400150036fe003333001a0037440032ea0001003ae10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q782 : Good s t782 := shift hs t782 2199024304161 0x10810074e50003001b9e0057d7000e0020ed00583a00190020f700585e00130034150031a5001a00343a003202001a0034290032040015003723003333001a0036fe0032ea00010037440033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q783 : Good s t783 := shift hs t783 2199024304192 0x14220074e5000300201c0057d7000e0024e000583a00190020ed00585e00130036740031a5001a003675003202001a00343a0032040015003a53003333001a0037230032ea00010036fe0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q784 : Good s t784 := shift hs t784 2199024304160 0xeae0074e50008000f870057d700050010130057fa001c00142200583a000900108100585e0012001cca00323f0015001a8a003192000a002041003290000f001b2a0031f4001800201c003202000d001b9e003204001a0020440032a9000700204800321e0005001c3900324800020024e000333300160020ed0032ea000d0020f70033b6000d00389b0016ab00180036740012d8001700341500130d000f0036750017b8000900343a0013d100130034290017f6001300366c0017f4001b0033fe0013bb00130034440018260014003a5300235e0005003723001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q785 : Good s t785 := shift hs t785 2199024304160 0xfc200587b0010000f870057d7000a0010130057fa001800142200583a001700108100585e000a0024b700349f0007001cca00323f0012001f670031ac001d001a1d0031a80003001a8a0031920012001f190031cd0009001aea0031ba001200203d0031a600180020a60031a5000d0024da0031db00190020ce0031f90002002041003290001e001b2a0031f4000f00201c0032020016001b9e00320400100020440032a9000300204800321e000d001c3900324800180024e000333300080020ed0032ea000d0020f70033b6001d00389b0016ab000600366400127c000300340a0012fc00060036740012d8001200341500130d0017003a11001a5b00090036de0015e2001b00371e001a89000200343a0013d100020034290017f6000b00366c0017f400010033fe0013bb0003003444001826000b003a5300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q786 : Good s t786 := shift hs t786 2199024305153 0x10010074e50003001bbb0057d7000e001c3900583a001900208100585e00130036cf0031a5001a003233003202001a0033f500320400150033fe003333001a0034440032ea000100368b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q787 : Good s t787 := shift hs t787 2199024305184 0x10130074e50003001b2a0057d7000e00204800583a0019001c3900585e00130036860031a5001a0033c4003202001a003233003204001500366c003333001a0033fe0032ea00010034440033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q788 : Good s t788 := shift hs t788 2199024305152 0xdc80074e50008000f1c0057d700050013530057fa001c00101300583a000900100100585e001200184200323f0015001f22003192000a002037003290000f0020360031f40018001b2a003202000d001bbb003204001a0024c60032a9000700204400321e00050020db00324800020020480033330016001c390032ea000d0020810033b6000d0036650016ab00180036860012d800170036cf00130d000f0033c40017b800090032330013d100130033f50017f6001300368c0017f4001b0034480013bb00130036ab001826001400366c00235e00050033fe001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q789 : Good s t789 := shift hs t789 2199024305152 0xf5500587b0010000f1c0057d7000a0013530057fa001800101300583a001700100100585e000a0020cb00349f000700184200323f0012001f8b0031ac001d0019fc0031a80003001f220031920012001a8a0031cd0009001a950031ba001200200d0031a6001800249d0031a5000d0020a60031db00190020e40031f90002002037003290001e0020360031f4000f001b2a0032020016001bbb00320400100024c60032a9000300204400321e000d0020db00324800180020480033330008001c390032ea000d0020810033b6001d0036650016ab00060033de00127c00030033ff0012fc00060036860012d800120036cf00130d0017003674001a5b00090034150015e2001b003673001a8900020032330013d100020033f50017f6000b00368c0017f400010034480013bb00030036ab001826000b00366c00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q790 : Good s t790 := shift hs t790 2199024306176 0x13530074e500030020360057d7000e00204400583a00190020db00585e00130039e30031a5001a003413003202001a00344e003204001500368c003333001a0034480032ea00010036ab0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q791 : Good s t791 := shift hs t791 2199024305152 0xdc80074e500020013950057e4001c000f1c0057d700040013530057fa001b00101300583a001600100100585e000d0020cb00349f001500184200323f000a001f8b0031ac000a001f22003192001500200d0031a600180020a60031db00050020e40031f9000200203700329000130020360031f40009001b2a0032020018001bbb00320400110024c60032a9001400204400321e00020020db003248000c0020480033330006001c390032ea000b0020810033b6000b0036650016ab00070039e30016fc0018003674001a5b001b0034150015e20013003673001a89001400341300139a001800344e00139700110033c40017b8000e0032330013d1000b0033f50017f6000b00368c0017f4001c0034480013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q792 : Good s t792 := Bundle.recover ready fiveMask_ok wiredM6R24S0 55 (by decide) t792 q686 (by decide +kernel) (by decide +kernel)
lemma q793 : Good s t793 := Bundle.recover ready fiveMask_ok wiredM6R24S1 0 (by decide) t793 q687 (by decide +kernel) (by decide +kernel)
lemma q794 : Good s t794 := shift hs t794 2199024336897 0xf810074e500030020490057d7000e001b9e00583a001900206500585e00130033ff0031a5001a00343e003202001a0036af003204001500343a003333001a0034290032ea00010036920033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q795 : Good s t795 := shift hs t795 2199024336928 0xf870074e500030020410057d7000e00201c00583a0019001b9e00585e00130033de0031a5001a00368f003202001a00343e0032040015003675003333001a00343a0032ea00010034290033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q796 : Good s t796 := shift hs t796 2199024336896 0xd720074e500080012800057d70005000f1c0057fa001c000f8700583a0009000f8100585e00120017c200323f00150019fc003192000a002471003290000f0020370031f40018002041003202000d002049003204001a0020360032a90007001b2a00321e0005001bbb003248000200201c0033330016001b9e0032ea000d0020650033b6000d00398c0016ab00180033de0012d800170033ff00130d000f00368f0017b8000900343e0013d100130036af0017f600130033c40017f4001b0032330013bb00130033f5001826001400367500235e000500343a001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q797 : Good s t797 := shift hs t797 2199024336896 0xeac00587b00100012800057d7000a000f1c0057fa0018000f8700583a0017000f8100585e000a001fc300349f00070017c200323f0012001ee80031ac001d001e790031a800030019fc0031920012001a1d0031cd0009001ac30031ba00120024150031a6001800200d0031a5000d00203d0031db001900204a0031f90002002471003290001e0020370031f4000f002041003202001600204900320400100020360032a90003001b2a00321e000d001bbb003248001800201c0033330008001b9e0032ea000d0020650033b6001d00398c0016ab000600369a00127c000300367b0012fc00060033de0012d800120033ff00130d0017003664001a5b000900340a0015e2001b003680001a89000200343e0013d100020036af0017f6000b0033c40017f400010032330013bb00030033f5001826000b00367500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q798 : Good s t798 := shift hs t798 2199024337920 0xf1c0074e500030020370057d7000e001b2a00583a0019001bbb00585e00130036690031a5001a0033fa003202001a00341000320400150033c4003333001a0032330032ea00010033f50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q799 : Good s t799 := shift hs t799 2199024336896 0xd720074e500020012a10057e4001c0012800057d70004000f1c0057fa001b000f8700583a0016000f8100585e000d001fc300349f00150017c200323f000a001ee80031ac000a0019fc00319200150024150031a6001800203d0031db000500204a0031f9000200247100329000130020370031f40009002041003202001800204900320400110020360032a90014001b2a00321e0002001bbb003248000c00201c0033330006001b9e0032ea000b0020650033b6000b00398c0016ab00070036690016fc0018003664001a5b001b00340a0015e20013003680001a8900140033fa00139a0018003410001397001100368f0017b8000e00343e0013d1000b0036af0017f6000b0033c40017f4001c0032330013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q800 : Good s t800 := Bundle.recover ready fiveMask_ok wiredM6R24S1 5 (by decide) t800 q694 (by decide +kernel) (by decide +kernel)
lemma q801 : Good s t801 := Bundle.recover ready fiveMask_ok wiredM6R24S1 10 (by decide) t801 q695 (by decide +kernel) (by decide +kernel)
lemma q802 : Good s t802 := shift hs t802 2199024369664 0x12800074e500030024710057d7000e00204100583a001900204900585e00130036600031a5001a0036ea003202001a0036c2003204001500368f003333001a00343e0032ea00010036af0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q803 : Good s t803 := Bundle.recover ready fiveMask_ok wiredM6R24S1 15 (by decide) t803 q697 (by decide +kernel) (by decide +kernel)
lemma q804 : Good s t804 := Bundle.recover ready fiveMask_ok wiredM6R24S1 20 (by decide) t804 q698 (by decide +kernel) (by decide +kernel)
lemma q805 : Good s t805 := Bundle.recover ready fiveMask_ok wiredM6R24S1 25 (by decide) t805 q699 (by decide +kernel) (by decide +kernel)
lemma q806 : Good s t806 := Bundle.recover ready fiveMask_ok wiredM6R24S1 30 (by decide) t806 q700 (by decide +kernel) (by decide +kernel)
lemma q807 : Good s t807 := shift hs t807 2199025352705 0x14390074e5000300204a0057d7000e0020ce00583a001900256500585e001300390c0031a5001a00340a003202001a00368000320400150036de003333001a00371e0032ea0001003a9d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q808 : Good s t808 := shift hs t808 2199025352736 0x13ee0074e5000300203d0057d7000e0024da00583a00190020ce00585e00130038e60031a5001a003664003202001a00340a0032040015003a11003333001a0036de0032ea000100371e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q809 : Good s t809 := shift hs t809 2199025352704 0x11370074e500080012a10057d700050013950057fa001c0013ee00583a000900143900585e0012001d6b00323f0015001f8b003192000a002415003290000f00200d0031f4001800203d003202000d00204a003204001a00249d0032a900070020a600321e00050020e400324800020024da00333300160020ce0032ea000d0025650033b6000d003dbb0016ab00180038e60012d8001700390c00130d000f0036640017b8000900340a0013d100130036800017f600130036740017f4001b0034150013bb00130036730018260014003a1100235e00050036de001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q810 : Good s t810 := shift hs t810 2199025352704 0x13a800587b00100012a10057d7000a0013950057fa00180013ee00583a001700143900585e000a0027ee00349f0007001d6b00323f0012002bb30031ac001d001ee80031a80003001f8b0031920012001f670031cd00090020340031ba00120026d50031a600180027e70031a5000d002b3e0031db0019002b660031f90002002415003290001e00200d0031f4000f00203d003202001600204a003204001000249d0032a900030020a600321e000d0020e400324800180024da00333300080020ce0032ea000d0025650033b6001d003dbb0016ab000600389b00127c00030038d10012fc00060038e60012d8001200390c00130d0017003c55001a5b0009003ab60015e2001b003c77001a89000200340a0013d100020036800017f6000b0036740017f400010034150013bb0003003673001826000b003a1100235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q811 : Good s t811 := shift hs t811 2199025353728 0x13950074e5000300200d0057d7000e0020a600583a00190020e400585e0013003a640031a5001a0033de003202001a0033ff0032040015003674003333001a0034150032ea00010036730033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q812 : Good s t812 := shift hs t812 2199025352704 0x11370074e50002001d790057e4001c0012a10057d700040013950057fa001b0013ee00583a001600143900585e000d0027ee00349f0015001d6b00323f000a002bb30031ac000a001f8b00319200150026d50031a60018002b3e0031db0005002b660031f90002002415003290001300200d0031f4000900203d003202001800204a003204001100249d0032a900140020a600321e00020020e4003248000c0024da00333300060020ce0032ea000b0025650033b6000b003dbb0016ab0007003a640016fc0018003c55001a5b001b003ab60015e20013003c77001a8900140033de00139a00180033ff00139700110036640017b8000e00340a0013d1000b0036800017f6000b0036740017f4001c0034150013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q813 : Good s t813 := Bundle.recover ready fiveMask_ok wiredM6R24S1 35 (by decide) t813 q707 (by decide +kernel) (by decide +kernel)
lemma q814 : Good s t814 := Bundle.recover ready fiveMask_ok wiredM6R24S1 40 (by decide) t814 q708 (by decide +kernel) (by decide +kernel)
lemma q815 : Good s t815 := Bundle.recover ready fiveMask_ok wiredM6R24S1 45 (by decide) t815 q709 (by decide +kernel) (by decide +kernel)
lemma q816 : Good s t816 := shift hs t816 2199025385472 0x12a10074e500030024150057d7000e00203d00583a001900204a00585e00130036650031a5001a00369a003202001a00367b0032040015003664003333001a00340a0032ea00010036800033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q817 : Good s t817 := Bundle.recover ready fiveMask_ok wiredM6R24S1 50 (by decide) t817 q711 (by decide +kernel) (by decide +kernel)
lemma q818 : Good s t818 := Bundle.recover ready fiveMask_ok wiredM6R24S1 55 (by decide) t818 q712 (by decide +kernel) (by decide +kernel)
lemma q819 : Good s t819 := Bundle.recover ready fiveMask_ok wiredM6R24S2 0 (by decide) t819 q713 (by decide +kernel) (by decide +kernel)
lemma q820 : Good s t820 := Bundle.recover ready fiveMask_ok wiredM6R24S2 5 (by decide) t820 q714 (by decide +kernel) (by decide +kernel)
lemma q821 : Good s t821 := Bundle.recover ready fiveMask_ok wiredM6R24S2 10 (by decide) t821 q715 (by decide +kernel) (by decide +kernel)
lemma q822 : Good s t822 := Bundle.recover ready fiveMask_ok wiredM6R24S2 15 (by decide) t822 p110 (by decide +kernel) (by decide +kernel)
lemma q823 : Good s t823 := shift hs t823 2199026401280 0x1d790074e500030026d50057d7000e002b3e00583a0019002b6600585e0013003f750031a5001a00389b003202001a0038d10032040015003c55003333001a003ab60032ea0001003c770033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q824 : Good s t824 := Bundle.recover ready fiveMask_ok wiredM6R24S2 20 (by decide) t824 p111 (by decide +kernel) (by decide +kernel)
lemma q825 : Good s t825 := Bundle.recover ready fiveMask_ok wiredM6R24S2 25 (by decide) t825 p112 (by decide +kernel) (by decide +kernel)
lemma q826 : Good s t826 := Bundle.recover ready fiveMask_ok wiredM6R24S2 30 (by decide) t826 p113 (by decide +kernel) (by decide +kernel)
lemma q827 : Good s t827 := Bundle.recover ready fiveMask_ok wiredM6R24S2 35 (by decide) t827 p114 (by decide +kernel) (by decide +kernel)
lemma q828 : Good s t828 := Bundle.recover ready fiveMask_ok wiredM6R24S2 40 (by decide) t828 p115 (by decide +kernel) (by decide +kernel)
lemma q829 : Good s t829 := Bundle.recover ready fiveMask_ok wiredM6R24S2 45 (by decide) t829 p116 (by decide +kernel) (by decide +kernel)
lemma q830 : Good s t830 := Bundle.recover ready fiveMask_ok wiredM6R24S2 50 (by decide) t830 p117 (by decide +kernel) (by decide +kernel)
lemma q831 : Good s t831 := Bundle.recover ready fiveMask_ok wiredM6R24S2 55 (by decide) t831 p118 (by decide +kernel) (by decide +kernel)
lemma p120 : Good s v120 := Short.verify (d:=stride) hs stream_ok v120 [(0x24799142e2d0f0f35fcec22b37b188df9ca223b01871c81d7490c1e0000000000000000000000000,group13)] (Packet.join (Packet.join (Packet.add 26 q776 (Packet.add 20 q777 (Packet.add 11 q778 (Packet.add 4 q779 (Packet.add 26 q780 (Packet.add 3 q781 (Packet.add 25 q782 (Packet.add 30 q783 (Packet.add 12 q784 (Packet.add 15 q785 (Packet.add 23 q786 (Packet.add 12 q787 (Packet.add 19 q788 (Packet.add 21 q789 (Packet.add 9 q790 (Packet.add 10 q791 (partial_zero s))))))))))))))))) (Packet.add 9 q792 (Packet.add 20 q793 (Packet.add 19 q794 (Packet.add 7 q795 (Packet.add 30 q796 (Packet.add 4 q797 (Packet.add 25 q798 (Packet.add 6 q799 (Packet.add 29 q800 (Packet.add 2 q801 (Packet.add 6 q802 (Packet.add 8 q803 (Packet.add 9 q804 (Packet.add 13 q805 (Packet.add 24 q806 (Packet.add 29 q807 (partial_zero s)))))))))))))))))) (Packet.join (Packet.add 16 q808 (Packet.add 29 q809 (Packet.add 18 q810 (Packet.add 6 q811 (Packet.add 10 q812 (Packet.add 23 q813 (Packet.add 18 q814 (Packet.add 21 q815 (Packet.add 24 q816 (Packet.add 29 q817 (Packet.add 29 q818 (Packet.add 18 q819 (Packet.add 27 q820 (Packet.add 11 q821 (Packet.add 1 q822 (Packet.add 6 q823 (partial_zero s))))))))))))))))) (Packet.add 20 q824 (Packet.add 2 q825 (Packet.add 9 q826 (Packet.add 24 q827 (Packet.add 2 q828 (Packet.add 13 q829 (Packet.add 1 q830 (Packet.add 26 q831 (partial_zero s))))))))))) (by decide +kernel)
lemma q832 : Good s t832 := Bundle.recover ready fiveMask_ok wiredM6R21S0 15 (by decide) t832 p114 (by decide +kernel) (by decide +kernel)
lemma q833 : Good s t833 := Bundle.recover ready fiveMask_ok wiredM6R24S3 0 (by decide) t833 p103 (by decide +kernel) (by decide +kernel)
lemma q834 : Good s t834 := Bundle.recover ready fiveMask_ok wiredM6R21S0 20 (by decide) t834 p115 (by decide +kernel) (by decide +kernel)
lemma q835 : Good s t835 := shift hs t835 2199023258624 0x17fd0074e500030025030057d7000e0025a300583a001900258c00585e00130039eb0031a5001a003768003202001a0037500032040015003ade003333001a0037870032ea0001003ac90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q836 : Good s t836 := Bundle.recover ready fiveMask_ok wiredM6R24S3 5 (by decide) t836 q672 (by decide +kernel) (by decide +kernel)
lemma p121 : Good s v121 := Short.verify (d:=stride) hs stream_ok v121 [(0xb929a6346edc77470d3b6e0fae166d7c5b5f6f7350ddbc1c00618180000000000000000000000000,group13)] (Packet.join (Packet.join (Packet.add 30 q832 (Packet.add 1 q833 (Packet.add 29 q834 (Packet.add 30 q835 (Packet.add 18 q776 (Packet.add 8 q777 (Packet.add 27 q778 (Packet.add 11 q836 (Packet.add 4 q779 (Packet.add 2 q780 (Packet.add 9 q781 (Packet.add 16 q782 (Packet.add 17 q784 (Packet.add 3 q785 (Packet.add 11 q786 (Packet.add 15 q787 (partial_zero s))))))))))))))))) (Packet.add 20 q788 (Packet.add 10 q789 (Packet.add 23 q790 (Packet.add 13 q791 (Packet.add 26 q792 (Packet.add 5 q793 (Packet.add 26 q794 (Packet.add 26 q795 (Packet.add 30 q796 (Packet.add 25 q797 (Packet.add 14 q798 (Packet.add 5 q799 (Packet.add 3 q800 (Packet.add 15 q801 (Packet.add 22 q802 (Packet.add 17 q803 (partial_zero s)))))))))))))))))) (Packet.join (Packet.add 1 q804 (Packet.add 28 q805 (Packet.add 1 q806 (Packet.add 18 q807 (Packet.add 13 q808 (Packet.add 12 q809 (Packet.add 11 q810 (Packet.add 8 q811 (Packet.add 15 q812 (Packet.add 26 q813 (Packet.add 27 q814 (Packet.add 4 q815 (Packet.add 26 q816 (Packet.add 18 q817 (Packet.add 21 q818 (Packet.add 10 q819 (partial_zero s))))))))))))))))) (Packet.add 5 q820 (Packet.add 26 q821 (Packet.add 25 q822 (Packet.add 30 q823 (Packet.add 4 q824 (Packet.add 30 q825 (Packet.add 7 q826 (Packet.add 23 q827 (Packet.add 8 q828 (Packet.add 17 q829 (Packet.add 20 q830 (Packet.add 10 q831 (Packet.add 28 p120 (partial_zero s)))))))))))))))) (by decide +kernel)
lemma q837 : Good s t837 := Bundle.recover ready fiveMask_ok wiredM6R21S0 25 (by decide) t837 p113 (by decide +kernel) (by decide +kernel)
def cells14 : List ℕ := [rawCell896, rawCell897, rawCell898, rawCell899, rawCell900, rawCell901, rawCell902, rawCell903, rawCell904, rawCell905, rawCell906, rawCell907, rawCell908, rawCell909, rawCell910, rawCell911, rawCell912, rawCell913, rawCell914, rawCell915, rawCell916, rawCell917, rawCell918, rawCell919, rawCell920, rawCell921, rawCell922, rawCell923, rawCell924, rawCell925, rawCell926, rawCell927, rawCell928, rawCell929, rawCell930, rawCell931, rawCell932, rawCell933, rawCell934, rawCell935, rawCell936, rawCell937, rawCell938, rawCell939, rawCell940, rawCell941, rawCell942, rawCell943, rawCell944, rawCell945, rawCell946, rawCell947, rawCell948, rawCell949, rawCell950, rawCell951, rawCell952, rawCell953, rawCell954, rawCell955, rawCell956, rawCell957, rawCell958, rawCell959]
def group14 : Short.Bucket s stream stride := ⟨cells14,by decide +kernel,directPush (x:=rawCell896) (by decide +kernel) q776 (directPush (x:=rawCell897) (by decide +kernel) q777 (directPush (x:=rawCell898) (by decide +kernel) q778 (directPush (x:=rawCell899) (by decide +kernel) q779 (directPush (x:=rawCell900) (by decide +kernel) q780 (directPush (x:=rawCell901) (by decide +kernel) q781 (directPush (x:=rawCell902) (by decide +kernel) q782 (directPush (x:=rawCell903) (by decide +kernel) q783 (directPush (x:=rawCell904) (by decide +kernel) q784 (directPush (x:=rawCell905) (by decide +kernel) q785 (directPush (x:=rawCell906) (by decide +kernel) q786 (directPush (x:=rawCell907) (by decide +kernel) q787 (directPush (x:=rawCell908) (by decide +kernel) q788 (directPush (x:=rawCell909) (by decide +kernel) q789 (directPush (x:=rawCell910) (by decide +kernel) q790 (directPush (x:=rawCell911) (by decide +kernel) q791 (directPush (x:=rawCell912) (by decide +kernel) q792 (directPush (x:=rawCell913) (by decide +kernel) q793 (directPush (x:=rawCell914) (by decide +kernel) q794 (directPush (x:=rawCell915) (by decide +kernel) q795 (directPush (x:=rawCell916) (by decide +kernel) q796 (directPush (x:=rawCell917) (by decide +kernel) q797 (directPush (x:=rawCell918) (by decide +kernel) q798 (directPush (x:=rawCell919) (by decide +kernel) q799 (directPush (x:=rawCell920) (by decide +kernel) q800 (directPush (x:=rawCell921) (by decide +kernel) q801 (directPush (x:=rawCell922) (by decide +kernel) q802 (directPush (x:=rawCell923) (by decide +kernel) q803 (directPush (x:=rawCell924) (by decide +kernel) q804 (directPush (x:=rawCell925) (by decide +kernel) q805 (directPush (x:=rawCell926) (by decide +kernel) q806 (directPush (x:=rawCell927) (by decide +kernel) q807 (directPush (x:=rawCell928) (by decide +kernel) q808 (directPush (x:=rawCell929) (by decide +kernel) q809 (directPush (x:=rawCell930) (by decide +kernel) q810 (directPush (x:=rawCell931) (by decide +kernel) q811 (directPush (x:=rawCell932) (by decide +kernel) q812 (directPush (x:=rawCell933) (by decide +kernel) q813 (directPush (x:=rawCell934) (by decide +kernel) q814 (directPush (x:=rawCell935) (by decide +kernel) q815 (directPush (x:=rawCell936) (by decide +kernel) q816 (directPush (x:=rawCell937) (by decide +kernel) q817 (directPush (x:=rawCell938) (by decide +kernel) q818 (directPush (x:=rawCell939) (by decide +kernel) q819 (directPush (x:=rawCell940) (by decide +kernel) q820 (directPush (x:=rawCell941) (by decide +kernel) q821 (directPush (x:=rawCell942) (by decide +kernel) q822 (directPush (x:=rawCell943) (by decide +kernel) q823 (directPush (x:=rawCell944) (by decide +kernel) q824 (directPush (x:=rawCell945) (by decide +kernel) q825 (directPush (x:=rawCell946) (by decide +kernel) q826 (directPush (x:=rawCell947) (by decide +kernel) q827 (directPush (x:=rawCell948) (by decide +kernel) q828 (directPush (x:=rawCell949) (by decide +kernel) q829 (directPush (x:=rawCell950) (by decide +kernel) q830 (directPush (x:=rawCell951) (by decide +kernel) q831 (directPush (x:=rawCell952) (by decide +kernel) p120 (directPush (x:=rawCell953) (by decide +kernel) q832 (directPush (x:=rawCell954) (by decide +kernel) q833 (directPush (x:=rawCell955) (by decide +kernel) q834 (directPush (x:=rawCell956) (by decide +kernel) q835 (directPush (x:=rawCell957) (by decide +kernel) q836 (directPush (x:=rawCell958) (by decide +kernel) p121 (directPush (x:=rawCell959) (by decide +kernel) q837 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q838 : Good s t838 := Bundle.recover ready fiveMask_ok wiredM6R24S3 10 (by decide) t838 p102 (by decide +kernel) (by decide +kernel)
lemma q839 : Good s t839 := shift hs t839 34359740417 0x127d0074e500030016a20057d7000e00173d00583a0019001b8300585e0013002ad50031a5001a002751003202001a002b270032040015002b39003333001a002b2f0032ea0001002e360033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q840 : Good s t840 := Bundle.recover ready fiveMask_ok wiredM6R21S0 30 (by decide) t840 p53 (by decide +kernel) (by decide +kernel)
lemma q841 : Good s t841 := Bundle.recover ready fiveMask_ok wiredM6R21S0 35 (by decide) t841 p54 (by decide +kernel) (by decide +kernel)
lemma p122 : Good s v122 := Short.verify (d:=stride) hs stream_ok v122 [(0x1cbeb07053de4c5b5d9509000000000000000000000000000000000000000000000,group9), (0x9ab3e8b642255337d8bb1f546a64d5e482435f04075ed418092e00b0000000000000000000000000,group13), (0x8b768600d7aaaa2044f99c4bcb8bbbe48c1bbefa425d10ee602c675d1f23817590727d3f270c8896,group14)] (Packet.add 14 q838 (Packet.add 10 q839 (Packet.add 24 q840 (Packet.add 27 q841 (partial_zero s))))) (by decide +kernel)
lemma q842 : Good s t842 := Bundle.recover ready fiveMask_ok wiredM6R21S0 40 (by decide) t842 p112 (by decide +kernel) (by decide +kernel)
lemma q843 : Good s t843 := Bundle.recover ready fiveMask_ok wiredM6R24S3 15 (by decide) t843 p101 (by decide +kernel) (by decide +kernel)
lemma q844 : Good s t844 := Bundle.recover ready fiveMask_ok wiredM6R21S0 45 (by decide) t844 p55 (by decide +kernel) (by decide +kernel)
lemma q845 : Good s t845 := Bundle.recover ready fiveMask_ok wiredM6R21S0 50 (by decide) t845 p56 (by decide +kernel) (by decide +kernel)
lemma p123 : Good s v123 := Short.verify (d:=stride) hs stream_ok v123 [(0x557115562a097b0ec9157681580c71919c4000000000000000000000000000000000000000000000,group9), (0x6,group10), (0x70908ddd4e421f675ad1aa50d74b2bf54642a1d02702544c166c4080000000000000000000000000,group13), (0xa5e4f50030bc1f5c3d0797b68e10233a55d558d8b9350d9801c55a9a067ab2ba39a683396b0a6b63,group14)] (Packet.add 12 q842 (Packet.add 19 q843 (Packet.add 20 q839 (Packet.add 4 q840 (Packet.add 20 q841 (Packet.add 22 p122 (Packet.add 29 q844 (Packet.add 14 q845 (partial_zero s))))))))) (by decide +kernel)
lemma q846 : Good s t846 := Bundle.recover ready fiveMask_ok wiredM6R21S0 55 (by decide) t846 p111 (by decide +kernel) (by decide +kernel)
lemma q847 : Good s t847 := Bundle.recover ready fiveMask_ok wiredM6R24S3 20 (by decide) t847 p100 (by decide +kernel) (by decide +kernel)
lemma q848 : Good s t848 := Bundle.recover ready fiveMask_ok wiredM6R21S1 0 (by decide) t848 p57 (by decide +kernel) (by decide +kernel)
lemma p124 : Good s v124 := Short.verify (d:=stride) hs stream_ok v124 [(0xc079310dae2b070197daa5bc18d80292b3000000000000000000000000000000000000000000000,group9), (0x742f082f0a4,group10), (0xcde6dcb1843ce832959e12a45369fcc2399e635074d3221412ab4130000000000000000000000000,group13), (0x12ba3b02728d20b5f7862b04f17bb7876da5a6c1a92d04d499254998e72da7a7dba05b6bc85c9ef1,group14)] (Packet.add 26 q846 (Packet.add 5 q847 (Packet.add 8 q842 (Packet.add 17 q839 (Packet.add 25 q840 (Packet.add 30 q841 (Packet.add 11 p122 (Packet.add 4 q844 (Packet.add 19 q845 (Packet.add 27 p123 (Packet.add 15 q848 (partial_zero s)))))))))))) (by decide +kernel)
lemma q849 : Good s t849 := Bundle.recover ready fiveMask_ok wiredM6R21S1 5 (by decide) t849 p110 (by decide +kernel) (by decide +kernel)
lemma q850 : Good s t850 := Bundle.recover ready fiveMask_ok wiredM6R24S3 25 (by decide) t850 p99 (by decide +kernel) (by decide +kernel)
lemma q851 : Good s t851 := shift hs t851 1133874511872 0x12690074e50003001f740057d7000e00202500583a00190020e900585e00130039db0031a5001a0034c2003202001a0034ef00320400150037e9003333001a00358a0032ea000100384f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q852 : Good s t852 := Bundle.recover ready fiveMask_ok wiredM6R21S1 10 (by decide) t852 p58 (by decide +kernel) (by decide +kernel)
lemma p125 : Good s v125 := Short.verify (d:=stride) hs stream_ok v125 [(0xb8b9c6525e51b6fc83dc7e8ac0ec59732cd000000000000000000000000000000000000000000000,group9), (0xb7526fa9e48944b7,group10), (0xa82c2388f8df014bc981e24128b4de4bd8e1b246268935e812640060000000000000000000000000,group13), (0x2ea5018337c4fced7a38479be2c8ef6b5e63c2f66074af2b5d529d28825900e004e69cb6ee12df78,group14)] (Packet.add 28 q849 (Packet.add 3 q850 (Packet.add 17 q851 (Packet.add 15 q846 (Packet.add 12 q842 (Packet.add 13 q839 (Packet.add 5 q840 (Packet.add 23 q841 (Packet.add 4 p122 (Packet.add 8 q845 (Packet.add 10 p123 (Packet.add 16 q848 (Packet.add 25 p124 (Packet.add 12 q852 (partial_zero s))))))))))))))) (by decide +kernel)
lemma q853 : Good s t853 := Quick.move hs ready readyGate18 t853 p118 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q854 : Good s t854 := Bundle.recover ready fiveMask_ok wiredM6R24S3 30 (by decide) t854 p95 (by decide +kernel) (by decide +kernel)
lemma q855 : Good s t855 := Bundle.recover ready fiveMask_ok wiredM6R24S3 35 (by decide) t855 p96 (by decide +kernel) (by decide +kernel)
lemma q856 : Good s t856 := Bundle.recover ready fiveMask_ok wiredM6R24S3 40 (by decide) t856 p98 (by decide +kernel) (by decide +kernel)
lemma q857 : Good s t857 := shift hs t857 1133871366147 0x12fe0074e500030020400057d7000e0021c000583a001900259c00585e00130035150031a5001a003581003202001a003845003204001500393e003333001a0039080032ea0001003cc30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q858 : Good s t858 := shift hs t858 1133871366178 0x101b0074e50003001bfb0057d7000e00218200583a00190021c000585e00130032db0031a5001a00357b003202001a003581003204001500394c003333001a00393e0032ea00010039080033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q859 : Good s t859 := shift hs t859 1133871366209 0xfd60074e50003001bf90057d7000e00217c00583a001900218200585e00130032cc0031a5001a003596003202001a00357b003204001500391b003333001a00394c0032ea000100393e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
