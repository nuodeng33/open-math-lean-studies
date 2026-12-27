module
public import FirstSliceBulk019M00014
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
def rawCell2205 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xf00010000000000000000000000000000000,34)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v250 : ℕ := Short.expand stream stride rawCell2205
def rawCell2206 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 710)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1955 : ℕ := Short.expand stream stride rawCell2206
def rawCell2207 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x46b0669408d1aebf48ec07c0666aac828b1661961b6ba8b44ed92b3b5a25c033000000000000000,1), (0xa00040,2), (0x5c17d82808b8090164000013a8037f000046ebb961e8c9f33b235206c0000000000000000000000,3), (0xd0727618ce81803d52e041e0001600240000000002c007b40182200000e003c0014000000092c1a,4), (0x6a3a154d18ed3636dd715b97388bb55f96719253d76b938dbaf31e159005c00080826eb2d8c0182a,5), (0x42c60df4a000800d00004ec00000baa80b8193b3b21361f2ea0aaad6e49d0eebcea516a3183ce872,6), (0x5b9311f2896b516aca6038dbb0d4002831b8aeb26bc945dbafb0800d901404fa0bf811111f4e56ab,7), (0xe8c030eb97741f0f32682f5a3735409013a701128a3480f391a9cb289c94343d7050c5b475964e36,8), (0x2e0c0b3c00902891d25605512a740a000c00012000016,9), (0xd000000000000000000000000000000000000000000000000000000000000000000000,10), (0x38188cca800290ddcba0583a0002a0010160000000000,11), (0x638c36f937012220280d07649f593894a2ea5ec5247c43ec1474c060000000000000000300080000,13), (0xe6dcc28341f53a4b08014f258546f663c94d0f0f553432cd8104180d5a0a2467e603dd002d7523d8,14), (0x1a5d78a49549083bcbc3215dab4a0f8812e612da64e6a68e90944c04800a0780006400001e000000,15), (0x22870230a074dd68341702af824d5e790d2d757ccb423b5356c1a18e9bed0c716b9cd19718684c7,16), (0x25918b1f740f0fa063d593aa7974b8626fe05ef943a24e025c41f26019665805d01b8146dcd83a7,17), (0x78c13782b701400a72c08597912008443853010521ed70742173a953096aeb3de293ae0595ca751a,18), (0xb1803304fcddc14b004b068035000b06b8c1e80098010051000280fe82a307380aa2db0474c022a0,19), (0x4eb6305b00f64100280088240c8123af2fd321e8815b9d16d27e4b83d480841cb195e16083b996e0,20), (0xc200806c80081490441b783246d0c08e818056a01bc0e03980181605f8025ca3ded90005c14301e8,21), (0x1800326c004fc00120904aa0a81bd00160ab81e00840,22), (0xd8000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0xe00e03034cd032018800000000000000000000000000000000000000036000120010000000000000,24), (0x93c8d24dc9000000000000000003000001176800000c5,25), (0x35f30f73cd3acdebe8bc90b4ea6df5e023a1be880280000000000000000000000000000000000000,27), (0x65f7d65444b00000000a0400002ca004c004000798a1559400044007000002d60000a28077d5f344,28), (0x2a51342ee0ee24127b96dbc24bdaeaa662f2b552645ad36906724c95948ad160,29), (0x4f3b38ca0d91f773050992ef03902c1f209f533450d45908ca800000000000000000000000000000,31), (0x6f80003920000000481d02a40a1770e11e37d67492ee5646e075f40ef665b414e7f3bc74652,32), (0xf00002612252f01000000000007400059c000180003750001aa000049ce6c80000000000000,33), (0x5800081200200002800003d4380000340000a11,34)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v251 : ℕ := Short.expand stream stride rawCell2207
def rawCell2208 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 703)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1956 : ℕ := Short.expand stream stride rawCell2208
def rawCell2209 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 690)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1957 : ℕ := Short.expand stream stride rawCell2209
def rawCell2210 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x217c26e80615c41e0b90344d72f5d86c6fb96553982110000000000000000000000000000000000,1), (0x200180,2), (0x6c026016082005063c803c0fa039d28000f1d2ea5e5d844572cdc2a700001800000000000000000,3), (0x354a4d6064801c0a68d8001e0001c005400000000012007b80c81c000017001e00380000200a5418,4), (0x7f1b6285253067e41c737688079637551cc5b8d443af6497b9f31e1d7003f0014656265725a064d8,5), (0xec3c012a8002c0098000c2c00002bca8255b8b8124274b00695ca35ce11072aa684f94ef383a0cbd,6), (0xedba7138e9a1b55ae74ff49d8b0400b1eef78d8cd546f805d30a0008c81505a20f041d7803cb58c4,7), (0x6941b00c529faddb32ac198e6ae9a75af6f6ef6273dd178048207b5304b7dee6df488a62adc9f295,8), (0x35340e4000b03b1dac3103fd8d2c0a002c0048a000012,9), (0x6800000000000000000000000000000000000000000000000000000000000000000000,10), (0x183d9677c07c2031d240883a000020022e90000000000,11), (0x4626f2985d1136a0430c97180300d41cdfd6ee191071a090045e8050000000000000000380090000,13), (0x5f04438024e14c4eaf363ba5a5e5326332181e13df23be77a2f0ab2dec9e4575db3a987d6e7301c2,14), (0x59070eddac21add43240ce3772f329e76c32a83389dd46d1a08b2c0f00040180005c00002a000000,15), (0x4ab205e350048e781f1483976d72a6f33501924c940cef4be7b94194ab38a49a40fdd10e1ca5476,16), (0xa29a198b905e4f8f31624ab15af161702d19b0c73be455089a4eb1598174d64112024e13194303a5,17), (0xda81ed02ea03f00c4aa04f8b97c81ac2e26e9c37d9c90558650963c7f6c5e430b58430b139ca6bb5,18), (0x1080ae4bbb19c0a502d40781c4800c010cb2e8005800202ce00541aa007d015a062ec70016a05900,19), (0x24a01a01905e80c808090116f096c9e4bacf78e502062826113272526236ba287eea24a420,20), (0x2540904f80200bc0601d60367abc2000c0304f40a9c1407b00281e00c8001dd7a16b200001588260,21), (0xdb8002ec000010007acc06a607039706d20cf80103dc0,22), (0x28000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0x481404800a301e0a2c0000000000000000000000000000000000000002c000360040000000000000,24), (0x59168e92d0000000000000000003a000010a6400000a9,25), (0x59a93c2b1d93d7836c8a13b6580d975035bab2190200000000000000000000000000000000000000,27), (0x10060000720005000b800b019a0cc4000600008000001e00016e99c717ab7c,28), (0x1d3d8c9e20d13daf9e9b5eb4b0c01dc32f9084fdf34d2c63cba5399da17a7000,29), (0x568d41312bdb94374c48e072ee4952429bca328135c5ea95f2080000000000000000000000000000,31), (0x4dc0004000000000240f0184000000000000000000000000005692074524f4cd762a2a2aa40,32), (0x90000081395381a400000000000500002de0000400024a0000148000db5d2e00000000000000,33), (0x193400006b0000540001560003a838000064000570c,34)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v252 : ℕ := Short.expand stream stride rawCell2210
def rawCell2211 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2210)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1958 : ℕ := Short.expand stream stride rawCell2211
def rawCell2212 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x50000002a000000000000000000000000000000000000,34)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v253 : ℕ := Short.expand stream stride rawCell2212
def rawCell2213 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 718)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1959 : ℕ := Short.expand stream stride rawCell2213
def rawCell2214 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xd8639a606a61b88bc2785f470d4fe32f7dbe7ea33107df5ab83816d2b6ac660a3c7ce540000000,1), (0x200360,2), (0xc10c00a0bac0b00ba500009f013e8800039513b233a6c0ec86cf13140003c00000000000000000,3), (0xd63b4e2700f01c07e04c06d600000001000000000036006580681800000c002c005800001a0c200d,4), (0xb571b680cc52833ab85b1ac669865ed8d1962432b0f80344d6b169174c14a8010109d139cc904c1c,5), (0x8e080ecdc00780010400a9000002cde8259669318c11224561707a0f4f6fc8afb6f4322ac6526127,6), (0x25d95e0baad99876429468a18d7000d7475558b61babdedd430ac00c641603560a880da950da4379,7), (0x4ec05a15baab2fc22d05cf284eaae04c735570592d72eb1c8deaeb3c06fa5549ef3a6ef02133a21a,8), (0x78140b340000122de8eb05f4d2400f003c0019a000004,9), (0x5000000000000000000000000000000000000000000000000000000000000000000000,10), (0x2b7e2ad6003ca3b9c000220003c0073d00000000000,11), (0x943a319c2f5e1eb32f371f3a22f6a15ead7d100c8a8ade081c180100000000000000000040070000,13), (0x64b65300c0abc15ab4b1e38079268739d012a5e8d733186294b4a29eeb0f887cc5a2f961f3df5755,14), (0x549ed8944a818719621c47361207c345417bd4437d22b2d4bd8f4c0a80060580000400002a000000,15), (0xc6a01e0f019418034dd0165186ae361b26be6bf14c1865fb5eafb535b2f3ceb5c00a0221cf5731,16), (0x704812f2fb5c5c8118b4737c599edd75f715c0955a833a6c18b7ba73011b59011a80e615d1cd0197,17), (0xc008e005701060cf600aa8b02ac09695891a13da78a8e6dde79aea466fc98e1104988953710867b,18), (0x80c0a980843bc15e838701c16c00180762ed040070017074e006c122035207840ad9de0502002080,19), (0x160057a03e41103420a81e0a83a3ea6e2f7878be9c7d01a46c1efc294662099c5d29bb719e80e0,20), (0xf381800c60e82dc040103802fa73a092811002c0910080234080080bac10bdf15262a000012e807a,21), (0xe680094a0000380023da03fc0180f905fc0c301301640,22), (0xe0000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0x100c048000980606b000000000000000000000000000000000000000022000200030000000000000,24), (0xb9362de699000000000000000000e00000f5f800001ec,25), (0x35f30f73cd3acdebe8bc90b4ea6df5e023a1be880280000000000000000000000000000000000000,27), (0xd02e68d7092834a6841b05c0006dc00500038000be24d2040004c007000004d60002a28077d5f344,28), (0x6d6149563ce4cb855032a18d3d61b9c60e660c463593330a59ae74d3ba675cf2,29), (0xf4150f2c1c1a1fdf448aa8a05c61bc95dedd8e51a01fd906eb600000000000000000000000000000,31), (0xc00005a49c711301365070a06ac8f1ee150021be00d1600006840027665b402f7f3bc74dfb,32), (0x11e8000d28aa93578000000000004400030a00016000126000145800078efaf00e00000000000,33), (0x38003003f0000de40004c0006560000dc880000080003126,34)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v254 : ℕ := Short.expand stream stride rawCell2214
def rawCell2215 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2214)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1960 : ℕ := Short.expand stream stride rawCell2215
def rawCell2216 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xb8008000000000000000000000000000000000000000000000,34)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v255 : ℕ := Short.expand stream stride rawCell2216
def rawCell2217 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 701)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1961 : ℕ := Short.expand stream stride rawCell2217
def rawCell2218 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 696)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1962 : ℕ := Short.expand stream stride rawCell2218
def rawCell2219 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x102c72a60f3441c5cdae4b2dd8ba231611404130ecd870000000000000000000000000000000000,1), (0x800240,2), (0x5c1e70220948040522a040066016a800007c16341250e3dc9ba01af280005400000000000000000,3), (0xa4229d75ba1012075f5600d40002c000c0000000002e001a60b01400001e0038006c00002a048000,4), (0xdc9d2195b4ace175f4e3a5f96d1b78b02e14a9d098327a6a4262cd38c4197001e7649715b500686a,5), (0x6cc601182005000900000dc00001b5882ebf69b513a89b71538f3291a4f453170b458c1cf60d1ee4,6), (0x7edafb656e9045aad7b30ac665a400f06a42ca762c04aaafd798c0069c01060e033009820a975c14,7), (0xa5c1db0ce2309475b4a2cb80ec219aae03420270936a354a01e9f6b505e55c35cad07e383a5c5625,8), (0xdf3603d800301508c62801ecc50c06002200456000003,9), (0xd000000000000000000000000000000000000000000000000000000000000000000000,10), (0x203c8d5e0d3b688383c0500a00000007a670000000000,11), (0x7340ed48e0e3a1af1021a8ef7420c347bad5e8bbe3174424078b80900000000000000006000c0000,13), (0x39969382dce0ce64179b41b8d9d4b0907a6ca4736df025d4e2802a56949b8086d1d302a536d301e5,14), (0x1312cd63451c6b46aaed70048288b81957ce8c85136f2235ab08fa0400180540005400003c000000,15), (0x5a700561305da3c01e2d8309a61b4de35436b43ed76b0a74e36b6a64fc124ed2e2b01bd9039a65d,16), (0xd53975daacc5144118b69bbc38d6a399cac244ac6e37abe99442081700652541ec81979f1bb5031d,17), (0x13812c000c067a01d100dafa728c025095942809d6de481a42122e36c41ec890b6855aade3eaada8,18), (0x3601235b367e8191808806c149000303a0f570004801702f4001803700d60250048c400316606500,19), (0x61403240401440d80e0b026c9d78840937b471db65b8bafc37643640af97f8b8ec2b01a0c0,20), (0xf781700720c029e05c0b2802f189805dc08024004241e03c00182c0a701869c0921ba00000bb0280,21), (0xae80051ca0067a0054b90486030255066e0a9404027c0,22), (0xf0000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0x68360300b1182804d80000000000000000000000000000000000000001a0002a0060000000000000,24), (0x6f85b5a5fa000000000000000000200001cb9800003d6,25), (0x14bba57959bb84a94d9e32e6f8a4a7f02130962d0600000000000000000000000000000000000000,27), (0x30640001c2004400d00005029bae4000740070000005c00022bd553477a76,28), (0x78ec32ce38c8797b83a3030bd24039c59896d0a8dea62de9143477136f6d9400,29), (0xa1bdea830eea6dc73e94e09dbbd32b55685b02e145e6761032a00000000000000000000000000000,31), (0x9d400028000000000c1a014000000000000000000000000000c5d806536ce6a272fa9e7f994,32), (0xb5000009e4c21361000000000005c0002240003800029c00019e000003f3ba80000000000000,33), (0x2e8002800006c0680007e8000400004cc0003ccc00000500001bc1,34)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v256 : ℕ := Short.expand stream stride rawCell2219
def rawCell2220 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2219)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1963 : ℕ := Short.expand stream stride rawCell2220
def rawCell2221 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xb0001400000000000000000000000000000000000000000000000000,34)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v257 : ℕ := Short.expand stream stride rawCell2221
def rawCell2222 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 710)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1964 : ℕ := Short.expand stream stride rawCell2222
def rawCell2223 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x59e2517609db40cc1d4d111b0dce8e56f4b19129434a1296e1e25636470637a06246aa200000000,1), (0x700200,2), (0x6005282c02d4030155b0481c10216e00001994938934a47d5ea76d5c80002c00000000000000000,3), (0x88afab280d202806d0c7014e0002800400000000002e002140980000000c002e006c00000e042c1e,4), (0xb0ca920adce643bb710bd45336f61179a2f59d95ea69cbe6bd53626bac0170013c02094bb170225b,5), (0x109e0f5620078009c40092800001b898347d2f8314e8640cd4aa6a2b553e82afab279b7728cb31e9,6), (0xeca7095567700631d37a83a7be0c004d6b504231622f4af795814000d81300160d700c9c1e5e2ede,7), (0x1d4058d00c18334644422573b23ada2e10bc3a051a5f74ecae7459176e0861e8b0345ae8dacc69d8,8), (0xe01e0bf8001808cf22f00509070801000e006f8000016,9), (0x2000000000000000000000000000000000000000000000000000000000000000000000,10), (0x283386ecca2dcd72f480b0180000e001dbc0000000000,11), (0x2ce600819833868b6a10b484e1c6d86ca2a982ec2b9ee6c0096ec020000000000000000100078000,13), (0x81b98782ac4086be11b7360bab5ce3188cd5568ff56ef7979aa60b239825185fa4db9b0d24dbbed8,14), (0x218acec6589a2072d704590c8726c7024c049a437f5a75ce93b92409000f04400078000036000000,15), (0x7135062e403ad6502ef000e3619c1dbd6547666cc15e31cabf3fcae04ca7ed2d4aa22c9065eaa49,16), (0x7ab0e5a9a47ad6f08abae046a015d2296fa70030e30043c8e55d067b808b7f805b01d2b708e80383,17), (0x18807a001e02060ddfc0d4ede4bc121493a1599c38633573a4f1f5353f9a23afe4292b2d852a4844,18), (0x5d4046c8d7bc410d018b000185001407331180009000103e0003807402bb074e07a8550366d07b40,19), (0x30007ae0ba805074001004040204a647c0ee125637b2bcf368844f1c311640807770f16c4c5880,20), (0xb580e026004032d04c06e81245a8406340a008005480d02c8000180c8414bd5de9cf60000063033a,21), (0x1040049ac00202000dba05620381f7028a08f01401c80,22), (0xb8000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0xb00a04805538300c900000000000000000000000000000000000000000c0000c0044000000000000,24), (0x54bad3870300000000000000000040000097cc0000020,25), (0x3871d2308a1c8e40d16cade866c04960334989be0580000000000000000000000000000000000000,27), (0xecc6fae15d282299180505400015e003c00f0008542a806c00018001000004640001d7eee089328f,28), (0xdb97c8ad080f4ebad24379543dd2b85cf3ce611cc75ec4c60f628bd3af8389b,29), (0xee9707f71d67b6ed69a500bc67751020e95eddd989e0ec9c07e00000000000000000000000000000,31), (0xae8000507a3dfda0601604520264a15694204abda8228e4c0075aa0da22b2f75b1310c365ed,32), (0x13700004293326b2900000000000340005a00003800026d0000858000f773ce83200000000000,33), (0x18006032005c00056008800070800038000286000082d000004c00030fd,34)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v258 : ℕ := Short.expand stream stride rawCell2223
def rawCell2224 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2223)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1965 : ℕ := Short.expand stream stride rawCell2224
def rawCell2225 : ℕ := by
  run_tac
    let w := short (thin 10 0x217a51968a0e31f4326f084dba5ad1a035a37d6aaeccd68f1da0bb8341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1966 : ℕ := Short.expand stream stride rawCell2225
def rawCell2226 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x32b002800000000000000000000000000000000000000000000000000000000,34)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v259 : ℕ := Short.expand stream stride rawCell2226
def rawCell2227 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 718)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1967 : ℕ := Short.expand stream stride rawCell2227
def rawCell2228 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d7a5186394e1562b22aa54ea7d0d3a3a1a70e42a0b9ae9e7900808ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1968 : ℕ := Short.expand stream stride rawCell2228
def rawCell2229 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x49f9cf2e019b37ebececefb70b7c0bdc1b00ba8aef71de8dd5be230df51d6642890a92158000000,1), (0x11000c0,2), (0x2815f00c09ac090752c06012b807568000c96d2e28498570fb61d7dec0006400000000000000000,3), (0x4f46fbcc87500e00b4c105320002000280000000000e0039c0882c0000120002002c00002c03bc15,4), (0x9ada2df40a4ca534ad7244039b69a1cf1581a17853d64b82d8976f43dc14c801b228312f364050ad,5), (0xed960f3bc005c00c14205940000020b003d327ae16009ae7738c4ee3e4a4995be6b8e8b29ab66f10,6), (0x5af6972250a9ef0e8341c4d8254400af9b299b2a9eebbf11f554c00f641c043809980993a1de6573,7), (0xd7006d43461a6178663177afa893adcf28e771981d7ae8ed4ef79d976f9ec3c2f9c1af93138c4c81,8), (0xb2040a2400c825c84c6d005637d0140038003a6000009,9), (0x5800000000000000000000000000000000000000000000000000000000000000000000,10), (0x502da2221302995ec4c0403a000060061f20000000000,11), (0x876a6a4c166900d8276eb3450c3f8e655f52dc46a4695998142480a0000000000000000340008000,13), (0x11cb3503533c0c7d624cf2826c1e6c63e96b66c17904c72b9281c8ae3ef86ec18758f90ece61c2f2,14), (0xf576ddf4ac0cd3cba751bd54734df2d368525c2f7cf226d849f09c0a80160780004c000004000000,15), (0x7773011020348bd02ea683005042246750ace7249d214d623889d8518c073f62343abd889839871,16), (0xad1f363f5756bd659862121fea28334ebd62eb2b6facecae183c8d0c01a2b4c1be81d99750f78311,17), (0xbbc00a001a0016006dc007b763ec0080af4a166b82453e39f47d0c8a64aa9c42bd2e768b0f16dc7d,18), (0x3c81ee278319811303670701a78010045ee8d8000801d01b8002c13c816c02d0025a560467b004c0,19), (0x31d98002400540005280d0360f000df61ccaee779d06783dfbd483e7a02835b43d0afe4977cce840,20), (0x680c001a038019070008001922ec0ebc1c04dc00081300060880000240818178cd5c000000f001d,21), (0x49c00c8900002e0000fd06560101c6034e08dc1c02100,22), (0x60000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0xa0340a81da9810051000000000000000000000000000000000000000004000180064000000000000,24), (0x77399124d9000000000000000000e000007db000002a0,25), (0x8f5c4b9eebcea37ed927a42d32fb6d38196c6ca20480000000000000000000000000000000000000,27), (0xbb038843b8ae60703d6a050000152003c0050018183db74c00024004800002f40003b0223cfd1ec1,28), (0x618f14efcf4c722544d347943b42f726180d055932ae91cf479171a4cbdc0e02,29), (0x4d79eded2bd73c04195a3117b8c87cbbf820ef9de6ab47ef96880000000000000000000000000000,31), (0xc680002af801fa706cbd046a0a072599a6a071930c02a5af80253a0a3f89a9072d9de79d0f3,32), (0x8880000c08228a940000000000010000298000260002e30000dd0000eceeca83220000000000,33), (0x17800006bc00300000340000aa010000c280001c00049600017b780000500000181,34)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v260 : ℕ := Short.expand stream stride rawCell2229
def rawCell2230 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2229)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1969 : ℕ := Short.expand stream stride rawCell2230
def rawCell2231 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x2c0005000000000000000000000000000000000000000000000000000000000000000,34)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v261 : ℕ := Short.expand stream stride rawCell2231
def rawCell2232 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 710)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1970 : ℕ := Short.expand stream stride rawCell2232
def rawCell2233 : ℕ := by
  run_tac
    let w := short (thin 10 0x135ca19336ae9844334d884d5d20d30441a64482abe306842a00b24401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1971 : ℕ := Short.expand stream stride rawCell2233
def rawCell2234 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x5cd51136002ce989207aa9f4eb1208975a93c4090ef03b8e67a831d9f0c3df8a72230662c000000,1), (0x1700020,2), (0x701a50140c081c07af000405182770000068e41b9e5c7af6d6db997680005000000000000000000,3), (0x5eb018ddd5281e0bda6a04e00002c006800000000002001b00e00600000d001a0014000024013c1b,4), (0x9a5b36ba7c95248a2a1b8bf7b09e017bda0d71bc25a81766e1e1bd380011a00189baf77f25100359,5), (0x261c0bb4a004c006a9e08e8000017b0001681a162f25557393e858e9dfada0d16ebdbdb93a3aadf8,6), (0x70c32083951e17d6bc2d54646d78003c40b56527da63501d2115c009301405a402d408772ba95937,7), (0xd201011fc9a17b9175019f55a4a8d1d67dd32b50dc442989a872371cb7ba8e2f14efdc7e00bf33a4,8), (0x13460c78008830600b42008ee4c005002a00146000001,9), (0x7000000000000000000000000000000000000000000000000000000000000000000000,10), (0x58384e6f3e99a37f38a058380000e003f210000000000,11), (0x628c87e5b5a077379ae9a346ea450d7f23c7329e7832bed4184780200000000000000001400b0000,13), (0x40159d834a64deb35f55274a3ce276268e06d4373a56c4981a39d6d5f23953b91ccabd4548d8e2b6,14), (0x2e016f2b2b34138e95a381533b3612899ae9378b1c466cd9840a560a001905800078000036000000,15), (0x613d05e65003c910364b02234349ab8e94412d037302d5f50f2dc87245e23fcbf22bdd8a6e3f9c0,16), (0xedb6970306972db6acfb5b24cf030f2a4ba9415b4298657820e1c64e014e42c05d02961900c302f5,17), (0x81c00f00150006000c40038dd31400d1b2ce0263890f5ed43002115a20051820b2c216a84ce1e829,18), (0x2d015a2965cf002902ed03817d000306a3a24000e000d03460058131828c00fa0d3b61072ef078a0,19), (0xcd824001e00280002560a02404001bc53a781c0aa403e1bc7de0bb0afa088b0ef2417e44fcc22860,20), (0x70130034060002048000000d242e0edc110620003c0100040a800003c1bb96b246b800000018005,21), (0xddc00dde2000020003cf03ac0c838c00a600b01a00060,22), (0x90000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0x1810048297380802040000000000000000000000000000000000000001200030002c000000000000,24), (0xaefad93036000000000000000000c0000083cc000016e,25), (0xa7cd2bcbcd9c254e4cf1d737c52537811984b160300000000000000000000000000000000000000,27), (0x3846064c7aa18e1e580d0240005480060004801888dd7a2800014000800005ce0003956ea8a3bf2b,28), (0x3d01457dbcbe653f5aaac6f4cb6ba5745e2eed16d8986e1b128a1967470665ac,29), (0xb0d6bd77691c987ac02d863904b5640e8bef158226d167d47a580000000000000000000000000000,31), (0xd140007bbc4ed3e03839078a058d790529d0186b5cfb6a6200bbb009aba6734a193d4fbf4e8,32), (0x14e000030e26c459c0000000000060000314000260003d30001d10000c6375680b90000000000,33), (0x3c1001c900000480003d40005000073a0100002e4000500004020000638800003c000498a,34)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v262 : ℕ := Short.expand stream stride rawCell2234
def rawCell2235 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2234)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1972 : ℕ := Short.expand stream stride rawCell2235
def rawCell2236 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xd80002000000000000000000000000000000000000000000000000000000000000000000000,34)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v263 : ℕ := Short.expand stream stride rawCell2236
def rawCell2237 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 707)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1973 : ℕ := Short.expand stream stride rawCell2237
def rawCell2238 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 688)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1974 : ℕ := Short.expand stream stride rawCell2238
def rawCell2239 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x60b4045c0031698c35500e4274209950a7c4de6e0d466db244ac434d1b9d849b000000000000000,1), (0xc00340,2), (0x6403a03203901e076f203c11700cf00000f71f57d5b1ac828c26baad40002c00000000000000000,3), (0xbd8677aa2a280207d3b9071c0002e006800000000030006680c01e0000040032004c00001a0cc80f,4), (0x62eb06fcd4bcf7934a8202afb06e310ced20dd7c4ddade0c100000f4017c800179708d94cd05b14,5), (0xecd00952a003400a0000f0000002a668020a857c107800f84a696fee5dde168e76aeb1d87490c7d2,6), (0xe3e910acbc263159c3bc35ed2c1000c6e0355c73f05ed9150241400da00006c402440d72545775a5,7), (0x6e0111c5c943ea94c426aeca6e0d1b05ea4bdaf3c64019007db09b158e65df942a8dcf8180155d9d,8), (0x8b28090800d025e721b801e4a4d80e003a006f6000005,9), (0xa000000000000000000000000000000000000000000000000000000000000000000000,10), (0xb81dc3a9483e48fb47a03800000120012610000000000,11), (0x2a618016c88c480742a162f27ae1eab2d7e8a768deb250f8007d8080000000000000000380090000,13), (0x95d997809b5c2a242aca293a8f5a8f53a87667bb2fa955bef5ce9d502968c539af1288652123ea55,14), (0xc66784a1b006fb181f2c7e50a10b03a974a9095481b0b855d0d5a00f000704000048000026000000,15), (0x3b2b03388039acd00f7b80b51998dada556bcbcf0abe83457aafd71eaaedb187b5075e02b36db7e,16), (0x59f6378c77c1b1c366d26d41c1f60658b54e64557169400433ed174203a905410c8348aae91802f5,17), (0x318153810900b403270041e83d341a5269c1bdad8d172280f7337d28669d136a5c0f1110c465411b,18), (0xcdc160efde1840c902c2078062801a02a35ad4009000d03c4003419e82a7018a03a01500d2101c40,19), (0x72b5007160e501600ce0782e080069d3bc34ae49ce752c57929e94b80964d43ab3f856f1b8605a00,20), (0xcdc0301f807002d0741bb8291dea206cc1d04ac01881307b00e01209a01c144b640e8000c021825d,21), (0x3380053de006ee00054500500883cc055402d40304600,22), (0xb8120680eb58340f7800000000000000000000000000000000000000014000100010000000000000,24), (0x4630b28e0a000000000000000000400000d0100000099,25), (0xa2977d6db17d800000170140006980078008000c8372ebac00074004800003c00003600000000000,28), (0x11519ca1c2bc0f012e36dd82dbab45cab14acadd4cd0acd605f4d842561e8a67,29), (0x373601191a9111adcf856cc000000d1c85c8999b50bc000000800000000000000000000000000000,31), (0x3e000012c00000000813062c0a835cf166387bd8d04efa546038080d80000020300000066f7,32), (0x8e0000f28ee91f440000000000038000394000060001d100010e00001d11d580000000000000,33), (0x49a003f80001260000020000a0c000280002820b0000d60000400005d80003020000003c00046ed,34)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v264 : ℕ := Short.expand stream stride rawCell2239
def rawCell2240 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2239)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1975 : ℕ := Short.expand stream stride rawCell2240
def rawCell2241 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x13000000000000000000000000000000000000000000000000000000000000000000000000000,34), (0xc,35)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v265 : ℕ := Short.expand stream stride rawCell2241
def rawCell2242 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 705)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1976 : ℕ := Short.expand stream stride rawCell2242
def rawCell2243 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 687)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1977 : ℕ := Short.expand stream stride rawCell2243
def rawCell2244 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x4495b8920b6f4926b5a6372faf0fe27a709935b175db6465346f41e4ca2387a2000000000000000,1), (0xb00080,2), (0x581b783a0e280c03e8a0641a80018a00004496559dde8bc5793806e340005800000000000000000,3), (0x15cde82221281e089de200ee0003400300000000003a005f60d00a000011001c0058000002074815,4), (0x9930c1cd4548765b0c5b392fc01def145333f0ae759676934c598713006b80108764531f4c015e5,5), (0xe8d0098b6001000200008ec00001f730052ec6afd698fdcd9a58554a9d944d1b5de49e4186ad5975,6), (0x9760a297772e0de7c20e45927dec00b0fa9204a3395a3e652aeb800d480807000644158808d4a325,7), (0x38011c0afba663e3620228a8d7026405ba49c97009e7c330886913bde464151d060f7618a898815d,8), (0x6daa0cc0000821d994ba01c928c8010008003ec00000e,9), (0x7000000000000000000000000000000000000000000000000000000000000000000000,10), (0x903ab908ed8af64de180f01c0003200149b0000000000,11), (0xbcf54b1b13c8fb0b23d92c9c84dd6088e48c5eefc4d577a01dc8c0d0000000000000000100008000,13), (0xadc171823ae58f1a2a72e39febba9099d73b0e8bede54b3cf1c58806ee0f1d06f68fc7a230bcb2cf,14), (0x14dd4a6317f63037a71b7990077ad95eed4b191d4f14f967905a540880180300002c000006000000,15), (0x357902951067644027d4811661f0eaad81a4785e5fba0c682dc6daf232a3b9bc3ed22bd472cd583,16), (0xae60c81bce3ca0eac364dd116eb8bcc206f657972d8936ed0bb18bb803a4d009e01f81b4fd9815a,17), (0xe1c1e303ba0068030e60a473ea64093476ab997851138ae27bd441534e58cb950489ae36038a3e6c,18), (0x520181cdd96880b382190341e2000c0565e2880028019013400201e300bc03f00ecd42077b202fa0,19), (0x746d006f007881c04ee0b0020d018ead76717549f62e8e3b888b5434f03c0f7a678c7bbcd1ee1860,20), (0x88c1d02ec0b82810600ae0273f4aa07e407028c08500004780f0300404048ebb21f5400740720160,21), (0x5b0002552000ee00388f0140048173017a01b01506700,22), (0xa0000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0x680a0283b0381407300000000000000000000000000000000000000000000032006c000000000000,24), (0xc6ede3907300000000000000000320000010d00000066,25), (0x6e24e1a477575a3c3e09465f41323e4816fb44470040000000000000000000000000000000000000,27), (0x938c4067a98500000003074000376001c008800ec44c04f400078009000002fa00015977186ea5f3,28), (0xde84ca4b7450a24339de89205c228e58308664e19742ef5421024b6a5b45d1c,29), (0xf4c275f284e8cc4c38a274c000000a922d68936898a0000000980000000000000000000000000000,31), (0x8680001360000000001303dc052c671700e978569764908ca080080a98b0dbb488a4c9a243e,32), (0x5180008b5e530f4300000000000580003480000e0000e000009c8000bdb02b00000000000000,33), (0x23000026c00026b00000300005c40007800004c0300009b400014000392000294600000040007a61,34), (0x5d000,35)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v266 : ℕ := Short.expand stream stride rawCell2244
def rawCell2245 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2244)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1978 : ℕ := Short.expand stream stride rawCell2245
def rawCell2246 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x2a000140,35)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v267 : ℕ := Short.expand stream stride rawCell2246
def rawCell2247 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 703)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1979 : ℕ := Short.expand stream stride rawCell2247
def rawCell2248 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 686)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1980 : ℕ := Short.expand stream stride rawCell2248
def rawCell2249 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x2a5baca069ddc8c2d260f646c8aadfa722a9c764ec756b96aec26f3d6e60844000000000000000,1), (0x1c00240,2), (0x200d581002a80401dbb048122839a00000acf781a8e1cf4f7ce5bbab80001000000000000000000,3), (0x83655dd866803a0dba7503f4000200064000000000320005e06008000015000600780000000db41b,4), (0xa240182c1c4d5a422b5ec688c4d2ddcfa503d68605e9de2206ee3c2b4c092800c890404240204f52,5), (0xc1420a08c0054001800032c00000a9680337c26ecdc87ab98b457691ada2b426af29f26537b98a02,6), (0x9e82c662c50ad948430e53cef31c0047475e1014d4ef64c881ca80007807000a02a819f60e635e0c,7), (0x22c1709cfa7c8881e5e9dd7db274a41442d61d0b7f0cc0a63608c2861bb87d3a81ce5d0e4f854699,8), (0xdc180e740068014e3912007b2db41a00380002a000011,9), (0xc000000000000000000000000000000000000000000000000000000000000000000000,10), (0xf00003afcf2a8cf762e0200a000160029010000000000,11), (0x464c04dad5435abdd8d1f2c3c68e96364832e22a83ede048110cc1c00000000000000002400c0000,13), (0x3e241b018c202b1509de6b3af8079e1c855a99b6af16e45de9334242383c131e58b7bbccf2cc19a5,14), (0x88bb68af5a5d1d7a615558f58e63761d2bc6a8bad71b05eee4778e0d80120480006c000024000000,15), (0x162f05377028ad60026101532a8953875461eded9362c6587cbf369faee72406a234189c4388bda,16), (0xdcc66be70350bc3437912e3588b37487aef19ca8c6c4676472906b6f0380cc81e202428fbcfa8077,17), (0xb4406602f3070806290072a76c881ddb9febd6d41042b46a3e0c24c7bd1974085694e2c64ad591a7,18), (0x5040f01d23e680f702910780a3001403012c100088004012a001409a814906180a6582005e3049c0,19), (0xe5d45009408001b043a028140382d89ad48941558cba606351dc704ebb18f0f0954ded9951b1d440,20), (0xa381506140883330240e483b24226079c0a032804c414074e0280a0c6c093c9879f12004c07683cd,21), (0x56800f0cc005880072dc045e06012c044c04940407760,22), (0xb0000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0xe8000f03030008065c000000000000000000000000000000000000000100001e0030000000000000,24), (0x917a8381ee000000000000000001a00000ea880000313,25), (0xeb445a86a6447b56b261cd19075b58081ecf69d201c0000000000000000000000000000000000000,27), (0x41251b9c8400c000001b0100003c0006000e00110bc988b00001c009800005a20001142aacb88589,28), (0x30419a9cf015e7c27d4e0f8e73cb2b14d6ca91bd70178d7d949c38b3d0c3e32f,29), (0xed2f574c44e8cc4c4ad7e500000006e1c90c8a7cc968000000280000000000000000000000000000,31), (0xd4c0001aa00000003c0d019001a4b0a6b29c244c793ab578a0a82609ac9319407d056185b94,32), (0xb90000cda53b9fdd000000000004c000502000020002310001020000749e6480000000000000,33), (0x5800006a200024800000c0000688000680001e6010000d40000540005d80000ae780000440003f28,34), (0x183801230000,35)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v268 : ℕ := Short.expand stream stride rawCell2249
def rawCell2250 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2249)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1981 : ℕ := Short.expand stream stride rawCell2250
def rawCell2251 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x500002c0000000,35)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v269 : ℕ := Short.expand stream stride rawCell2251
def rawCell2252 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 707)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1982 : ℕ := Short.expand stream stride rawCell2252
def rawCell2253 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x5c82e5e40a3a752e4e7322335ee6d4efa3cb7990faa32654003aaa11d27ad1eeb73b01740000000,1), (0x1400240,2), (0x6c17880c02d01907b9102c03c81ae680006462ef7a8fcac175e54d7280007800000000000000000,3), (0xc77394924cc8040becf804de0001a0048000000000060079408820000017001a002c00000802840b,4), (0xda5f5069e05164ae1c254b87be52da1fa2f5dbb2c5674020132d2e10081a180003290470e5801a38,5), (0xa4b405f8e003400ac8009e8000025d88077cb0f79cb39929fddad3e1b4c862701d7a55ba05354f7e,6), (0x9f88b00a30149fcb4a8171bc943c00468e289013b8db07eeb3a7800bf40c02fc099801767a22b980,7), (0x17813cd26e4122dbf2ea098e1435d09518b8c5adee994f1b94139ae56f03f60ebb8ba9d517820b8b,8), (0x6c7a068c00b818506ae905ef13400e00140051a00000d,9), (0x7800000000000000000000000000000000000000000000000000000000000000000000,10), (0x503d879eea38934b30a018180002a00474b0000000000,11), (0xd066e76852c55d88a3c90714f540c1f610c1ace9aec9ad4804b6c1e0000000000000000780090000,13), (0x1a46e6820cda81105259be7b22b68c03a650f715cc4665806787b6ea811526f035f1002946d9ea38,14), (0xed086a9255edfcd4d8be862dc3df61b88a802230aeade03fd3a6760500000500000000000c000000,15), (0x73890634903d553016540396836be92b75b4e07b64c469e65a823ce5a6718b99e95ac6c43e3ea37,16), (0x3b2f65376bd000b76a86eaadb43372a112b4fb7669279189f6e50790829c91c19c82a51acb9c8258,17), (0x3cc15b006a016405f020926394301834a88badfc9dcb3c7891c0217eb5059ccc75617bc8279044a2,18), (0xa0c0a1b50833c15003ab064028800602ac25000050008057a00080a403a7015603344f0384100940,19), (0x28d2201ec0cd8110448068360401eaa424c4ae09065f338e6b1150e2656fe67844a793898d6e4a40,20), (0x4101005aa00815804812503106838056014038208701b060e030040b04194c62811a2005009c8190,21), (0x3b8006bc6003fc00145802360b8286021c0f1c0b059a0,22), (0xd0000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0x98000501c3f020063c0000000000000000000000000000000000000000e000020030000000000000,24), (0x5f8dc5ac060000000000000000022000006b54000014d,25), (0x35f30f73cd3acdebe8bc90b4ea6df5e023a1be880280000000000000000000000000000000000000,27), (0x9df402bc1d56bb6c5c090540001180030001001b8d78b33000030003800004960000a28077d5f344,28), (0x3cc792b044b8dc1f7585199394e068e791ad97cf31ad0ac8c819f9892d798055,29), (0xd6424a2dbdc5e1592f3987afdadc0fbcb85dc10a08506e9420e00000000000000000000000000000,31), (0x2a40002593bab510696001320515165df00b0c3c7390786440cbde017665b41267f3bc75412,32), (0xbe800083e5a202f1000000000005c000146000100000e400005b8000b453b601600000000000,33), (0xa40007620003be00000980000080002400048400800028c0001c000202000137f00000140004ba2,34), (0x16000004800268000,35)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v270 : ℕ := Short.expand stream stride rawCell2253
def rawCell2254 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 701)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1983 : ℕ := Short.expand stream stride rawCell2254
def rawCell2255 : ℕ := by
  run_tac
    let w := short (thin 35 0x1be5091650e26b9444da2b6ac255963ca6d47155177d549e1aaa0f50a985eb8509d4aa21a8899b59cfe2099844314d88449f75a502a02a684184dba9a97105941eab42d14e1582e0ac85dc5b4132571680db06035e08af8c0e10a816c9102d8320e092c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1984 : ℕ := Short.expand stream stride rawCell2255
def rawCell2256 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xcb86e5002881d48c399095a122c6b1b88df4b52e895f1cad9350b155f62a03d000000000000000,1), (0x1100060,2), (0x5c14901e07c009042d500009c0115800004bae3bd3af6eae2b76dd2ac0004400000000000000000,3), (0xb7198060b1e81c00f66203700001400140000000002e003ae008220000090004001400002e07f819,4), (0x6d0810b4d519112152c215fa67f976122ece2bc809ad7c6f5300000b681218000d8eee7baa007029,5), (0x32e00e06e00380098000e8400002637016629df65ca309019892e9ebbdc5411754c2f14e16b3be3c,6), (0x1ba83a150ee19715edb373500c6400a8881a0aa24a6126eafd6c4003140a05b806881bd5c605ead9,7), (0x6e0171ea3cf223693ce4621507d8f62c343d65ecaa980e0511b95392515a1c761a09ea8c045eb255,8), (0x6ade066c006027d392c804f7ed4408002c002a6000013,9), (0x1000000000000000000000000000000000000000000000000000000000000000000000,10), (0x808b6f8f28217d6610030160001a0053600000000000,11), (0x1faf991927ea85b6e39b28b5e6049695d3ea5610ec1e204c08238020000000000000000280080000,13), (0xdf022d82e2d96b8ae12aa03d59230634f23e5162965d22b10152b790acc31934cf46493c900f6778,14), (0x859e3149b15a2bc05da10c58a0ea24c4d87c839b9894fb3806a61205800d01c00014000026000000,15), (0x6c0203fdd0243b30348481475747638323456d2ae39acb4caab1a22c59ba1fa9ec8c4ac51c4d6ed,16), (0xb777594a0444018be07ed64bd76e507e1b0a1b843a21189346701526811bc980ee806a8ce2348159,17), (0xe5807e03be01160d32a0304b6038120673a8aca563868419f823606ad54d360fe1a53c3b084b08dc,18), (0x6d408c764e4a80a0802e04408d8000001d157400e00150050004c04501d9038403e20e03a0205a80,19), (0xc6c0060c068c1105980783a0a00b2db120077d4b341883a12b8cfc3cb71d38429f0cec242d75300,20), (0xbd00402c40b02ba01809d8328b09a093c15061a028000060e0e81c0bbc0fa721733b200681648013,21), (0x17800de160051e003a9000560103370066038414000c0,22), (0x58000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0x100201bb982805e800000000000000000000000000000000000000030000000018000000000000,24), (0x86b0bb9960000000000000000003c0000035f8000027d,25), (0xa7cd2bcbcd9c254e4cf1d737c52537811984b160300000000000000000000000000000000000000,27), (0x5c890de4350d4000000e0180005d2003400e800906d736900007000c8000038e0000956ea8a3bf2b,28), (0x5bbcbb7441aa59a62bec1a0cb79f2c70893e1d1c5a49ef693c8b24e15a4ba041,29), (0x9d47ca643c8d57c007b264c000001bed0c6db7a551ae000000580000000000000000000000000000,31), (0x11000049400000004c1b03960ea723e1a3302ad553fd0d5b00e03c042ba6735fe93d4fbe7d5,32), (0x4680005c549c8586000000000005800015c000320002ed00014c800092aadc00000000000000,33), (0x87400062c0000830000040000e3c000140000ac0f00004cc0004400007c00026a680000680004fce,34), (0xc9820001580001010000,35)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v271 : ℕ := Short.expand stream stride rawCell2256
def rawCell2257 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 705)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1985 : ℕ := Short.expand stream stride rawCell2257
def rawCell2258 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x7b49d9d405b656a4610bef276ef6b9ad1d6b4e5e740269ad6c4fa640ba334cda23a478b80000000,1), (0x2001e0,2), (0x5009382407ec0b02eb201819c80be18000d5f06a024e5f35b2ba9540c0004000000000000000000,3), (0x12051c1a07783005082100cc0000e00400000000000a0029c03036000011000c002c0000140cbc1e,4), (0x572fc7bb3974d405033ece777e91956a725e4633cb876728503af2a950074800763c5c8660c0786e,5), (0x67680633c001000e6800d540000105c80a5136d1d6addec7dbe62265f5db14f498e264956fab2e16,6), (0x3d83dbd40c465c4831584364e2cc00a5753cb1e39eac21171a4b0004a415062c0e441c65185a0a9e,7), (0x40c0a8f47975a4ab51a02ea1b9163ecdde6b3b8ab8807d2088e64ecccad63649cf5a617a62e73745,8), (0x5506070400a8349c392e04f5bbc01a000a0044e00001c,9), (0x7800000000000000000000000000000000000000000000000000000000000000000000,10), (0x7021bd4ab05e25c56f00403c00038004ac60000000000,11), (0xdf3029b0f7368a1aa0e9942712ba2c8e07ae133a05772e48195e0170000000000000000200020000,13), (0x30b6240042786f7e137c5cab7a3b52972ade884d5469184767ecec3ca1bd1a4650c515535d135272,14), (0x9aa32775ea460fed51e82633202fea308b8f611e0907266195bb40c800706400064000022000000,15), (0x170405dc9049fa6003e9000505249238fb10ea385e4bd7b7293cab7b6153f73764bc52b2ae0dc9d,16), (0x302238a808382f333e1d9cb124a2c60d13ee1ac56b3cf514f5ed172b826933017b81699a771d8015,17), (0x3500268344028e01f7207ab6ec8c0e341c80d7371b911d8e4335b515d064629487089d7089620d17,18), (0x1eab961ba40fa03aa01c19a0019016cb0a000e801400ea003800902d0079c06239a038c4000a0,19), (0x96e60075208e41b076002034050399697436e551adb17680ad13140ec3bda677dbe1bb44238528a0,20), (0x5d813032c0900c30000748203c80e03f01a06aa0e281107560680805f41bd12fe1a2e000c1808012,21), (0x3040059b4004d800131803ae0102c2037609901506040,22), (0x50000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0xe00a0000b32820050c00000000000000000000000000000000000000014000220058000000000000,24), (0xeb00486cd900000000000000000340000180a00000397,25), (0xf5832d4343263dab1b30e28c83adac802e67b4e904c0000000000000000000000000000000000000,27), (0xd48ad45f09d9a910cc0806800051600100098019beb98db80000800b000004700001ea91575c40d4,28), (0x9f8c41b31afacdcf1312c65e51fd00028c5ce17b4866f0e67e9947e9a016c90,29), (0xc3899c6080051de47553ed372f700d62175a809666d63ca5c0480000000000000000000000000000,31), (0x284000316209ea400a0003d00e69f24c1cf0130bdd8d716ba004e002d4598cb916c2b045600,32), (0x1c0800080b4d5f560000000000001c0004b6000240000760000ba800091586780600000000000,33), (0xecc00068800025400000d8000e2c0007400036a030000ba8000180004020001f9b800000400076b6,34), (0x20403d80000760001dc8000,35)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v272 : ℕ := Short.expand stream stride rawCell2258
def rawCell2259 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2258)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1986 : ℕ := Short.expand stream stride rawCell2259
def rawCell2260 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xb000000000480000000000000,35)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v273 : ℕ := Short.expand stream stride rawCell2260
def rawCell2261 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 707)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1987 : ℕ := Short.expand stream stride rawCell2261
def rawCell2262 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x4cda1bce0c6e20bc13e013a8531d0bf2d148ca532183a41fe572720c033524b9915e0b2e2000000,1), (0x600080,2), (0x300f503c0e08160234905c1330139d00008ec60a064a3704f424dbbac0003400000000000000000,3), (0xa96606b977882a07cb37060a0002e003c00000000004001400901000000c0000000c00000e0c841a,4), (0x2b9a3cda23525c8251c28b6da2078a1a8424f77e6ed2f3c84853f4212c145801e56a46390ab0344b,5), (0xf68a0c442005c00a0480a900000200b81f201d8a5b1c9a8aef736da44e8082d2e86aa697653d4409,6), (0x449e01334e42e510380d4911e68c00319a34d93cd4170cead2da400a4c120648041c0d1bd25eeb57,7), (0x34c19058b092900c2243ce7ab64d56312989b1da34e059292eab71233d2d9685e8b02c576576c085,8), (0x36e2045c00b02f847859015ee25415002000120000001,9), (0xf000000000000000000000000000000000000000000000000000000000000000000000,10), (0x781a095923043c44d4a048300003c003a900000000000,11), (0x4cc1520c36a5b2c98d75301103bd6155e7a241f31503341c150b40300000000000000004c00b0000,13), (0x70df2b034ff4d282c61ec8b90532de900efc99af8dd0c46fc71b9dce6a6f7e55475737d5fccf44f1,14), (0xf070a425635bbce0f10a548152ded6cda862b77ba889e22cd4d3ce0b001401800024000030000000,15), (0x4c7b05d8405f6b48387a0181b178918c64422057ce0c68c90e5888978e73c38127401bb16f40bd8,16), (0x66f82d601bb24c11ad6cc641153c3bba6883948771275d35852496ad8201c880b0805a4f5389836c,17), (0x66400d0008001e00380003355f54004c3194d8e0d4f1d1ef38d3acb0da4c8e07b3c022dea55e6a28,18), (0xcc40c5bfb4c6c04382910080c5801c07290e40005001401e800400c8819800f4027b530471c05ac0,19), (0xd79c4000800000001d20f01a0f000a6d2858728e3b041cae7009962d780981b9a9d0b2129281d540,20), (0x40b00020380100300070002c70600041503ca003407001c0b000001001555939238000000e8002,21), (0xa2800f12000024000193034c05023900a6022c0702d20,22), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0xe8020800ac180a0588000000000000000000000000000000000000000140001c0078000000000000,24), (0x50fd8698bd0000000000000000036000008edc00003ce,25), (0xca0cf08c32c5321417436f4b15920a181c5e41770540000000000000000000000000000000000000,27), (0x3d1c85f154221b401dfb0100003c40078008000c488d52c000050003800004e80002dd7f882a0cbb,28), (0xd95b9f898675d4fb00038d56e469ab9fc426b23f3a74b98f42083544749713a,29), (0x966b5323d2584afd243ede5c40ecd653d05b643151f1499b8c500000000000000000000000000000,31), (0x69c00068382527703cfa05dc0be0ba3689401066f640d6f2608b980b099a4bd6780c438ba21,32), (0x1db80003f2eb63dec00000000000740006160003000026500011d80001980de005a0000000000,33), (0xdd00004c800005700000700008b4000340001c20e80005280007000059e0000ac880000000005f96,34), (0x3c003c2f00200003b40001ed8000,35)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v274 : ℕ := Short.expand stream stride rawCell2262
def rawCell2263 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 705)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1988 : ℕ := Short.expand stream stride rawCell2263
def rawCell2264 : ℕ := by
  run_tac
    let w := short (thin 10 0x1368a1cfe20ea054334d084c2b05d036c1a0d782ac1906849600b34c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1989 : ℕ := Short.expand stream stride rawCell2264
def rawCell2265 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x468a78fc0b4ca1f7aceb6b1e3c0f43701a4735bd1866ad98b586060c8bc5ada17688e16c8000000,1), (0x1800300,2), (0xc11f024042c0e022c104c13582e22000003c68d51e9b76cd4f6720940000400000000000000000,3), (0x5310f7681af0140f3a02010200004006000000000002006ba0e02600000d0006001c00003004000f,4), (0xea496c4757c15e198791b3f7ca34ce3d3595d2ce593145b1b728a2a76418d8001de5a79ddbd04b33,5), (0xa40c07d9800580042d80d9800003830834c1c413be99ce4b92f730644b17b2b9ad2697a9d7ef0bd6,6), (0x7f32c3bd8f5d37a707baf095c95400465fd1f8c5ef68e374b1f2c00ba81c04b409300647593273c6,7), (0xe3c1b8dcdd83ebe10870d75ef8163310cd17d013aa0aa251f080930e39d6d7b6c739cf7de69c0b88,8), (0x76800d34004009981f4b00ecb1ac0d0016006a200001d,9), (0xd000000000000000000000000000000000000000000000000000000000000000000000,10), (0x182fdb0e5d18d9e12820b834000060041360000000000,11), (0xa9f2b69aa88325e4a8cb8f0fe18740a966342d5224960f2c1b890070000000000000000500018000,13), (0x8f3b282442e9524da1c385c6f1889969131a6c171159f2016df073f30e66dd2a0b9ab5144f4bc33,14), (0xd36baf6033de79e40ba908402738a9733d1066ce7b832245b0b08606801007400000000034000000,15), (0x50fb0457a0587a68392480a378a98731b1ba5b1122be8295b5ad438c40467379e04fa7b51d0cc85,16), (0x7792b9a024ab3a1e88a3a32e519999d0585b96fd00346ef96293bc7180102900e5816ed01ce080ba,17), (0x1cc0068001003200306005936d54001be39ab9c496c6dced368941a6cb66b165433db73c87419ed7,18), (0xa7004652b98b4186022e01c18200040293b18800a00110616003815902af035803e673077c203740,19), (0xdde03002600580004ac0782e0e00183bdcb079e9d782d854d73e301aca909ba1d8837870a6e69420,20), (0x4418000203800e02c00a0013d1f004e40406c6002416001c0800000780d9af1c0766000000f0018,21), (0x9b400da780003a0002e506360a834a00d009840604940,22), (0x4822080241f0100bf00000000000000000000000000000000000000003a0000a0050000000000000,24), (0x5c5d803fdd000000000000000000800001692000003d3,25), (0x35f30f73cd3acdebe8bc90b4ea6df5e023a1be880280000000000000000000000000000000000000,27), (0x2c56e3bb04c1ca1ef1330540000ce0020001801c8cc7b2f400060006800002560000a28077d5f344,28), (0x5b8576825979cf6ce4598c4652df846ca278ad106958e82ba75cc15bdabee8a0,29), (0xeda913212e39b6611a717a6a70b117144a066e01257dcac421280000000000000000000000000000,31), (0xcc00001caf7c85703c3302e8006f41616f707201c15ee46760d936027665b407d7f3bc7681b,32), (0x6c8000e5cf7b59a7000000000001c00063a0002c00007c00012480001b9a7280ca0000000000,33), (0x3e80006e800009c000003800090c0003400052c0a0000408000200007520000d3380000740004d3e,34), (0x164800001000181400005a0000608000,35)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v275 : ℕ := Short.expand stream stride rawCell2265
def rawCell2266 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2265)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1990 : ℕ := Short.expand stream stride rawCell2266
def rawCell2267 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2262)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1991 : ℕ := Short.expand stream stride rawCell2267
def rawCell2268 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x784000001e0000000000000000000000000,35)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v276 : ℕ := Short.expand stream stride rawCell2268
def rawCell2269 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 703)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1992 : ℕ := Short.expand stream stride rawCell2269
def rawCell2270 : ℕ := by
  run_tac
    let w := short (thin 40 0x3d42a09ae529368ac2b095758f29551c51c5df592786bd88240707a84a13504c5221230bd70673ab54275ca886a2266d7d3f883e6110b53621027dd4740a8369a10c136ea8a5c41a507af50b4533c14037b280cf3d049e1e0b9590a98b68364ae28842a0132440b60c80224b00d9a6058b58a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1993 : ℕ := Short.expand stream stride rawCell2270
def rawCell2271 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x5c5c63403c524623046b007063b83d307484fbf510504a687ee7c2d909a0e20cf60d6e80000000,1), (0x1c0,2), (0x4401083005f815032a304403303be6000043c79bb97b19e9ebd2d00b00001800000000000000000,3), (0xa86610f479c00a0dcd5a01ac00014003c000000000040072c068140000080028006000000e0f5401,4), (0xa2c7b0d625c6a72427a39c635a913c44e97d9ed0d2f8f8854c39ebd9681648001493b33bb69064bc,5), (0xbd60cef2002000b580038000001a1d81f1855f36f9b14ae999ef8082f79dd598a0aca3d15b1a40b,6), (0x6c28ac0627ec48ce04fdb6fa46c00078da20f939dd06095220b8000d1c1d02fa012818f3afdf51d0,7), (0x2d813196f1b2ee8281c7bd073b11e20e7d6ee1e95e2a938e9d7c903a793436de6a418b669307f0cb,8), (0xc6c8030c00182144b97b05cc8e4007000200480000015,9), (0x6800000000000000000000000000000000000000000000000000000000000000000000,10), (0xc80d082d099d523aa580083c0000e002f1b0000000000,11), (0xad79ca31899cdeb198cc424ea5d7ac3e0422ac8b774c5ce814f600800000000000000001c00a0000,13), (0x3a53a30069b04836608259c8016151ac84eb5ef20c87e24388adea00885149a0575e486334e22349,14), (0x559534d8b3f0d1e2104db15672437aa04eb344bd7b7597d99b06400c800101c00030000018000000,15), (0x3ad602ee101c2bb0315901995ac6e6dfc2a58c75b0a4d37c93b8b4822869e4ede54a4491072daaa,16), (0x323114aa70d34e5931c7a1ece7badba1d6b61cf739e9d5e28fe921c2829b4c00d2037a25c3ae82e8,17), (0xce4000801d00380067c0075a2cb800781a76936ebe2de5638281c07c02f21a83d1a75ac029928c84,18), (0xf441e13727d601a7009c0101ca000103938db0000001d0632004802b803202a206038c019de02620,19), (0x1400022001c0007a406834080001dcfdb48fa65f2b3da932a447dab6f7c3078c5728115927ef00,20), (0x340b003607000203400e000f439a070408037c00381d00160480000440fb48cfc5ac0000007000f,21), (0x19c00155c0001a0003a3060a01813302680bec0d00340,22), (0x18000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0xb02e098385a018088c0000000000000000000000000000000000000000a000240078000000000000,24), (0x574790df6f0000000000000000002000001f580000072,25), (0xe10778460962b90249b1b7a58a8905880f2722bb0680000000000000000000000000000000000000,27), (0xa8e1ad7ba9503dad000b000000716000c007801c331216280004c007000003140000debbc415465d,28), (0x4baca74c3df338bf3900d76f4b9424785a36e8202e4cc2ba13c949af9c40d2c4,29), (0xe041981f5914b8171d8e8d6eae4029040f7752490c0fdde20e80000000000000000000000000000,31), (0xcec0005752c8d3104c8903a40949211d96603aec0818d8500091b00384cda5e2944431c65b1,32), (0x10c00008f3b2a9fcf0000000000008000024000180000380001e000005ed2cd83800000000000,33), (0x3540003440003940000098000c0c0001c0006800f0000f74000000001560000745000004000044a3,34), (0x7c00021402c000341e502c0001b50000210000,35)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v277 : ℕ := Short.expand stream stride rawCell2271
def rawCell2272 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2271)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1994 : ℕ := Short.expand stream stride rawCell2272
def rawCell2273 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x160000900000000000000000000000000000000000,35)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v278 : ℕ := Short.expand stream stride rawCell2273
def rawCell2274 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 701)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1995 : ℕ := Short.expand stream stride rawCell2274
def rawCell2275 : ℕ := by
  run_tac
    let w := short (thin 28 0xdf2909ae515368ae2b094958f2a42efad60f5051336af9fc4313088369b10d13eea7a0540b4d08089b75b52e20d283d5a85a2e1e7a0bbc3c0f5f181221504d92209b0641b125826cd30505ac52b7cc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1996 : ℕ := Short.expand stream stride rawCell2275
def rawCell2276 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x6096c9a801b6629ecaef141bc634bf285e380607ec5304c993f43e08d1824000cc3a361c0000000,1), (0x9000e0,2), (0x701a580a02740c007d000c0148201b8000ef88a8fbb00b03d882d30e00007000000000000000000,3), (0x75ad62c603a0652b406400000c004800000000008003960400200000b000e004c00002603c006,4), (0x125c63b8bb6b5cf3d5e95aaeeeec6de731173e4dc7594916199cdf1eb005d000a627667240903db2,5), (0x7b1008c7c004000cf40000c00000e710112ea2a703a4491cddb9bc640f67351adb5b9ee6d8020217,6), (0xe6de7b190d7f687788b843f2f660005efb6ec720dedea674e0de8000501b015203381d858a146d12,7), (0x7d017a8a6db8cf1deef7c2da782229dc1f24cd7051b99bc394d45da2753e63057d4b95c001d5709e,8), (0xab60190000811d1b8b00486d33009000a00198000019,9), (0x8000000000000000000000000000000000000000000000000000000000000000000000,10), (0x3836acc6d5d6f43dcc2008040002000567b0000000000,11), (0x88b9765a0d5c0b8a5f359e7b22b7213bc2631137944faa581d0981400000000000000003c0088000,13), (0x27ac8a80679898c0a1edaa98ea4ef8889144f4c1aa31eedc8b5b3443a2654a3da0b924a770c184de,14), (0x89981905af638c69f8f2265be441820188036284dfafbae94c832e0b800107000070000038000000,15), (0x75201c7c078eb281241027a76bc0768dbd618092f7bdd1436b47971fde44e8e31b3711bc8f3025,16), (0xe52c45439d7bb92de1823b4e9262fa75a11548eeaea131f568cc7b31013486811881a930764d0125,17), (0x9700090002000a0034e003d4b7b800383c983cd3abf380af195769e7637a896da7d6d655a8d892b8,18), (0x7701d01ab90f416c821103c097801504a4f2bc00e0006001e006c0ad039e009c037b15027ca06240,19), (0x2400034002400079e008160b8019ef37be3cd38f899c8c4e3f625c28116e0b8f33528b1f0670a0,20), (0x5002003409000900c007800f643c09841703f600100d00080800000201283494cad0000000b0002,21), (0x960003ba80003000021a02820c807d02860e880001580,22), (0xa0000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0xa0020480cd602801e4000000000000000000000000000000000000000360003a0000000000000000,24), (0x265146f99d00000000000000000280000102880000262,25), (0x6e24e1a477575a3c3e09465f41323e4816fb44470040000000000000000000000000000000000000,27), (0x5314e5058cb82ac2300e04c0004d8000800d00167bf996880007000d800000ba0002f977186ea5f3,28), (0x6c90380407c84855ea764818b890663ab204b3da0227797a5e3bd7082b0956f8,29), (0xda9591d20cf217c863d328f06cd402bb1e1cb68534007eed40580000000000000000000000000000,31), (0x434000673330a0900093017002b268830ba02a4b0037026c0027360798b0dbaed8a4c9a2d35,32), (0x1c00006a90dd35b50000000000034000068000300002b90000420000144e1b83600000000000,33), (0x3740004120002990000020000810000100001100b8000c8c0000400014200039d880000300005558,34), (0xaa800a6c000019b0540000c1ba83400003d0001998000,35)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v279 : ℕ := Short.expand stream stride rawCell2276
def rawCell2277 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2276)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1997 : ℕ := Short.expand stream stride rawCell2277
def rawCell2278 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x360000800000000000000000000000000000000000000000,35)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v280 : ℕ := Short.expand stream stride rawCell2278
def rawCell2279 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 703)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1998 : ℕ := Short.expand stream stride rawCell2279
def rawCell2280 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xac1ac3c00d82e64138ce39e8634b3217773aba470f4b700775e8e9d244ec8f3d83c6e892000000,1), (0x6003c0,2), (0x6c0338380e1017016ce0480d28315280006c46316c36ac8682221786c0004000000000000000000,3), (0xe7a4beec8378320b193e06e000024002000000000036003aa0d0140000180032005800002c01500b,4), (0x99b4bc312e4a008a1c554550726277db6191b6c1e442944e65b66605540d58010d97d9d686e048d4,5), (0xecd60c778003800ef520c2c00003653807a699f7d5f0506714305c3885f3d0262b45065f46eb2e2c,6), (0xc90f2627836ac7dd8a18ee25cdcc0043560124449f0d8f711318c00cec16003a07600adee796de56,7), (0x8f001beaaf646a35ea08651fcf6b487eb21161ea5f94e3b5412bd309288d60437735673157ceaf5e,8), (0x6bec050000b00bd2103d078024f01a00380022e000011,9), (0x3000000000000000000000000000000000000000000000000000000000000000000000,10), (0x802fb924a71abd2261a068260001c0049480000000000,11), (0x49022c412c8fa6b59d869e63811d063761c300fc247a7940187dc1a00000000000000004c00a0000,13), (0x8b52b480067e5f8f110a708ac187dd0f348734e0b99c0005eb4a21494036cb18db9d995864749e64,14), (0xab1f1b70cf4c701954e581cbb7cf692cedae53ad926ef739afebf80b000602c0004000001a000000,15), (0x5a860614a023901005bc035d3e1be93792d23721ddc5b354587b010cb749a8a6126f9b1dde535da,16), (0x3e2cbd99bc5d69a54319f418e3c6410ddd98c3042f8b22605e2316680ee64c09e832411c7460177,17), (0x3a800100040018000c800333ecc800a12365b491d14ae8be9a5d99ddcc928eb4505571ae3aeb653e,18), (0x40014aecb86480fc82ea060072800e04537e5c00e8006026400080f702480382016ee506c5e07a20,19), (0x2646d002e00640004c80880a058013d209550aa4bf9c5edbb52a98c3cb6af5818433442183794b40,20), (0x3c0e000008001b0300040007745e0c90180364005c0100140e80000080c52eab902000000018018,21), (0xd0000cf480000600004603840e81d9014002080a04e80,22), (0x60000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0x981a0b03b438020aec0000000000000000000000000000000000000001a00020004c000000000000,24), (0x88a9916bde00000000000000000220000099740000330,25), (0xc78e2dcf75e371bf2e935217993fb6980cb676410240000000000000000000000000000000000000,27), (0xf329e970d8eb672427ce05c0005760050008001878ed54280005c00c0000025a000388111f76cd70,28), (0x2168299c3b1227c38233968d1ba31bd29dbdb04a572479555cbe2973f394d27c,29), (0xd536766633a3fcac6207956dc4ee33beab02302ab00fcea88e980000000000000000000000000000,31), (0xc9000004d630e770387603b60c829862faa0168bbdf6a65120da7206ddd4d0a9becef3cdef6,32), (0xfa800084b656e98500000000000200003e6000020001ac00014c800065456d82530000000000,33), (0xa5c00057600023300000700006680006c0002280d000015c0000400037800039ab80000240001cd0,34), (0x4000e05c0019800002eb01c000240fb00a0003d70000470000,35)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v281 : ℕ := Short.expand stream stride rawCell2280
def rawCell2281 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2280)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1999 : ℕ := Short.expand stream stride rawCell2281
def rawCell2282 : ℕ := by
  run_tac
    let w := short (thin 10 0x1e06518bc94e09c2b23e454d8c10d341a1a6c342b37a869b2500cea201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2000 : ℕ := Short.expand stream stride rawCell2282
def rawCell2283 : ℕ := by
  run_tac
    let w := short (thin 10 0x7c8a1b61a0e6c94333a884d421ad2c335a9136ab286d6a525a0944c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2001 : ℕ := Short.expand stream stride rawCell2283
def rawCell2284 : ℕ := by
  run_tac
    let w := short (thin 10 0x270a1b41a0e9bd432d9284d4e5ad48b35a5866aa5e706a50da0ca4b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2002 : ℕ := Short.expand stream stride rawCell2284
def rawCell2285 : ℕ := by
  run_tac
    let w := short (thin 28 0x7819502f2514434ae04e1491f22a46dbad51c3550716af8a5430d06835b0d0d04b6a769040aeda80a6f50b364a0d9d441b146d614e5aba8434f916692b0cd4e44da9ca2b5b56d6a7270d50bce02ca1b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2003 : ℕ := Short.expand stream stride rawCell2285
def rawCell2286 : ℕ := by
  run_tac
    let w := short (thin 40 0x33c4202f2528434ac04e1571f229408e81cdb7591d8ebd4ecd468e1ac8e6354a596b262d430c608357450cb3e2020e2d7d14a83da0d0b361a10096d46d20835db50c4dea086c941b3a887628da329d34352968ca72d49421abc69b495366b719ed09619a1489b4b945682adad0e4e1a5979c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2004 : ℕ := Short.expand stream stride rawCell2286
def rawCell2287 : ℕ := by
  run_tac
    let w := short (thin 10 0x434a1c52a0e690432eda84e4e5ad2b5b5a58b6ab28ad695b5a0c9c341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2005 : ℕ := Short.expand stream stride rawCell2287
def rawCell2288 : ℕ := by
  run_tac
    let w := short (thin 35 0xf032881a8ae0bc94410d2b61385587c8a6823a1536dd54763aa91c35ab16a185d140acf880838b59c52a09683430d8684425b5a34820276d41937a819b2505cea20b8a368f272d6234dada9b3538cf6a8ad6d6162da8c8b34e586697226d2e515ae2b6b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2006 : ℕ := Short.expand stream stride rawCell2288
def rawCell2289 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x130c5dab81e004000000000000000000000000000000000000000000000000,35)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v282 : ℕ := Short.expand stream stride rawCell2289
def rawCell2290 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 701)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2007 : ℕ := Short.expand stream stride rawCell2290
def rawCell2291 : ℕ := by
  run_tac
    let w := short (thin 10 0x1584a1cc220e26dd734b884de7a0d2f8c1a10a82a2d62e9be600b87c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2008 : ℕ := Short.expand stream stride rawCell2291
def rawCell2292 : ℕ := by
  run_tac
    let w := short (thin 10 0x25565192694e3092b2e0654de0d0d43b21a08bd6a1f5ae8403509b1ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2009 : ℕ := Short.expand stream stride rawCell2292
def rawCell2293 : ℕ := by
  run_tac
    let w := short (thin 10 0x25765198294e6d92b261254df010d05e6ba87642a6b1ae83eb508806a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2010 : ℕ := Short.expand stream stride rawCell2293
def rawCell2294 : ℕ := by
  run_tac
    let w := short (thin 28 0xa5395126b2964865e4aeca995596413855633ca53bf14f2982b060a534934ad33a1472b628a5ac509b64ab18494d70329a0b7ae1f010bbc1a0f0bcd530ec84c22f5983eebb9134261bfad0d635287d6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2011 : ℕ := Short.expand stream stride rawCell2294
def rawCell2295 : ℕ := by
  run_tac
    let w := short (thin 40 0x3eb2a126b2aa4865c4aecb7955954ea729c270a947b15d91b28719e54a53ca4c9a1522442b04545349a4ac93714277e2bc53053cc14ab12695067428656c534b58ac36c94830929ae0657416f533de2037b440cf80849e0d0b856ea97ef4360fda8a1d901045eab07dd4322680c37f559ac6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2012 : ℕ := Short.expand stream stride rawCell2295
def rawCell2296 : ℕ := by
  run_tac
    let w := short (thin 10 0x24865194c14e2b62b25ac54c09b5d40521a80342a0fbaea44d0086fea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2013 : ℕ := Short.expand stream stride rawCell2296
def rawCell2297 : ℕ := by
  run_tac
    let w := short (thin 35 0x14a728a2165e49aca49219772bb2da55656ba9cb509c2951ec52a33caa92215826928a4dc509df8a994c1493052b049a5459d0aa15b1422d6298db2518c24a5b8194b05bd4e04dae02b75dbf7a1307ed6901486200d0885e6ae876416117aac1f75e489a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2014 : ℕ := Short.expand stream stride rawCell2297
def rawCell2298 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x60287bd205e1a5c14112ce66a7460a209128044375f424d0275d744150309ca0458abf6d0000000,1), (0x1500300,2), (0x1419d0260cdc0d0670b01c01803aed80004124ab6de5337b59802e70c0002c00000000000000000,3), (0x693c19e0b3e01204a5d102040003a00200000000002a00670078180000150014004000001e0d2812,4), (0x7bd4ccd138f3b4c74c31d730807375ee3125809d761db80358ea8f0e94010801a9e78c384980786b,5), (0x80f004a4200080070a800e000001449020719d471a7ca1164027069c731d355be2a4024d6401edb7,6), (0x7d9c1a25fd3bc8169092820b62f400d4657507496531c5016870800bb808035008f818db3b8f744e,7), (0xf4c05d84d6ef82e6783b49ed8acad487b8fc2b0551af03ea92949d9f704df0cc43d159648b9e8c99,8), (0x4812031000080ccb1b870721382018003c0075c000009,9), (0x4000000000000000000000000000000000000000000000000000000000000000000000,10), (0x181cd74ba09bb2462ac048060001600264c0000000000,11), (0xccbd96de70a2c927cf9ade5a197b4ac85000b799c5d304c808f181b0000000000000000040008000,13), (0xc2a921800bd35488a0e5cce98f6bd413e039f7a5c4520a446a72268c6b3230b0a55e49767ca79b73,14), (0xe03cc52e73a7711c9b9e6a52a6b2e9542751f5dd2465ee3884ac920d00190300000c00000c000000,15), (0x2f83029d5076beb822f982e5765bba22a2819fa78601814afd670381998e2b01f2b0fb1e0852821,16), (0xf1c157d282bbd946060a736639e094926adeb3cee74cc169c8354a8e022d350093802de3498501f1,17), (0x2ac00c0018001a001aa003a02eb4007213750892b66066c9cb4a088de70798785b06f12985a03631,18), (0x7e80a5e428f141218296008048801505de57c00040003061a00281c402e1020a020fbb0123000ea0,19), (0xa1cd9001a002400078c0980e0000199e0caf50999bec69d9ede330675faa881c71c9844329925320,20), (0x681900300980080140058018771603b00205e000240e00240c00000481bd6976759600000058004,21), (0x5b80011680003c00012007420302b301da083c0102aa0,22), (0x70000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0x80140b0392001806dc000000000000000000000000000000000000000020003a0008000000000000,24), (0xd1c3a67aa000000000000000000a00001a2240000088,25), (0xd44bc348cfa6f468f83284fc92607d902de68c8e0080000000000000000000000000000000000000,27), (0x2d380b13d93b50d74531008000334004400600084d9d04740001800a800000b6000233e670cdcbc7,28), (0x337ac8750f2f782f42c2f2c2e77bba1091e490732164ce7b9f030d4f962b1e39,29), (0xdf1db9781d88b6d56d61cac416d305ce5356a49555cbc78f81100000000000000000000000000000,31), (0x240003ecadf69601f6a069a0dd4c33e69c00580901193b44011e60a3141bf1ef1c9924f9b9,32), (0x1e80005d0b1ea1a400000000000740003d00001c0003c100005a00009514b600bc0000000000,33), (0x20c0007400003c40000038000b88000500005e20e80000200006000014e0002fb3000006c00079af,34), (0x2618bb57c1c00000000000800009c8000a68000035e0300004c0b48160001830001a90000,35)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v283 : ℕ := Short.expand stream stride rawCell2298
def rawCell2299 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2298)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2015 : ℕ := Short.expand stream stride rawCell2299
def rawCell2300 : ℕ := by
  run_tac
    let w := short (thin 10 0x1f0651add4ae5ef972c112ce2e25d4decba9f596a6e856a98e509b6941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2016 : ℕ := Short.expand stream stride rawCell2300
def rawCell2301 : ℕ := by
  run_tac
    let w := short (thin 10 0x182251cfacaea639726da54d1290d2a621a84742b1a886a25100882ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2017 : ℕ := Short.expand stream stride rawCell2301
def rawCell2302 : ℕ := by
  run_tac
    let w := short (thin 10 0xdb4a1c23a0e89443220bace011ad458b5a2d082a5bd068c6a00c07401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2018 : ℕ := Short.expand stream stride rawCell2302
def rawCell2303 : ℕ := by
  run_tac
    let w := short (thin 10 0x298e51aa620e8d443312884cf61ad465b5a8b16aa683068b7a0098d401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2019 : ℕ := Short.expand stream stride rawCell2303
def rawCell2304 : ℕ := by
  run_tac
    let w := short (thin 10 0x17be51cdecae3742b34c72ccfed0d43121a54c42a1b5aea35100c4a201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2020 : ℕ := Short.expand stream stride rawCell2304
def rawCell2305 : ℕ := by
  run_tac
    let w := short (thin 10 0xdd0a1c3120e0dad731a884dfddad14fc1a8cb6ab075068d060096f401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2021 : ℕ := Short.expand stream stride rawCell2305
def rawCell2306 : ℕ := by
  run_tac
    let w := short (thin 28 0x7c1950b7529570e5e2f7ca960896468e55646e5519814f99997137b2b67d65d17a94799494b473288dd0ab531cad36d29aec8860fed0ba2520f862412a9884e11d09c1f21b51942707285036b52c6a201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2022 : ℕ := Short.expand stream stride rawCell2306
def rawCell2307 : ℕ := by
  run_tac
    let w := short (thin 28 0x5ef95137b2966525e1ba149a6396427fad56890543220f5d34310c48355310d42620783e40aa3280836b5b46a20d89441af70d61fddab9ec34f29f813196d4e2c5a996ac1b8d06a7178d520ea029a0c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2023 : ℕ := Short.expand stream stride rawCell2307
def rawCell2308 : ℕ := by
  run_tac
    let w := short (thin 40 0x5a4960b752a970e5c2f7cb760895466329cd1ca94434bd9339472372ca5fe54ccecb292b9711712b65625cc994a23302bd3332be6f65b4facb02f52873292b68e65c1ba148a6395a6da575d910321320346d40c7f68491290bbea209486436fd480953101423a0b83e402a3280e0e50586d6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2024 : ℕ := Short.expand stream stride rawCell2308
def rawCell2309 : ℕ := by
  run_tac
    let w := short (thin 40 0x97f96137b2aa6525c1ba157a639554ca51c4ff5926321d517406b4484a1f504adc2124264307f6835f510ca4320286443cba683e1890b2a621084c40707c8354650c06d6a88d441b128875ee1a33e8b433e468cfeed48f61ab9274098506b7080d0a32da1458b4b2d58031a0d0e2f1a5c1d401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2025 : ℕ := Short.expand stream stride rawCell2309
def rawCell2310 : ℕ := by
  run_tac
    let w := short (thin 10 0x28e651a7f20e51943307284e0adad26335a8c06ab1a0d6a2f1a0957c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2026 : ℕ := Short.expand stream stride rawCell2310
def rawCell2311 : ℕ := by
  run_tac
    let w := short (thin 10 0x265251ae9a0e83e432a3284df85ad45c35a4c66aa5ab06a341a0c5e341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2027 : ℕ := Short.expand stream stride rawCell2311
def rawCell2312 : ℕ := by
  run_tac
    let w := short (thin 28 0x5c3951333294bd4ae4ca4a9a3996405dad6a89054f8a0f9d7430ba68353f90d131ea784c40b0e280a0f90b28ca0d83941af22d61f85abc15b4f8b869298cd4e301a999041b8e56a656d050b5602c68341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2028 : ℕ := Short.expand stream stride rawCell2312
def rawCell2313 : ℕ := by
  run_tac
    let w := short (thin 40 0x91b9613332a8bd4ac4ca4b7a39954c6651c0bb59239a1d72740754484968904ae5212405430f2a834fed0ca252029f143d3ae83d74d0b27f210263d470988361c50c41f20851941b072875e45a31d93433df68cfc2d4a0adabbfbb493d86b7008d09319a146034b3208031cad0cada0596ac01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2029 : ℕ := Short.expand stream stride rawCell2313
def rawCell2314 : ℕ := by
  run_tac
    let w := short (thin 10 0x170e51ccccae9949734732cde550d2e9a1a4fe42b07c86946500c1ca01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2030 : ℕ := Short.expand stream stride rawCell2314
def rawCell2315 : ℕ := by
  run_tac
    let w := short (thin 10 0xbd4a1ceba0e84c4330e284cbf20d4ab35a9786aa64106a395a095b401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2031 : ℕ := Short.expand stream stride rawCell2315
def rawCell2316 : ℕ := by
  run_tac
    let w := short (thin 35 0xf832894ee5e2dd4a45c3976bdf2d982256998cb534729510d2aa46e5ac95cb895894b265288cc0a9cccca99bd9713eb2c4bd4aa4ca4a2a399586e851a98e559b694b76440ef2a861f510da432137ea428ba68613f908c3120e54c41708e82e0f90e28ca01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2032 : ℕ := Short.expand stream stride rawCell2316
def rawCell2317 : ℕ := by
  run_tac
    let w := short (thin 35 0xb8728a2e25e4ccca42f52b73292da8e656b1995502ed548e682aa890aa02a183fb40a89480a7c509ceba095d34309fc84498f5a42620287141907c81946505c1ca0b79168e5f9061fddad9ec3538046a92acd625e1a8c5c34e4c6697180d2cc820e472b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2033 : ℕ := Short.expand stream stride rawCell2317
def rawCell2318 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1579)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2034 : ℕ := Short.expand stream stride rawCell2318
def rawCell2319 : ℕ := by
  run_tac
    let w := short (thin 10 0x27d651c3020e54c43308e84cf7dad47b35a32582b196d6a2c5a0968401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2035 : ℕ := Short.expand stream stride rawCell2319
def rawCell2320 : ℕ := by
  run_tac
    let w := short (thin 10 0x26f651c3220e862432a9884cec9ad183c1a8f66aa53f06a32da0c58b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2036 : ℕ := Short.expand stream stride rawCell2320
def rawCell2321 : ℕ := by
  run_tac
    let w := short (thin 28 0x5ba9506605166665e4deca99f59651c0855c9d051346af9f14310c88361810d4eba075d340a9fc80a1890b2a620d84741a31f060ec9ab9efb4f3078131ecd4cc9609c5c35b4c66a7180d50a7e02c65b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2037 : ℕ := Short.expand stream stride rawCell2321
def rawCell2322 : ℕ := by
  run_tac
    let w := short (thin 40 0x93396066052a6665c4decb79f5954c3c51e3810927fa1dabe406e4e84945d04ab8a127e943080a8350990ca36a02268d7d3e283e1910b4302109d7406ba68353f90c43120854c41b08e87463e0342a34381968c764d48f7dabbe8b493e46b6fd2d0a3d9a1192c0b8b868298cd0e301a594fc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2038 : ℕ := Short.expand stream stride rawCell2322
def rawCell2323 : ℕ := by
  run_tac
    let w := short (thin 10 0x266651cf8a0e5d34329fc84e23dad4b335a9296ab170d69319a0c60341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2039 : ℕ := Short.expand stream stride rawCell2323
def rawCell2324 : ℕ := by
  run_tac
    let w := short (thin 35 0xb7528a4ae5e19814499997737b2da7d656b0f1558e04149fe829c9d0abf4a1842640a8da8089a359cf8a098644310c084675d0a2e9a024fe4190c481953105c23a0b18f80f11ed61f45ad9f23537e96a92ccd624a5a8983c0e8f669664b02e2e1ae263341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2040 : ℕ := Short.expand stream stride rawCell2324
def rawCell2325 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1623)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2041 : ℕ := Short.expand stream stride rawCell2325
def rawCell2326 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x134009000000000001a0000000000000000000000000000000000000000000000000000000000000,35), (0xf53df79a2580e02da9d380702e0,36)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v284 : ℕ := Short.expand stream stride rawCell2326
def rawCell2327 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 694)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2042 : ℕ := Short.expand stream stride rawCell2327
def rawCell2328 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 596)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2043 : ℕ := Short.expand stream stride rawCell2328
def rawCell2329 : ℕ := by
  run_tac
    let w := short (thin 10 0x163ca1d3620ea5c432507acde1e0d08541a64882adf3069c3e008ba8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2044 : ℕ := Short.expand stream stride rawCell2329
def rawCell2330 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 609)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2045 : ℕ := Short.expand stream stride rawCell2330
def rawCell2331 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 244)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2046 : ℕ := Short.expand stream stride rawCell2331
def rawCell2332 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 247)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2047 : ℕ := Short.expand stream stride rawCell2332
def rawCell2333 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 297)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2048 : ℕ := Short.expand stream stride rawCell2333
def rawCell2334 : ℕ := by
  run_tac
    let w := short (thin 40 0x48f2a13712aa8de5c4e2cb7a4a95482051dedd090c06bd92740725884a4e904cb7a1288243107a8361350cc5220287743c87883d25d0b271a1082c4069488354a10c434a0853341b1088753ba034d5343a1068d352d4a7bdaba10c09a4e6b683d0096b1a14f0b4b9b8682b68d0e7e1a5a0ec01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2049 : ℕ := Short.expand stream stride rawCell2334
def rawCell2335 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 690)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2050 : ℕ := Short.expand stream stride rawCell2335
def rawCell2336 : ℕ := by
  run_tac
    let w := short (thin 10 0x1beb51c9a4ae9e59733952cdd6e5d4254ba87596a52856a46250972141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2051 : ℕ := Short.expand stream stride rawCell2336
def rawCell2337 : ℕ := by
  run_tac
    let w := short (thin 10 0x272a51c3acae9189725c854c7bcad19b15a74a2aafc2569f5ca08a3a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2052 : ℕ := Short.expand stream stride rawCell2337
def rawCell2338 : ℕ := by
  run_tac
    let w := short (thin 10 0xb90a1ba514e7d72b228e84c21b5d097eba39ed6a7d9ae909750ac4ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2053 : ℕ := Short.expand stream stride rawCell2338
def rawCell2339 : ℕ := by
  run_tac
    let w := short (thin 10 0x24625199b14e7e12b2fae54e0710d0a4eba12fd6a7f5ae8fb350a12ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2054 : ℕ := Short.expand stream stride rawCell2339
def rawCell2340 : ℕ := by
  run_tac
    let w := short (thin 10 0x279651c254ae2942b32312cc8b0ad3bb15a3362aa2c4869f84a0beb941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2055 : ℕ := Short.expand stream stride rawCell2340
def rawCell2341 : ℕ := by
  run_tac
    let w := short (thin 10 0xa50a1bbb14e162432fc254c2f75d1c56ba149d6ab6bae8feb509f66a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2056 : ℕ := Short.expand stream stride rawCell2341
def rawCell2342 : ℕ := by
  run_tac
    let w := short (thin 28 0x23fa90c5fa958a75e3196a9641d6476b2d55c25548f4af56b970b432b56e25d4a0ca75d194ab3d28a8425b323cada0a95af3d2e137a5ba4bcaf8f9952a892ce1f259c814bb5549671772d0d08a2cc84a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2057 : ℕ := Short.expand stream stride rawCell2342
def rawCell2343 : ℕ := by
  run_tac
    let w := short (thin 28 0x6fad512692963c25e4f2ca99ca964bdf2d5d8a550c414f7fc9710952b61d65d0ea94781894b109288a50ab48c4ad2e429ac4c5608b0ab8f794f77629266c54dd28a9bba95b3082a6ebe55058902bf0941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2058 : ℕ := Short.expand stream stride rawCell2343
def rawCell2344 : ℕ := by
  run_tac
    let w := short (thin 28 0x9e59510952960625e14a1499189646e85546dca539594f2d02b0eec534cd8ad39714777528a6105085890b3f094d7d729a19fae02f75bc0e20f38ad52293acc4bf599dfebb166d6628dad16d7529fd6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2059 : ℕ := Short.expand stream stride rawCell2344
def rawCell2345 : ℕ := by
  run_tac
    let w := short (thin 40 0x626d60c5faa98a75c3196b7641d5432f29ced659246cbd4d4946ae12c947e54a934b24fe9709e32b56025cabbca291e97cad72bd6865b2dc4b0941946ba32b567a5c5084a864795b4152f5e7a53269ca34ae94c9bd2c925e5bcb84a956e9771132895125143e4ab902942aa928e2ee559a1141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2060 : ℕ := Short.expand stream stride rawCell2345
def rawCell2346 : ℕ := by
  run_tac
    let w := short (thin 40 0x8d99612692aa3c25c4f2cb79ca95458929d7be59393cbd751946ec52c9f3654c034b27c3970eb72b60e65cc114a21882bcff92be12a5b43acb01d52870312b62125c14a14891895a5c8575898a312b94321f28c4585487bcabb941492d92b6d28508cd8a13a514b77528261050dd7ca58b1201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2061 : ℕ := Short.expand stream stride rawCell2346
def rawCell2347 : ℕ := by
  run_tac
    let w := short (thin 40 0x7cd9610952aa0625c14a15791895522f29cdd0a90d095d1ba28636e549944a490e9522572b0458535ca0ac96c94272b2bc5a053ddd8ab19b15072e286eea534c20ac0b12087e129afae57433f53061ea381740c17baca0710b9d16a912bd7620fa8852751097eab3bfd422cda8c51b55adaea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2062 : ℕ := Short.expand stream stride rawCell2347
def rawCell2348 : ℕ := by
  run_tac
    let w := short (thin 10 0x22125195894e3082b2ebe54c2bb5d45ea1a0f7d6a2cdae851b509f2ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2063 : ℕ := Short.expand stream stride rawCell2348
def rawCell2349 : ℕ := by
  run_tac
    let w := short (thin 10 0x20625196814e7752b261054c2e35d0946ba8bd42a77fae859b508a36a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2064 : ℕ := Short.expand stream stride rawCell2349
def rawCell2350 : ℕ := by
  run_tac
    let w := short (thin 28 0x8f0950ff9294754ae40c4a98849653292d56e8a537914f6ed2b05a0534ac4ad09620772e28adf2509dd4ab18414d75f29a0dbae02e35b8576af128d5317a84c3df599c1ebb172d6673fad0eff528b36a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2065 : ℕ := Short.expand stream stride rawCell2350
def rawCell2351 : ℕ := by
  run_tac
    let w := short (thin 40 0x762960ff92a8754ac40c4b788495499729e6525904f15d145286b745486dca48e11521472b0c165348b0ac8f79426f22bcdda53cb40ab15895012c406e5c535be4ac3ba94830829aebe5741b7533fa2037e640c171ac82bb5b85eea981c43610da8a2f50107beab383d422e5a8ce7f559dfea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2066 : ℕ := Short.expand stream stride rawCell2351
def rawCell2352 : ℕ := by
  run_tac
    let w := short (thin 10 0x23c251bfe4ae8189731092cd82cad16815a2b12aaeea568c20a0baf941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2067 : ℕ := Short.expand stream stride rawCell2352
def rawCell2353 : ℕ := by
  run_tac
    let w := short (thin 10 0x754a1b7694e72e2b2df254cd8b5d0876ba15fd6a707ae85cb509cfea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2068 : ℕ := Short.expand stream stride rawCell2353
def rawCell2354 : ℕ := by
  run_tac
    let w := short (thin 35 0x47f50983f5e317ea4629d76c65ad9907568cbcb53b595491b2a95c25aa7f4b858094aaef28a47a59ab5ca95a1970b712c65065a2e8ca259e95942129991e55d054ab79e94efa32e25c25dab74b3889968a072e142658c7ccae5449570f92ae40a5e2aa4a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2069 : ℕ := Short.expand stream stride rawCell2354
def rawCell2355 : ℕ := by
  run_tac
    let w := short (thin 35 0xdf5a8a4565e49a4a48f09773cb2da72a569624b55ef954e4f2a9d8a5abe1cb883994b045288620a9bfe4a984a9710eb2c4754aa40c4a288495852851a4625597214b62628ec16561ca0ad96c9536942a85a0560ac4a8bbb14e336296e9452ddd4ae184141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2070 : ℕ := Short.expand stream stride rawCell2355
def rawCell2356 : ℕ := by
  run_tac
    let w := short (thin 35 0x11e1289d6e5e3fe4a41d52b70312da21256a65cb599495413c5296e8aa8a395822c28a3de509bc8a9b769492d02b05625444b10a3971426f9298eea518c20a5baf94b06dd4e6c5ae02f75dc0e213086d6821dae057f588946ae8bd4161efaace0f5e0b96a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2071 : ℕ := Short.expand stream stride rawCell2356
def rawCell2357 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 29)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2072 : ℕ := Short.expand stream stride rawCell2357
def rawCell2358 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2357)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2073 : ℕ := Short.expand stream stride rawCell2358
def rawCell2359 : ℕ := by
  run_tac
    let w := short (thin 10 0x21d651b6514e3362b2e9454df990d090eba386d6a293ae84bf509cf6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2074 : ℕ := Short.expand stream stride rawCell2359
def rawCell2360 : ℕ := by
  run_tac
    let w := short (thin 10 0x212a51b9594e7762b266c54dfd10d1c4eba121d6a715ae852750897ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2075 : ℕ := Short.expand stream stride rawCell2360
def rawCell2361 : ℕ := by
  run_tac
    let w := short (thin 28 0x934950310515ff25e4254a987596537b2d4514a505b20f6f22b0e56535b28ad3769472d028a562509dd8ab19b14d74a29a64fae1fd10bbf320f389d52243acce1b598946bb8bd4261efad0e2b528a4ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2076 : ℕ := Short.expand stream stride rawCell2361
def rawCell2362 : ℕ := by
  run_tac
    let w := short (thin 40 0x751960310529ff25c4254b78759549f729e6f65909c15d5cd28628a5486e8a48d71526312b028e53495cac90f9420b643cde453dcacab3651506ed2865a0534ac4ac3bb14833629ae94574c9f53066ea30a0d4cfe8849f990b861ea981743617da88487511c36ab128d4317a80c3df559c56a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2077 : ℕ := Short.expand stream stride rawCell2362
def rawCell2363 : ℕ := by
  run_tac
    let w := short (thin 10 0x1ff251b7914e2d02b256254c15f5d0ab6ba114d6a251aea2f50087bea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2078 : ℕ := Short.expand stream stride rawCell2363
def rawCell2364 : ℕ := by
  run_tac
    let w := short (thin 35 0x1269289f0e5e0c41447fc9770952da1d656a7dcb59bd954270528514aab1895825728a43e5082d909b7914972b2b0d94545bb4aa1681422b1298eec518cd8a5ba514b327d4e0afae030f5dc0ba130bed682adae0453589c4eae121d5670daac4a35e45ea01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2079 : ℕ := Short.expand stream stride rawCell2364
def rawCell2365 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 142)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2080 : ℕ := Short.expand stream stride rawCell2365
def rawCell2366 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2365)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2081 : ℕ := Short.expand stream stride rawCell2366
def rawCell2367 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x3a5a3ec608abbd913b5c6870de8eef5451f228289f0568000000000000000000000000000000000,1), (0x16001c0,2), (0x6014a82a03940f02a6f00c17b83d168000073aea1fb506315e78bca000002c00000000000000000,3), (0x86f374697368160ba44600f600016005800000000004007800283a000000000000100000040c2017,4), (0x1a504282b2a14740537a15db79c26ae54ae7ac7a3ce8992a3647097cbc0a1001c03c3d0eb2a066b4,5), (0x2d800efa80000007800093c000032b2822461f16ddd55e21e37a2900c9978b793578b08b47c8e5f5,6), (0x59c632b039b6e8e0ca16bca85f5800849ea5da7695c000000062800244140268073c1a4bc0723486,7), (0x5c801869f1bd0ef7f4f7272b95863e36b158850284ae2db737023a22f679b783d215ea4a5f94bbaa,8), (0x7a90024c00901a28f129078fcca405002c000a2000019,9), (0x800000000000000000000000000000000000000000000000000000000000000000000,10), (0x1005c4a95505a00ac48030340002e000bd00000000000,11), (0x41d0f9257b2c6541d46e497c10f927cb1dab4ddad1fdeef4011540500000000000000003c0058000,13), (0x38431501b626a12f6de41261b01f52cbb6ab857d480c33e3b22d2f90b9a28e8b82fa873864f5a5af,14), (0x124a45b53b19a94f5ed421276a2ca81bf9c453408065066fa2b99e06000e00c0007400000c000000,15), (0x1811052ae0342720352a82056ca727abd74ddde91a96917b13d1fda10343d4acbb1b33a4d929b12,16), (0x5dd5d78dd6cc4d17991db2a9b007494023715d4c22ea7cf5fa7b8d040291cf012602d559eeb3838c,17), (0xeb8175033e02160b48e0ae5501501ec94514755d0023dbc249427b693ef053bda080431a4b484ef3,18), (0xb5814c9009a4c12c81720380bb801b02f4fb74003800c0452005811502eb0442053957008b506580,19), (0xd40bf40a04d40482a018080193a4d5c481fa39b792335121a1cdd8ba1a82406dca4fcab00,20), (0x31c10025c0a80e60481200252e61004d41c05b801dc01042c0601c089c0b915e6afa000001a582e0,21), (0x28eb2200510c1b67c5e483cd261977f6819adc00b8a6005ae00694007b809825603760cb81d00220,22), (0x2f967d817ccb312f02cd3766331b0c8f1d90b7856b536c4f3e3c7804812893e83603805b7bd26c32,23), (0x60280801e5d0140c400005800000000000000000000000000000000003bc03a60ebb336ecb869810,24), (0xeabb324c004fa7e7e28f883600000f0000002c56ef82f88000000000000000060d801c95c17002cf,25), (0x917dd37717814c000018502f606c00000000000000000001afd51e0160ef092a88812001c49002ed,26), (0x572a69ea61b2153e0bbaf604dbbb24d02422e6e306c04d878e5db4de281a7d41a170f38613a3be05,27), (0xf025b2068b0030601b81edc162aec6b05040ce04407503e83d8331c746851,28), (0xb04c58221b3d9b104cbe8eaeba32d54d222f4e1059a684ebc6ba07c792fd2b8bef0411049dee4000,29), (0xf2690eb8ca3e051faea90bdea139bf5c,30), (0xa966b025725dcda2dee2ad38aaade2343b6738f9d9229590f6880000000000000000000000000000,31), (0x5e80002400000000501503b000000000000000000000000000ccf60e1d7d81ab4ce8fa6e8a4,32), (0x19380005341db290c000000000001000066c000160001c100000c0000ae420280000000000000,33), (0x31000055000025700000c8000ed4000380005e20680007300006800002e0000d1e0000018000370d,34), (0x5f8864edda8000000000001b00004e0000a6000001c60280002804d01c00010d00005e0000,35), (0x4c08821261bc15001a0cef1ba000100380ac800ef5eb2529d100000000000000000000000000000,36)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v285 : ℕ := Short.expand stream stride rawCell2367
def rawCell2368 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2367)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2082 : ℕ := Short.expand stream stride rawCell2368
def rawCell2369 : ℕ := by
  run_tac
    let w := short (thin 10 0x16ea5199814e9bd9733eb2cd0150d43221a86042b0c486953100c23a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2083 : ℕ := Short.expand stream stride rawCell2369
def rawCell2370 : ℕ := by
  run_tac
    let w := short (thin 10 0xcc0a19346ae8644330c084e25dad1ebc1a3ae82a60f06a3d9a0992c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2084 : ℕ := Short.expand stream stride rawCell2370
def rawCell2371 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2110)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2085 : ℕ := Short.expand stream stride rawCell2371
def rawCell2372 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2113)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2086 : ℕ := Short.expand stream stride rawCell2372
def rawCell2373 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2116)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2087 : ℕ := Short.expand stream stride rawCell2373
def rawCell2374 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x58000000000000000000000000000,36), (0xb2e5809,37)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v286 : ℕ := Short.expand stream stride rawCell2374
def rawCell2375 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 694)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2088 : ℕ := Short.expand stream stride rawCell2375
def rawCell2376 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 489)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2089 : ℕ := Short.expand stream stride rawCell2376
def rawCell2377 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 693)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2090 : ℕ := Short.expand stream stride rawCell2377
def rawCell2378 : ℕ := by
  run_tac
    let w := short (thin 10 0x24d2518c414e84a9730eb2cc51cad39595a6ca2aaeec568cd8a0ba5141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2091 : ℕ := Short.expand stream stride rawCell2378
def rawCell2379 : ℕ := by
  run_tac
    let w := short (thin 10 0x620a185b20e72b2b2d9454c2cf5d1ceeba3c3d6a713ae8487509c36a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2092 : ℕ := Short.expand stream stride rawCell2379
def rawCell2380 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 145)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2093 : ℕ := Short.expand stream stride rawCell2380
def rawCell2381 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2380)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2094 : ℕ := Short.expand stream stride rawCell2381
def rawCell2382 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 147)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2095 : ℕ := Short.expand stream stride rawCell2382
def rawCell2383 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2382)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2096 : ℕ := Short.expand stream stride rawCell2383
def rawCell2384 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 149)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2097 : ℕ := Short.expand stream stride rawCell2384
def rawCell2385 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2384)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2098 : ℕ := Short.expand stream stride rawCell2385
def wireM15R6S0 : ℕ × ℕ := by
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
    let x ← collect [710, 707, 705, 703, 701, 694]
    let y ← collect [2206, 2237, 2242, 2247, 2254, 2375]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM15R6S0 : Bundle.Follows s 1024 wireM15R6S0.1 wireM15R6S0.2 :=
  Bundle.follow readyGate6 (by decide +kernel) (by decide +kernel)

def wireM15R9S0 : ℕ × ℕ := by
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
    let x ← collect [703, 701, 694, 693]
    let y ← collect [2208, 2217, 2327, 2377]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM15R9S0 : Bundle.Follows s 32768 wireM15R9S0.1 wireM15R9S0.2 :=
  Bundle.follow readyGate9 (by decide +kernel) (by decide +kernel)

def wireM15R12S0 : ℕ × ℕ := by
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
    let x ← collect [690, 696, 688, 687, 686]
    let y ← collect [2209, 2218, 2238, 2243, 2248]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM15R12S0 : Bundle.Follows s 1048576 wireM15R12S0.1 wireM15R12S0.2 :=
  Bundle.follow readyGate12 (by decide +kernel) (by decide +kernel)

def wireM15R21S0 : ℕ × ℕ := by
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
    let x ← collect [2210, 2214, 2219, 2223, 2229, 2234, 2239, 2244, 2249, 2258, 2265, 2262]
    let y ← collect [2211, 2215, 2220, 2224, 2230, 2235, 2240, 2245, 2250, 2259, 2266, 2267]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM15R21S0 : Bundle.Follows s 34359738368 wireM15R21S0.1 wireM15R21S0.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

def wireM15R21S1 : ℕ × ℕ := by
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
    let x ← collect [2271, 2276, 2280, 2298, 596, 609, 244, 247, 297, 2367, 489]
    let y ← collect [2272, 2277, 2281, 2299, 2328, 2330, 2331, 2332, 2333, 2368, 2376]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM15R21S1 : Bundle.Follows s 34359738368 wireM15R21S1.1 wireM15R21S1.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

def wireM15R3S0 : ℕ × ℕ := by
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
    let x ← collect [718, 710, 707, 705, 703, 701]
    let y ← collect [2213, 2222, 2252, 2257, 2269, 2274]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM15R3S0 : Bundle.Follows s 32 wireM15R3S0.1 wireM15R3S0.2 :=
  Bundle.follow readyGate3 (by decide +kernel) (by decide +kernel)

def wireM15R0S0 : ℕ × ℕ := by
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
    let x ← collect [718, 710, 707, 705, 703, 701]
    let y ← collect [2227, 2232, 2261, 2263, 2279, 2290]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM15R0S0 : Bundle.Follows s 1 wireM15R0S0.1 wireM15R0S0.2 :=
  Bundle.follow readyGate0 (by decide +kernel) (by decide +kernel)

def wireM15R18S0 : ℕ × ℕ := by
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
    let x ← collect [1579, 1623, 29, 2357, 142, 2365, 2110, 2113, 2116, 145, 2380, 147]
    let y ← collect [2318, 2325, 2357, 2358, 2365, 2366, 2371, 2372, 2373, 2380, 2381, 2382]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM15R18S0 : Bundle.Follows s 1073741824 wireM15R18S0.1 wireM15R18S0.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

def wireM15R18S1 : ℕ × ℕ := by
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
    let x ← collect [2382, 149, 2384]
    let y ← collect [2383, 2384, 2385]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM15R18S1 : Bundle.Follows s 1073741824 wireM15R18S1.1 wireM15R18S1.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

lemma p250 : Good s v250 := Short.verify (d:=stride) hs stream_ok v250 [] (Packet.add 15 q1954 (Packet.add 16 p248 (partial_zero s))) (by decide +kernel)
lemma q1955 : Good s t1955 := Bundle.recover ready fiveMask_ok wiredM15R6S0 0 (by decide) t1955 p104 (by decide +kernel) (by decide +kernel)
lemma p251 : Good s v251 := Short.verify (d:=stride) hs stream_ok v251 [(0x46b0669408d1aebf48ec07c0666aac828b1661961b6ba8b44ed92b3b5a25c033000000000000000,packedGroup1), (0xa00040,packedGroup2), (0x5c17d82808b8090164000013a8037f000046ebb961e8c9f33b235206c0000000000000000000000,packedGroup3), (0xd0727618ce81803d52e041e0001600240000000002c007b40182200000e003c0014000000092c1a,group4), (0x6a3a154d18ed3636dd715b97388bb55f96719253d76b938dbaf31e159005c00080826eb2d8c0182a,group5), (0x42c60df4a000800d00004ec00000baa80b8193b3b21361f2ea0aaad6e49d0eebcea516a3183ce872,group6), (0x5b9311f2896b516aca6038dbb0d4002831b8aeb26bc945dbafb0800d901404fa0bf811111f4e56ab,group7), (0xe8c030eb97741f0f32682f5a3735409013a701128a3480f391a9cb289c94343d7050c5b475964e36,group8), (0x2e0c0b3c00902891d25605512a740a000c00012000016,group9), (0xd000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x38188cca800290ddcba0583a0002a0010160000000000,group11), (0x638c36f937012220280d07649f593894a2ea5ec5247c43ec1474c060000000000000000300080000,group13), (0xe6dcc28341f53a4b08014f258546f663c94d0f0f553432cd8104180d5a0a2467e603dd002d7523d8,group14), (0x1a5d78a49549083bcbc3215dab4a0f8812e612da64e6a68e90944c04800a0780006400001e000000,group15), (0x22870230a074dd68341702af824d5e790d2d757ccb423b5356c1a18e9bed0c716b9cd19718684c7,group16), (0x25918b1f740f0fa063d593aa7974b8626fe05ef943a24e025c41f26019665805d01b8146dcd83a7,group17), (0x78c13782b701400a72c08597912008443853010521ed70742173a953096aeb3de293ae0595ca751a,group18), (0xb1803304fcddc14b004b068035000b06b8c1e80098010051000280fe82a307380aa2db0474c022a0,group19), (0x4eb6305b00f64100280088240c8123af2fd321e8815b9d16d27e4b83d480841cb195e16083b996e0,group20), (0xc200806c80081490441b783246d0c08e818056a01bc0e03980181605f8025ca3ded90005c14301e8,group21), (0x1800326c004fc00120904aa0a81bd00160ab81e00840,group22), (0xd8000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0xe00e03034cd032018800000000000000000000000000000000000000036000120010000000000000,group24), (0x93c8d24dc9000000000000000003000001176800000c5,group25), (0x35f30f73cd3acdebe8bc90b4ea6df5e023a1be880280000000000000000000000000000000000000,group27), (0x65f7d65444b00000000a0400002ca004c004000798a1559400044007000002d60000a28077d5f344,group28), (0x2a51342ee0ee24127b96dbc24bdaeaa662f2b552645ad36906724c95948ad160,group29), (0x4f3b38ca0d91f773050992ef03902c1f209f533450d45908ca800000000000000000000000000000,group31), (0x6f80003920000000481d02a40a1770e11e37d67492ee5646e075f40ef665b414e7f3bc74652,group32), (0xf00002612252f01000000000007400059c000180003750001aa000049ce6c80000000000000,group33)] (Packet.add 22 q1955 (Packet.add 9 q1952 (Packet.add 7 q1944 (Packet.add 17 q1937 (Packet.add 16 q1938 (Packet.add 2 p239 (Packet.add 13 p241 (Packet.add 20 q1945 (Packet.add 30 p243 (Packet.add 10 p245 (Packet.add 8 p247 (Packet.add 1 p249 (partial_zero s))))))))))))) (by decide +kernel)
lemma q1956 : Good s t1956 := Bundle.recover ready fiveMask_ok wiredM15R9S0 0 (by decide) t1956 p101 (by decide +kernel) (by decide +kernel)
lemma q1957 : Good s t1957 := Bundle.recover ready fiveMask_ok wiredM15R12S0 0 (by decide) t1957 q591 (by decide +kernel) (by decide +kernel)
lemma p252 : Good s v252 := Short.verify (d:=stride) hs stream_ok v252 [(0x217c26e80615c41e0b90344d72f5d86c6fb96553982110000000000000000000000000000000000,packedGroup1), (0x200180,packedGroup2), (0x6c026016082005063c803c0fa039d28000f1d2ea5e5d844572cdc2a700001800000000000000000,packedGroup3), (0x354a4d6064801c0a68d8001e0001c005400000000012007b80c81c000017001e00380000200a5418,group4), (0x7f1b6285253067e41c737688079637551cc5b8d443af6497b9f31e1d7003f0014656265725a064d8,group5), (0xec3c012a8002c0098000c2c00002bca8255b8b8124274b00695ca35ce11072aa684f94ef383a0cbd,group6), (0xedba7138e9a1b55ae74ff49d8b0400b1eef78d8cd546f805d30a0008c81505a20f041d7803cb58c4,group7), (0x6941b00c529faddb32ac198e6ae9a75af6f6ef6273dd178048207b5304b7dee6df488a62adc9f295,group8), (0x35340e4000b03b1dac3103fd8d2c0a002c0048a000012,group9), (0x6800000000000000000000000000000000000000000000000000000000000000000000,group10), (0x183d9677c07c2031d240883a000020022e90000000000,group11), (0x4626f2985d1136a0430c97180300d41cdfd6ee191071a090045e8050000000000000000380090000,group13), (0x5f04438024e14c4eaf363ba5a5e5326332181e13df23be77a2f0ab2dec9e4575db3a987d6e7301c2,group14), (0x59070eddac21add43240ce3772f329e76c32a83389dd46d1a08b2c0f00040180005c00002a000000,group15), (0x4ab205e350048e781f1483976d72a6f33501924c940cef4be7b94194ab38a49a40fdd10e1ca5476,group16), (0xa29a198b905e4f8f31624ab15af161702d19b0c73be455089a4eb1598174d64112024e13194303a5,group17), (0xda81ed02ea03f00c4aa04f8b97c81ac2e26e9c37d9c90558650963c7f6c5e430b58430b139ca6bb5,group18), (0x1080ae4bbb19c0a502d40781c4800c010cb2e8005800202ce00541aa007d015a062ec70016a05900,group19), (0x24a01a01905e80c808090116f096c9e4bacf78e502062826113272526236ba287eea24a420,group20), (0x2540904f80200bc0601d60367abc2000c0304f40a9c1407b00281e00c8001dd7a16b200001588260,group21), (0xdb8002ec000010007acc06a607039706d20cf80103dc0,group22), (0x28000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0x481404800a301e0a2c0000000000000000000000000000000000000002c000360040000000000000,group24), (0x59168e92d0000000000000000003a000010a6400000a9,group25), (0x59a93c2b1d93d7836c8a13b6580d975035bab2190200000000000000000000000000000000000000,group27), (0x10060000720005000b800b019a0cc4000600008000001e00016e99c717ab7c,group28), (0x1d3d8c9e20d13daf9e9b5eb4b0c01dc32f9084fdf34d2c63cba5399da17a7000,group29), (0x568d41312bdb94374c48e072ee4952429bca328135c5ea95f2080000000000000000000000000000,group31), (0x4dc0004000000000240f0184000000000000000000000000005692074524f4cd762a2a2aa40,group32), (0x90000081395381a400000000000500002de0000400024a0000148000db5d2e00000000000000,group33)] (Packet.add 19 q1956 (Packet.add 12 q1957 (Packet.add 12 q1953 (Packet.add 11 q1948 (Packet.add 7 q1944 (Packet.add 12 q1937 (Packet.add 24 q1938 (Packet.add 21 p239 (Packet.add 25 p241 (Packet.add 8 q1945 (Packet.add 29 p243 (Packet.add 5 p245 (Packet.add 21 p247 (Packet.add 13 p249 (Packet.add 8 p251 (partial_zero s)))))))))))))))) (by decide +kernel)
lemma q1958 : Good s t1958 := Bundle.recover ready fiveMask_ok wiredM15R21S0 0 (by decide) t1958 p252 (by decide +kernel) (by decide +kernel)
lemma p253 : Good s v253 := Short.verify (d:=stride) hs stream_ok v253 [] (Packet.add 10 q1958 (Packet.add 21 p250 (partial_zero s))) (by decide +kernel)
lemma q1959 : Good s t1959 := Bundle.recover ready fiveMask_ok wiredM15R3S0 0 (by decide) t1959 p106 (by decide +kernel) (by decide +kernel)
lemma p254 : Good s v254 := Short.verify (d:=stride) hs stream_ok v254 [(0xd8639a606a61b88bc2785f470d4fe32f7dbe7ea33107df5ab83816d2b6ac660a3c7ce540000000,packedGroup1), (0x200360,packedGroup2), (0xc10c00a0bac0b00ba500009f013e8800039513b233a6c0ec86cf13140003c00000000000000000,packedGroup3), (0xd63b4e2700f01c07e04c06d600000001000000000036006580681800000c002c005800001a0c200d,group4), (0xb571b680cc52833ab85b1ac669865ed8d1962432b0f80344d6b169174c14a8010109d139cc904c1c,group5), (0x8e080ecdc00780010400a9000002cde8259669318c11224561707a0f4f6fc8afb6f4322ac6526127,group6), (0x25d95e0baad99876429468a18d7000d7475558b61babdedd430ac00c641603560a880da950da4379,group7), (0x4ec05a15baab2fc22d05cf284eaae04c735570592d72eb1c8deaeb3c06fa5549ef3a6ef02133a21a,group8), (0x78140b340000122de8eb05f4d2400f003c0019a000004,group9), (0x5000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x2b7e2ad6003ca3b9c000220003c0073d00000000000,group11), (0x943a319c2f5e1eb32f371f3a22f6a15ead7d100c8a8ade081c180100000000000000000040070000,group13), (0x64b65300c0abc15ab4b1e38079268739d012a5e8d733186294b4a29eeb0f887cc5a2f961f3df5755,group14), (0x549ed8944a818719621c47361207c345417bd4437d22b2d4bd8f4c0a80060580000400002a000000,group15), (0xc6a01e0f019418034dd0165186ae361b26be6bf14c1865fb5eafb535b2f3ceb5c00a0221cf5731,group16), (0x704812f2fb5c5c8118b4737c599edd75f715c0955a833a6c18b7ba73011b59011a80e615d1cd0197,group17), (0xc008e005701060cf600aa8b02ac09695891a13da78a8e6dde79aea466fc98e1104988953710867b,group18), (0x80c0a980843bc15e838701c16c00180762ed040070017074e006c122035207840ad9de0502002080,group19), (0x160057a03e41103420a81e0a83a3ea6e2f7878be9c7d01a46c1efc294662099c5d29bb719e80e0,group20), (0xf381800c60e82dc040103802fa73a092811002c0910080234080080bac10bdf15262a000012e807a,group21), (0xe680094a0000380023da03fc0180f905fc0c301301640,group22), (0xe0000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0x100c048000980606b000000000000000000000000000000000000000022000200030000000000000,group24), (0xb9362de699000000000000000000e00000f5f800001ec,group25), (0x35f30f73cd3acdebe8bc90b4ea6df5e023a1be880280000000000000000000000000000000000000,group27), (0xd02e68d7092834a6841b05c0006dc00500038000be24d2040004c007000004d60002a28077d5f344,group28), (0x6d6149563ce4cb855032a18d3d61b9c60e660c463593330a59ae74d3ba675cf2,group29), (0xf4150f2c1c1a1fdf448aa8a05c61bc95dedd8e51a01fd906eb600000000000000000000000000000,group31), (0xc00005a49c711301365070a06ac8f1ee150021be00d1600006840027665b402f7f3bc74dfb,group32), (0x11e8000d28aa93578000000000004400030a00016000126000145800078efaf00e00000000000,group33)] (Packet.add 28 q1959 (Packet.add 3 q1956 (Packet.add 25 q1953 (Packet.add 11 q1948 (Packet.add 17 q1944 (Packet.add 6 q1937 (Packet.add 9 q1938 (Packet.add 12 p239 (Packet.add 2 p241 (Packet.add 28 q1945 (Packet.add 6 p243 (Packet.add 25 p245 (Packet.add 19 p247 (Packet.add 27 p249 (Packet.add 30 p251 (Packet.add 12 p252 (partial_zero s))))))))))))))))) (by decide +kernel)
lemma q1960 : Good s t1960 := Bundle.recover ready fiveMask_ok wiredM15R21S0 5 (by decide) t1960 p254 (by decide +kernel) (by decide +kernel)
lemma p255 : Good s v255 := Short.verify (d:=stride) hs stream_ok v255 [] (Packet.add 23 q1960 (Packet.add 8 p253 (partial_zero s))) (by decide +kernel)
lemma q1961 : Good s t1961 := Bundle.recover ready fiveMask_ok wiredM15R9S0 5 (by decide) t1961 p100 (by decide +kernel) (by decide +kernel)
lemma q1962 : Good s t1962 := Bundle.recover ready fiveMask_ok wiredM15R12S0 5 (by decide) t1962 q596 (by decide +kernel) (by decide +kernel)
lemma p256 : Good s v256 := Short.verify (d:=stride) hs stream_ok v256 [(0x102c72a60f3441c5cdae4b2dd8ba231611404130ecd870000000000000000000000000000000000,packedGroup1), (0x800240,packedGroup2), (0x5c1e70220948040522a040066016a800007c16341250e3dc9ba01af280005400000000000000000,packedGroup3), (0xa4229d75ba1012075f5600d40002c000c0000000002e001a60b01400001e0038006c00002a048000,group4), (0xdc9d2195b4ace175f4e3a5f96d1b78b02e14a9d098327a6a4262cd38c4197001e7649715b500686a,group5), (0x6cc601182005000900000dc00001b5882ebf69b513a89b71538f3291a4f453170b458c1cf60d1ee4,group6), (0x7edafb656e9045aad7b30ac665a400f06a42ca762c04aaafd798c0069c01060e033009820a975c14,group7), (0xa5c1db0ce2309475b4a2cb80ec219aae03420270936a354a01e9f6b505e55c35cad07e383a5c5625,group8), (0xdf3603d800301508c62801ecc50c06002200456000003,group9), (0xd000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x203c8d5e0d3b688383c0500a00000007a670000000000,group11), (0x7340ed48e0e3a1af1021a8ef7420c347bad5e8bbe3174424078b80900000000000000006000c0000,group13), (0x39969382dce0ce64179b41b8d9d4b0907a6ca4736df025d4e2802a56949b8086d1d302a536d301e5,group14), (0x1312cd63451c6b46aaed70048288b81957ce8c85136f2235ab08fa0400180540005400003c000000,group15), (0x5a700561305da3c01e2d8309a61b4de35436b43ed76b0a74e36b6a64fc124ed2e2b01bd9039a65d,group16), (0xd53975daacc5144118b69bbc38d6a399cac244ac6e37abe99442081700652541ec81979f1bb5031d,group17), (0x13812c000c067a01d100dafa728c025095942809d6de481a42122e36c41ec890b6855aade3eaada8,group18), (0x3601235b367e8191808806c149000303a0f570004801702f4001803700d60250048c400316606500,group19), (0x61403240401440d80e0b026c9d78840937b471db65b8bafc37643640af97f8b8ec2b01a0c0,group20), (0xf781700720c029e05c0b2802f189805dc08024004241e03c00182c0a701869c0921ba00000bb0280,group21), (0xae80051ca0067a0054b90486030255066e0a9404027c0,group22), (0xf0000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0x68360300b1182804d80000000000000000000000000000000000000001a0002a0060000000000000,group24), (0x6f85b5a5fa000000000000000000200001cb9800003d6,group25), (0x14bba57959bb84a94d9e32e6f8a4a7f02130962d0600000000000000000000000000000000000000,group27), (0x30640001c2004400d00005029bae4000740070000005c00022bd553477a76,group28), (0x78ec32ce38c8797b83a3030bd24039c59896d0a8dea62de9143477136f6d9400,group29), (0xa1bdea830eea6dc73e94e09dbbd32b55685b02e145e6761032a00000000000000000000000000000,group31), (0x9d400028000000000c1a014000000000000000000000000000c5d806536ce6a272fa9e7f994,group32), (0xb5000009e4c21361000000000005c0002240003800029c00019e000003f3ba80000000000000,group33)] (Packet.join (Packet.add 20 q1961 (Packet.add 11 q1962 (Packet.add 22 q1957 (Packet.add 26 q1953 (Packet.add 6 q1948 (Packet.add 24 q1944 (Packet.add 1 q1937 (Packet.add 30 q1938 (Packet.add 6 p239 (Packet.add 20 p241 (Packet.add 12 q1945 (Packet.add 30 p243 (Packet.add 19 p245 (Packet.add 16 p247 (Packet.add 15 p249 (Packet.add 13 p251 (partial_zero s))))))))))))))))) (Packet.add 1 p252 (Packet.add 10 p254 (partial_zero s)))) (by decide +kernel)
lemma q1963 : Good s t1963 := Bundle.recover ready fiveMask_ok wiredM15R21S0 10 (by decide) t1963 p256 (by decide +kernel) (by decide +kernel)
lemma p257 : Good s v257 := Short.verify (d:=stride) hs stream_ok v257 [] (Packet.add 11 q1963 (Packet.add 20 p255 (partial_zero s))) (by decide +kernel)
lemma q1964 : Good s t1964 := Bundle.recover ready fiveMask_ok wiredM15R3S0 5 (by decide) t1964 p104 (by decide +kernel) (by decide +kernel)
lemma p258 : Good s v258 := Short.verify (d:=stride) hs stream_ok v258 [(0x59e2517609db40cc1d4d111b0dce8e56f4b19129434a1296e1e25636470637a06246aa200000000,packedGroup1), (0x700200,packedGroup2), (0x6005282c02d4030155b0481c10216e00001994938934a47d5ea76d5c80002c00000000000000000,packedGroup3), (0x88afab280d202806d0c7014e0002800400000000002e002140980000000c002e006c00000e042c1e,group4), (0xb0ca920adce643bb710bd45336f61179a2f59d95ea69cbe6bd53626bac0170013c02094bb170225b,group5), (0x109e0f5620078009c40092800001b898347d2f8314e8640cd4aa6a2b553e82afab279b7728cb31e9,group6), (0xeca7095567700631d37a83a7be0c004d6b504231622f4af795814000d81300160d700c9c1e5e2ede,group7), (0x1d4058d00c18334644422573b23ada2e10bc3a051a5f74ecae7459176e0861e8b0345ae8dacc69d8,group8), (0xe01e0bf8001808cf22f00509070801000e006f8000016,group9), (0x2000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x283386ecca2dcd72f480b0180000e001dbc0000000000,group11), (0x2ce600819833868b6a10b484e1c6d86ca2a982ec2b9ee6c0096ec020000000000000000100078000,group13), (0x81b98782ac4086be11b7360bab5ce3188cd5568ff56ef7979aa60b239825185fa4db9b0d24dbbed8,group14), (0x218acec6589a2072d704590c8726c7024c049a437f5a75ce93b92409000f04400078000036000000,group15), (0x7135062e403ad6502ef000e3619c1dbd6547666cc15e31cabf3fcae04ca7ed2d4aa22c9065eaa49,group16), (0x7ab0e5a9a47ad6f08abae046a015d2296fa70030e30043c8e55d067b808b7f805b01d2b708e80383,group17), (0x18807a001e02060ddfc0d4ede4bc121493a1599c38633573a4f1f5353f9a23afe4292b2d852a4844,group18), (0x5d4046c8d7bc410d018b000185001407331180009000103e0003807402bb074e07a8550366d07b40,group19), (0x30007ae0ba805074001004040204a647c0ee125637b2bcf368844f1c311640807770f16c4c5880,group20), (0xb580e026004032d04c06e81245a8406340a008005480d02c8000180c8414bd5de9cf60000063033a,group21), (0x1040049ac00202000dba05620381f7028a08f01401c80,group22), (0xb8000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0xb00a04805538300c900000000000000000000000000000000000000000c0000c0044000000000000,group24), (0x54bad3870300000000000000000040000097cc0000020,group25), (0x3871d2308a1c8e40d16cade866c04960334989be0580000000000000000000000000000000000000,group27), (0xecc6fae15d282299180505400015e003c00f0008542a806c00018001000004640001d7eee089328f,group28), (0xdb97c8ad080f4ebad24379543dd2b85cf3ce611cc75ec4c60f628bd3af8389b,group29), (0xee9707f71d67b6ed69a500bc67751020e95eddd989e0ec9c07e00000000000000000000000000000,group31), (0xae8000507a3dfda0601604520264a15694204abda8228e4c0075aa0da22b2f75b1310c365ed,group32), (0x13700004293326b2900000000000340005a00003800026d0000858000f773ce83200000000000,group33)] (Packet.join (Packet.add 6 q1964 (Packet.add 25 q1961 (Packet.add 16 q1957 (Packet.add 2 q1953 (Packet.add 3 q1948 (Packet.add 26 q1944 (Packet.add 29 q1937 (Packet.add 7 q1938 (Packet.add 12 p239 (Packet.add 19 p241 (Packet.add 2 q1945 (Packet.add 4 p243 (Packet.add 10 p245 (Packet.add 14 p247 (Packet.add 14 p249 (Packet.add 17 p251 (partial_zero s))))))))))))))))) (Packet.add 21 p252 (Packet.add 23 p254 (Packet.add 12 p256 (partial_zero s))))) (by decide +kernel)
lemma q1965 : Good s t1965 := Bundle.recover ready fiveMask_ok wiredM15R21S0 15 (by decide) t1965 p258 (by decide +kernel) (by decide +kernel)
lemma q1966 : Good s t1966 := shift hs t1966 35469131776 0x132a0074e500030023330057d7000e00238100583a00190023da00585e0013003ce20031a5001a003939003202001a0039760032040015003d5f003333001a0039c00032ea0001003d690033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p259 : Good s v259 := Short.verify (d:=stride) hs stream_ok v259 [] (Packet.add 11 q1965 (Packet.add 20 p257 (Packet.add 25 q1966 (partial_zero s)))) (by decide +kernel)
lemma q1967 : Good s t1967 := Bundle.recover ready fiveMask_ok wiredM15R0S0 0 (by decide) t1967 p106 (by decide +kernel) (by decide +kernel)
lemma q1968 : Good s t1968 := shift hs t1968 1109393408 0x122a0074e5000300165e0057d7000e0016ed00583a00190016ec00585e0013002b010031a5001a0027a9003202001a0027700032040015002b8a003333001a0028000032ea0001002b3f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p260 : Good s v260 := Short.verify (d:=stride) hs stream_ok v260 [(0x49f9cf2e019b37ebececefb70b7c0bdc1b00ba8aef71de8dd5be230df51d6642890a92158000000,packedGroup1), (0x11000c0,packedGroup2), (0x2815f00c09ac090752c06012b807568000c96d2e28498570fb61d7dec0006400000000000000000,packedGroup3), (0x4f46fbcc87500e00b4c105320002000280000000000e0039c0882c0000120002002c00002c03bc15,group4), (0x9ada2df40a4ca534ad7244039b69a1cf1581a17853d64b82d8976f43dc14c801b228312f364050ad,group5), (0xed960f3bc005c00c14205940000020b003d327ae16009ae7738c4ee3e4a4995be6b8e8b29ab66f10,group6), (0x5af6972250a9ef0e8341c4d8254400af9b299b2a9eebbf11f554c00f641c043809980993a1de6573,group7), (0xd7006d43461a6178663177afa893adcf28e771981d7ae8ed4ef79d976f9ec3c2f9c1af93138c4c81,group8), (0xb2040a2400c825c84c6d005637d0140038003a6000009,group9), (0x5800000000000000000000000000000000000000000000000000000000000000000000,group10), (0x502da2221302995ec4c0403a000060061f20000000000,group11), (0x876a6a4c166900d8276eb3450c3f8e655f52dc46a4695998142480a0000000000000000340008000,group13), (0x11cb3503533c0c7d624cf2826c1e6c63e96b66c17904c72b9281c8ae3ef86ec18758f90ece61c2f2,group14), (0xf576ddf4ac0cd3cba751bd54734df2d368525c2f7cf226d849f09c0a80160780004c000004000000,group15), (0x7773011020348bd02ea683005042246750ace7249d214d623889d8518c073f62343abd889839871,group16), (0xad1f363f5756bd659862121fea28334ebd62eb2b6facecae183c8d0c01a2b4c1be81d99750f78311,group17), (0xbbc00a001a0016006dc007b763ec0080af4a166b82453e39f47d0c8a64aa9c42bd2e768b0f16dc7d,group18), (0x3c81ee278319811303670701a78010045ee8d8000801d01b8002c13c816c02d0025a560467b004c0,group19), (0x31d98002400540005280d0360f000df61ccaee779d06783dfbd483e7a02835b43d0afe4977cce840,group20), (0x680c001a038019070008001922ec0ebc1c04dc00081300060880000240818178cd5c000000f001d,group21), (0x49c00c8900002e0000fd06560101c6034e08dc1c02100,group22), (0x60000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0xa0340a81da9810051000000000000000000000000000000000000000004000180064000000000000,group24), (0x77399124d9000000000000000000e000007db000002a0,group25), (0x8f5c4b9eebcea37ed927a42d32fb6d38196c6ca20480000000000000000000000000000000000000,group27), (0xbb038843b8ae60703d6a050000152003c0050018183db74c00024004800002f40003b0223cfd1ec1,group28), (0x618f14efcf4c722544d347943b42f726180d055932ae91cf479171a4cbdc0e02,group29), (0x4d79eded2bd73c04195a3117b8c87cbbf820ef9de6ab47ef96880000000000000000000000000000,group31), (0xc680002af801fa706cbd046a0a072599a6a071930c02a5af80253a0a3f89a9072d9de79d0f3,group32), (0x8880000c08228a940000000000010000298000260002e30000dd0000eceeca83220000000000,group33)] (Packet.join (Packet.add 16 q1967 (Packet.add 15 q1964 (Packet.add 21 q1957 (Packet.add 10 q1953 (Packet.add 11 q1948 (Packet.add 15 q1944 (Packet.add 1 q1937 (Packet.add 12 q1938 (Packet.add 20 p241 (Packet.add 27 q1945 (Packet.add 11 p243 (Packet.add 18 p245 (Packet.add 7 p247 (Packet.add 24 p249 (Packet.add 2 p251 (Packet.add 2 p252 (partial_zero s))))))))))))))))) (Packet.add 13 p254 (Packet.add 6 p256 (Packet.add 13 p258 (Packet.add 23 q1968 (partial_zero s)))))) (by decide +kernel)
lemma q1969 : Good s t1969 := Bundle.recover ready fiveMask_ok wiredM15R21S0 20 (by decide) t1969 p260 (by decide +kernel) (by decide +kernel)
lemma p261 : Good s v261 := Short.verify (d:=stride) hs stream_ok v261 [] (Packet.add 11 q1969 (Packet.add 20 p259 (partial_zero s))) (by decide +kernel)
lemma q1970 : Good s t1970 := Bundle.recover ready fiveMask_ok wiredM15R0S0 5 (by decide) t1970 p104 (by decide +kernel) (by decide +kernel)
lemma q1971 : Good s t1971 := shift hs t1971 34362916864 0x1a6e0074e50003002d940057d7000e0029e600583a0019002ace00585e00130046380031a5001a0046cc003202001a00470800320400150046b5003333001a0041ce0032ea000100470c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p262 : Good s v262 := Short.verify (d:=stride) hs stream_ok v262 [(0x5cd51136002ce989207aa9f4eb1208975a93c4090ef03b8e67a831d9f0c3df8a72230662c000000,packedGroup1), (0x1700020,packedGroup2), (0x701a50140c081c07af000405182770000068e41b9e5c7af6d6db997680005000000000000000000,packedGroup3), (0x5eb018ddd5281e0bda6a04e00002c006800000000002001b00e00600000d001a0014000024013c1b,group4), (0x9a5b36ba7c95248a2a1b8bf7b09e017bda0d71bc25a81766e1e1bd380011a00189baf77f25100359,group5), (0x261c0bb4a004c006a9e08e8000017b0001681a162f25557393e858e9dfada0d16ebdbdb93a3aadf8,group6), (0x70c32083951e17d6bc2d54646d78003c40b56527da63501d2115c009301405a402d408772ba95937,group7), (0xd201011fc9a17b9175019f55a4a8d1d67dd32b50dc442989a872371cb7ba8e2f14efdc7e00bf33a4,group8), (0x13460c78008830600b42008ee4c005002a00146000001,group9), (0x7000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x58384e6f3e99a37f38a058380000e003f210000000000,group11), (0x628c87e5b5a077379ae9a346ea450d7f23c7329e7832bed4184780200000000000000001400b0000,group13), (0x40159d834a64deb35f55274a3ce276268e06d4373a56c4981a39d6d5f23953b91ccabd4548d8e2b6,group14), (0x2e016f2b2b34138e95a381533b3612899ae9378b1c466cd9840a560a001905800078000036000000,group15), (0x613d05e65003c910364b02234349ab8e94412d037302d5f50f2dc87245e23fcbf22bdd8a6e3f9c0,group16), (0xedb6970306972db6acfb5b24cf030f2a4ba9415b4298657820e1c64e014e42c05d02961900c302f5,group17), (0x81c00f00150006000c40038dd31400d1b2ce0263890f5ed43002115a20051820b2c216a84ce1e829,group18), (0x2d015a2965cf002902ed03817d000306a3a24000e000d03460058131828c00fa0d3b61072ef078a0,group19), (0xcd824001e00280002560a02404001bc53a781c0aa403e1bc7de0bb0afa088b0ef2417e44fcc22860,group20), (0x70130034060002048000000d242e0edc110620003c0100040a800003c1bb96b246b800000018005,group21), (0xddc00dde2000020003cf03ac0c838c00a600b01a00060,group22), (0x90000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0x1810048297380802040000000000000000000000000000000000000001200030002c000000000000,group24), (0xaefad93036000000000000000000c0000083cc000016e,group25), (0xa7cd2bcbcd9c254e4cf1d737c52537811984b160300000000000000000000000000000000000000,group27), (0x3846064c7aa18e1e580d0240005480060004801888dd7a2800014000800005ce0003956ea8a3bf2b,group28), (0x3d01457dbcbe653f5aaac6f4cb6ba5745e2eed16d8986e1b128a1967470665ac,group29), (0xb0d6bd77691c987ac02d863904b5640e8bef158226d167d47a580000000000000000000000000000,group31), (0xd140007bbc4ed3e03839078a058d790529d0186b5cfb6a6200bbb009aba6734a193d4fbf4e8,group32), (0x14e000030e26c459c0000000000060000314000260003d30001d10000c6375680b90000000000,group33)] (Packet.join (Packet.add 1 q1970 (Packet.add 30 q1971 (Packet.add 21 q1962 (Packet.add 29 q1957 (Packet.add 25 q1953 (Packet.add 1 q1948 (Packet.add 17 q1944 (Packet.add 10 q1937 (Packet.add 12 q1938 (Packet.add 18 p239 (Packet.add 15 p241 (Packet.add 3 q1945 (Packet.add 3 p243 (Packet.add 16 p245 (Packet.add 20 p247 (Packet.add 5 p249 (partial_zero s))))))))))))))))) (Packet.add 2 p251 (Packet.add 28 p252 (Packet.add 20 p254 (Packet.add 7 p256 (Packet.add 9 p258 (Packet.add 9 q1968 (Packet.add 14 p260 (partial_zero s))))))))) (by decide +kernel)
lemma q1972 : Good s t1972 := Bundle.recover ready fiveMask_ok wiredM15R21S0 25 (by decide) t1972 p262 (by decide +kernel) (by decide +kernel)
lemma p263 : Good s v263 := Short.verify (d:=stride) hs stream_ok v263 [] (Packet.add 27 q1972 (Packet.add 4 p261 (partial_zero s))) (by decide +kernel)
lemma q1973 : Good s t1973 := Bundle.recover ready fiveMask_ok wiredM15R6S0 5 (by decide) t1973 p103 (by decide +kernel) (by decide +kernel)
lemma q1974 : Good s t1974 := Bundle.recover ready fiveMask_ok wiredM15R12S0 10 (by decide) t1974 q589 (by decide +kernel) (by decide +kernel)
lemma p264 : Good s v264 := Short.verify (d:=stride) hs stream_ok v264 [(0x60b4045c0031698c35500e4274209950a7c4de6e0d466db244ac434d1b9d849b000000000000000,packedGroup1), (0xc00340,packedGroup2), (0x6403a03203901e076f203c11700cf00000f71f57d5b1ac828c26baad40002c00000000000000000,packedGroup3), (0xbd8677aa2a280207d3b9071c0002e006800000000030006680c01e0000040032004c00001a0cc80f,group4), (0x62eb06fcd4bcf7934a8202afb06e310ced20dd7c4ddade0c100000f4017c800179708d94cd05b14,group5), (0xecd00952a003400a0000f0000002a668020a857c107800f84a696fee5dde168e76aeb1d87490c7d2,group6), (0xe3e910acbc263159c3bc35ed2c1000c6e0355c73f05ed9150241400da00006c402440d72545775a5,group7), (0x6e0111c5c943ea94c426aeca6e0d1b05ea4bdaf3c64019007db09b158e65df942a8dcf8180155d9d,group8), (0x8b28090800d025e721b801e4a4d80e003a006f6000005,group9), (0xa000000000000000000000000000000000000000000000000000000000000000000000,group10), (0xb81dc3a9483e48fb47a03800000120012610000000000,group11), (0x2a618016c88c480742a162f27ae1eab2d7e8a768deb250f8007d8080000000000000000380090000,group13), (0x95d997809b5c2a242aca293a8f5a8f53a87667bb2fa955bef5ce9d502968c539af1288652123ea55,group14), (0xc66784a1b006fb181f2c7e50a10b03a974a9095481b0b855d0d5a00f000704000048000026000000,group15), (0x3b2b03388039acd00f7b80b51998dada556bcbcf0abe83457aafd71eaaedb187b5075e02b36db7e,group16), (0x59f6378c77c1b1c366d26d41c1f60658b54e64557169400433ed174203a905410c8348aae91802f5,group17), (0x318153810900b403270041e83d341a5269c1bdad8d172280f7337d28669d136a5c0f1110c465411b,group18), (0xcdc160efde1840c902c2078062801a02a35ad4009000d03c4003419e82a7018a03a01500d2101c40,group19), (0x72b5007160e501600ce0782e080069d3bc34ae49ce752c57929e94b80964d43ab3f856f1b8605a00,group20), (0xcdc0301f807002d0741bb8291dea206cc1d04ac01881307b00e01209a01c144b640e8000c021825d,group21), (0x3380053de006ee00054500500883cc055402d40304600,group22), (0xb8120680eb58340f7800000000000000000000000000000000000000014000100010000000000000,group24), (0x4630b28e0a000000000000000000400000d0100000099,group25), (0xa2977d6db17d800000170140006980078008000c8372ebac00074004800003c00003600000000000,group28), (0x11519ca1c2bc0f012e36dd82dbab45cab14acadd4cd0acd605f4d842561e8a67,group29), (0x373601191a9111adcf856cc000000d1c85c8999b50bc000000800000000000000000000000000000,group31), (0x3e000012c00000000813062c0a835cf166387bd8d04efa546038080d80000020300000066f7,group32), (0x8e0000f28ee91f440000000000038000394000060001d100010e00001d11d580000000000000,group33)] (Packet.join (Packet.add 13 q1973 (Packet.add 18 q1974 (Packet.add 28 q1971 (Packet.add 3 q1962 (Packet.add 1 q1957 (Packet.add 24 q1953 (Packet.add 12 q1948 (Packet.add 13 q1937 (Packet.add 23 q1938 (Packet.add 17 p239 (Packet.add 15 p241 (Packet.add 2 q1945 (Packet.add 24 p243 (Packet.add 23 p245 (Packet.add 16 p247 (Packet.add 26 p249 (partial_zero s))))))))))))))))) (Packet.add 22 p251 (Packet.add 10 p252 (Packet.add 10 p254 (Packet.add 20 p256 (Packet.add 4 p258 (Packet.add 6 q1968 (Packet.add 9 p260 (Packet.add 15 p262 (partial_zero s)))))))))) (by decide +kernel)
def cells34 : List ℕ := [rawCell2176, rawCell2177, rawCell2178, rawCell2179, rawCell2180, rawCell2181, rawCell2182, rawCell2183, rawCell2184, rawCell2185, rawCell2186, rawCell2187, rawCell2188, rawCell2189, rawCell2190, rawCell2191, rawCell2192, rawCell2193, rawCell2194, rawCell2195, rawCell2196, rawCell2197, rawCell2198, rawCell2199, rawCell2200, rawCell2201, rawCell2202, rawCell2203, rawCell2204, rawCell2205, rawCell2206, rawCell2207, rawCell2208, rawCell2209, rawCell2210, rawCell2211, rawCell2212, rawCell2213, rawCell2214, rawCell2215, rawCell2216, rawCell2217, rawCell2218, rawCell2219, rawCell2220, rawCell2221, rawCell2222, rawCell2223, rawCell2224, rawCell2225, rawCell2226, rawCell2227, rawCell2228, rawCell2229, rawCell2230, rawCell2231, rawCell2232, rawCell2233, rawCell2234, rawCell2235, rawCell2236, rawCell2237, rawCell2238, rawCell2239]
def group34 : Short.Bucket s stream stride := ⟨cells34,by decide +kernel,directPush (x:=rawCell2176) (by decide +kernel) q1937 (directPush (x:=rawCell2177) (by decide +kernel) q1938 (directPush (x:=rawCell2178) (by decide +kernel) p239 (directPush (x:=rawCell2179) (by decide +kernel) q1939 (directPush (x:=rawCell2180) (by decide +kernel) p240 (directPush (x:=rawCell2181) (by decide +kernel) q1940 (directPush (x:=rawCell2182) (by decide +kernel) p241 (directPush (x:=rawCell2183) (by decide +kernel) q1941 (directPush (x:=rawCell2184) (by decide +kernel) q1942 (directPush (x:=rawCell2185) (by decide +kernel) p242 (directPush (x:=rawCell2186) (by decide +kernel) q1943 (directPush (x:=rawCell2187) (by decide +kernel) q1944 (directPush (x:=rawCell2188) (by decide +kernel) q1945 (directPush (x:=rawCell2189) (by decide +kernel) p243 (directPush (x:=rawCell2190) (by decide +kernel) q1946 (directPush (x:=rawCell2191) (by decide +kernel) p244 (directPush (x:=rawCell2192) (by decide +kernel) q1947 (directPush (x:=rawCell2193) (by decide +kernel) q1948 (directPush (x:=rawCell2194) (by decide +kernel) p245 (directPush (x:=rawCell2195) (by decide +kernel) q1949 (directPush (x:=rawCell2196) (by decide +kernel) p246 (directPush (x:=rawCell2197) (by decide +kernel) q1950 (directPush (x:=rawCell2198) (by decide +kernel) p247 (directPush (x:=rawCell2199) (by decide +kernel) q1951 (directPush (x:=rawCell2200) (by decide +kernel) p248 (directPush (x:=rawCell2201) (by decide +kernel) q1952 (directPush (x:=rawCell2202) (by decide +kernel) q1953 (directPush (x:=rawCell2203) (by decide +kernel) p249 (directPush (x:=rawCell2204) (by decide +kernel) q1954 (directPush (x:=rawCell2205) (by decide +kernel) p250 (directPush (x:=rawCell2206) (by decide +kernel) q1955 (directPush (x:=rawCell2207) (by decide +kernel) p251 (directPush (x:=rawCell2208) (by decide +kernel) q1956 (directPush (x:=rawCell2209) (by decide +kernel) q1957 (directPush (x:=rawCell2210) (by decide +kernel) p252 (directPush (x:=rawCell2211) (by decide +kernel) q1958 (directPush (x:=rawCell2212) (by decide +kernel) p253 (directPush (x:=rawCell2213) (by decide +kernel) q1959 (directPush (x:=rawCell2214) (by decide +kernel) p254 (directPush (x:=rawCell2215) (by decide +kernel) q1960 (directPush (x:=rawCell2216) (by decide +kernel) p255 (directPush (x:=rawCell2217) (by decide +kernel) q1961 (directPush (x:=rawCell2218) (by decide +kernel) q1962 (directPush (x:=rawCell2219) (by decide +kernel) p256 (directPush (x:=rawCell2220) (by decide +kernel) q1963 (directPush (x:=rawCell2221) (by decide +kernel) p257 (directPush (x:=rawCell2222) (by decide +kernel) q1964 (directPush (x:=rawCell2223) (by decide +kernel) p258 (directPush (x:=rawCell2224) (by decide +kernel) q1965 (directPush (x:=rawCell2225) (by decide +kernel) q1966 (directPush (x:=rawCell2226) (by decide +kernel) p259 (directPush (x:=rawCell2227) (by decide +kernel) q1967 (directPush (x:=rawCell2228) (by decide +kernel) q1968 (directPush (x:=rawCell2229) (by decide +kernel) p260 (directPush (x:=rawCell2230) (by decide +kernel) q1969 (directPush (x:=rawCell2231) (by decide +kernel) p261 (directPush (x:=rawCell2232) (by decide +kernel) q1970 (directPush (x:=rawCell2233) (by decide +kernel) q1971 (directPush (x:=rawCell2234) (by decide +kernel) p262 (directPush (x:=rawCell2235) (by decide +kernel) q1972 (directPush (x:=rawCell2236) (by decide +kernel) p263 (directPush (x:=rawCell2237) (by decide +kernel) q1973 (directPush (x:=rawCell2238) (by decide +kernel) q1974 (directPush (x:=rawCell2239) (by decide +kernel) p264 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q1975 : Good s t1975 := Bundle.recover ready fiveMask_ok wiredM15R21S0 30 (by decide) t1975 p264 (by decide +kernel) (by decide +kernel)
lemma p265 : Good s v265 := Short.verify (d:=stride) hs stream_ok v265 [(0x13000000000000000000000000000000000000000000000000000000000000000000000000000,group34)] (Packet.add 12 q1975 (partial_zero s)) (by decide +kernel)
lemma q1976 : Good s t1976 := Bundle.recover ready fiveMask_ok wiredM15R6S0 10 (by decide) t1976 p102 (by decide +kernel) (by decide +kernel)
lemma q1977 : Good s t1977 := Bundle.recover ready fiveMask_ok wiredM15R12S0 15 (by decide) t1977 q588 (by decide +kernel) (by decide +kernel)
lemma p266 : Good s v266 := Short.verify (d:=stride) hs stream_ok v266 [(0x4495b8920b6f4926b5a6372faf0fe27a709935b175db6465346f41e4ca2387a2000000000000000,packedGroup1), (0xb00080,packedGroup2), (0x581b783a0e280c03e8a0641a80018a00004496559dde8bc5793806e340005800000000000000000,packedGroup3), (0x15cde82221281e089de200ee0003400300000000003a005f60d00a000011001c0058000002074815,group4), (0x9930c1cd4548765b0c5b392fc01def145333f0ae759676934c598713006b80108764531f4c015e5,group5), (0xe8d0098b6001000200008ec00001f730052ec6afd698fdcd9a58554a9d944d1b5de49e4186ad5975,group6), (0x9760a297772e0de7c20e45927dec00b0fa9204a3395a3e652aeb800d480807000644158808d4a325,group7), (0x38011c0afba663e3620228a8d7026405ba49c97009e7c330886913bde464151d060f7618a898815d,group8), (0x6daa0cc0000821d994ba01c928c8010008003ec00000e,group9), (0x7000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x903ab908ed8af64de180f01c0003200149b0000000000,group11), (0xbcf54b1b13c8fb0b23d92c9c84dd6088e48c5eefc4d577a01dc8c0d0000000000000000100008000,group13), (0xadc171823ae58f1a2a72e39febba9099d73b0e8bede54b3cf1c58806ee0f1d06f68fc7a230bcb2cf,group14), (0x14dd4a6317f63037a71b7990077ad95eed4b191d4f14f967905a540880180300002c000006000000,group15), (0x357902951067644027d4811661f0eaad81a4785e5fba0c682dc6daf232a3b9bc3ed22bd472cd583,group16), (0xae60c81bce3ca0eac364dd116eb8bcc206f657972d8936ed0bb18bb803a4d009e01f81b4fd9815a,group17), (0xe1c1e303ba0068030e60a473ea64093476ab997851138ae27bd441534e58cb950489ae36038a3e6c,group18), (0x520181cdd96880b382190341e2000c0565e2880028019013400201e300bc03f00ecd42077b202fa0,group19), (0x746d006f007881c04ee0b0020d018ead76717549f62e8e3b888b5434f03c0f7a678c7bbcd1ee1860,group20), (0x88c1d02ec0b82810600ae0273f4aa07e407028c08500004780f0300404048ebb21f5400740720160,group21), (0x5b0002552000ee00388f0140048173017a01b01506700,group22), (0xa0000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0x680a0283b0381407300000000000000000000000000000000000000000000032006c000000000000,group24), (0xc6ede3907300000000000000000320000010d00000066,group25), (0x6e24e1a477575a3c3e09465f41323e4816fb44470040000000000000000000000000000000000000,group27), (0x938c4067a98500000003074000376001c008800ec44c04f400078009000002fa00015977186ea5f3,group28), (0xde84ca4b7450a24339de89205c228e58308664e19742ef5421024b6a5b45d1c,group29), (0xf4c275f284e8cc4c38a274c000000a922d68936898a0000000980000000000000000000000000000,group31), (0x8680001360000000001303dc052c671700e978569764908ca080080a98b0dbb488a4c9a243e,group32), (0x5180008b5e530f4300000000000580003480000e0000e000009c8000bdb02b00000000000000,group33), (0x23000026c00026b00000300005c40007800004c0300009b400014000392000294600000040007a61,group34)] (Packet.add 20 q1976 (Packet.add 11 q1977 (partial_zero s))) (by decide +kernel)
lemma q1978 : Good s t1978 := Bundle.recover ready fiveMask_ok wiredM15R21S0 35 (by decide) t1978 p266 (by decide +kernel) (by decide +kernel)
lemma p267 : Good s v267 := Short.verify (d:=stride) hs stream_ok v267 [] (Packet.add 21 q1978 (Packet.add 10 p265 (partial_zero s))) (by decide +kernel)
lemma q1979 : Good s t1979 := Bundle.recover ready fiveMask_ok wiredM15R6S0 15 (by decide) t1979 p101 (by decide +kernel) (by decide +kernel)
lemma q1980 : Good s t1980 := Bundle.recover ready fiveMask_ok wiredM15R12S0 20 (by decide) t1980 q587 (by decide +kernel) (by decide +kernel)
lemma p268 : Good s v268 := Short.verify (d:=stride) hs stream_ok v268 [(0x2a5baca069ddc8c2d260f646c8aadfa722a9c764ec756b96aec26f3d6e60844000000000000000,packedGroup1), (0x1c00240,packedGroup2), (0x200d581002a80401dbb048122839a00000acf781a8e1cf4f7ce5bbab80001000000000000000000,packedGroup3), (0x83655dd866803a0dba7503f4000200064000000000320005e06008000015000600780000000db41b,group4), (0xa240182c1c4d5a422b5ec688c4d2ddcfa503d68605e9de2206ee3c2b4c092800c890404240204f52,group5), (0xc1420a08c0054001800032c00000a9680337c26ecdc87ab98b457691ada2b426af29f26537b98a02,group6), (0x9e82c662c50ad948430e53cef31c0047475e1014d4ef64c881ca80007807000a02a819f60e635e0c,group7), (0x22c1709cfa7c8881e5e9dd7db274a41442d61d0b7f0cc0a63608c2861bb87d3a81ce5d0e4f854699,group8), (0xdc180e740068014e3912007b2db41a00380002a000011,group9), (0xc000000000000000000000000000000000000000000000000000000000000000000000,group10), (0xf00003afcf2a8cf762e0200a000160029010000000000,group11), (0x464c04dad5435abdd8d1f2c3c68e96364832e22a83ede048110cc1c00000000000000002400c0000,group13), (0x3e241b018c202b1509de6b3af8079e1c855a99b6af16e45de9334242383c131e58b7bbccf2cc19a5,group14), (0x88bb68af5a5d1d7a615558f58e63761d2bc6a8bad71b05eee4778e0d80120480006c000024000000,group15), (0x162f05377028ad60026101532a8953875461eded9362c6587cbf369faee72406a234189c4388bda,group16), (0xdcc66be70350bc3437912e3588b37487aef19ca8c6c4676472906b6f0380cc81e202428fbcfa8077,group17), (0xb4406602f3070806290072a76c881ddb9febd6d41042b46a3e0c24c7bd1974085694e2c64ad591a7,group18), (0x5040f01d23e680f702910780a3001403012c100088004012a001409a814906180a6582005e3049c0,group19), (0xe5d45009408001b043a028140382d89ad48941558cba606351dc704ebb18f0f0954ded9951b1d440,group20), (0xa381506140883330240e483b24226079c0a032804c414074e0280a0c6c093c9879f12004c07683cd,group21), (0x56800f0cc005880072dc045e06012c044c04940407760,group22), (0xb0000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0xe8000f03030008065c000000000000000000000000000000000000000100001e0030000000000000,group24), (0x917a8381ee000000000000000001a00000ea880000313,group25), (0xeb445a86a6447b56b261cd19075b58081ecf69d201c0000000000000000000000000000000000000,group27), (0x41251b9c8400c000001b0100003c0006000e00110bc988b00001c009800005a20001142aacb88589,group28), (0x30419a9cf015e7c27d4e0f8e73cb2b14d6ca91bd70178d7d949c38b3d0c3e32f,group29), (0xed2f574c44e8cc4c4ad7e500000006e1c90c8a7cc968000000280000000000000000000000000000,group31), (0xd4c0001aa00000003c0d019001a4b0a6b29c244c793ab578a0a82609ac9319407d056185b94,group32), (0xb90000cda53b9fdd000000000004c000502000020002310001020000749e6480000000000000,group33), (0x5800006a200024800000c0000688000680001e6010000d40000540005d80000ae780000440003f28,group34)] (Packet.add 7 q1979 (Packet.add 24 q1980 (Packet.add 6 q1977 (Packet.add 18 p266 (partial_zero s))))) (by decide +kernel)
lemma q1981 : Good s t1981 := Bundle.recover ready fiveMask_ok wiredM15R21S0 40 (by decide) t1981 p268 (by decide +kernel) (by decide +kernel)
lemma p269 : Good s v269 := Short.verify (d:=stride) hs stream_ok v269 [] (Packet.add 20 q1981 (Packet.add 11 p267 (partial_zero s))) (by decide +kernel)
lemma q1982 : Good s t1982 := Bundle.recover ready fiveMask_ok wiredM15R3S0 10 (by decide) t1982 p103 (by decide +kernel) (by decide +kernel)
lemma p270 : Good s v270 := Short.verify (d:=stride) hs stream_ok v270 [(0x5c82e5e40a3a752e4e7322335ee6d4efa3cb7990faa32654003aaa11d27ad1eeb73b01740000000,packedGroup1), (0x1400240,packedGroup2), (0x6c17880c02d01907b9102c03c81ae680006462ef7a8fcac175e54d7280007800000000000000000,packedGroup3), (0xc77394924cc8040becf804de0001a0048000000000060079408820000017001a002c00000802840b,group4), (0xda5f5069e05164ae1c254b87be52da1fa2f5dbb2c5674020132d2e10081a180003290470e5801a38,group5), (0xa4b405f8e003400ac8009e8000025d88077cb0f79cb39929fddad3e1b4c862701d7a55ba05354f7e,group6), (0x9f88b00a30149fcb4a8171bc943c00468e289013b8db07eeb3a7800bf40c02fc099801767a22b980,group7), (0x17813cd26e4122dbf2ea098e1435d09518b8c5adee994f1b94139ae56f03f60ebb8ba9d517820b8b,group8), (0x6c7a068c00b818506ae905ef13400e00140051a00000d,group9), (0x7800000000000000000000000000000000000000000000000000000000000000000000,group10), (0x503d879eea38934b30a018180002a00474b0000000000,group11), (0xd066e76852c55d88a3c90714f540c1f610c1ace9aec9ad4804b6c1e0000000000000000780090000,group13), (0x1a46e6820cda81105259be7b22b68c03a650f715cc4665806787b6ea811526f035f1002946d9ea38,group14), (0xed086a9255edfcd4d8be862dc3df61b88a802230aeade03fd3a6760500000500000000000c000000,group15), (0x73890634903d553016540396836be92b75b4e07b64c469e65a823ce5a6718b99e95ac6c43e3ea37,group16), (0x3b2f65376bd000b76a86eaadb43372a112b4fb7669279189f6e50790829c91c19c82a51acb9c8258,group17), (0x3cc15b006a016405f020926394301834a88badfc9dcb3c7891c0217eb5059ccc75617bc8279044a2,group18), (0xa0c0a1b50833c15003ab064028800602ac25000050008057a00080a403a7015603344f0384100940,group19), (0x28d2201ec0cd8110448068360401eaa424c4ae09065f338e6b1150e2656fe67844a793898d6e4a40,group20), (0x4101005aa00815804812503106838056014038208701b060e030040b04194c62811a2005009c8190,group21), (0x3b8006bc6003fc00145802360b8286021c0f1c0b059a0,group22), (0xd0000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0x98000501c3f020063c0000000000000000000000000000000000000000e000020030000000000000,group24), (0x5f8dc5ac060000000000000000022000006b54000014d,group25), (0x35f30f73cd3acdebe8bc90b4ea6df5e023a1be880280000000000000000000000000000000000000,group27), (0x9df402bc1d56bb6c5c090540001180030001001b8d78b33000030003800004960000a28077d5f344,group28), (0x3cc792b044b8dc1f7585199394e068e791ad97cf31ad0ac8c819f9892d798055,group29), (0xd6424a2dbdc5e1592f3987afdadc0fbcb85dc10a08506e9420e00000000000000000000000000000,group31), (0x2a40002593bab510696001320515165df00b0c3c7390786440cbde017665b41267f3bc75412,group32), (0xbe800083e5a202f1000000000005c000146000100000e400005b8000b453b601600000000000,group33), (0xa40007620003be00000980000080002400048400800028c0001c000202000137f00000140004ba2,group34)] (Packet.add 22 q1982 (Packet.add 9 q1979 (Packet.add 13 q1977 (Packet.add 2 p266 (partial_zero s))))) (by decide +kernel)
lemma q1983 : Good s t1983 := Bundle.recover ready fiveMask_ok wiredM15R6S0 20 (by decide) t1983 p100 (by decide +kernel) (by decide +kernel)
lemma q1984 : Good s t1984 := shift hs t1984 34362884096 0x16760074e500020024bb0057e4001c001a6e0057d70004001a710057fa001b001af800583a0016001b2600585e000d00202500349f0015002ca500323f000a00301e0031ac000a00289f0031920015002e390031a600180030370031db000500303e0031f90002002d940032900013002a5e0031f400090029e60032020018002ace0032040011002dab0032a90014002a6700321e0002002aca003248000c002d9b0033330006002abe0032ea000b002db10033b6000b004fbc0016ab0007004c3b0016fc0018004e41001a5b001b00497a0015e20013004de6001a89001400413100139a001800419b00139700110046b50017b8000e0041ce0013d1000b00470c0017f6000b0046d00017f4001c0041e90013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p271 : Good s v271 := Short.verify (d:=stride) hs stream_ok v271 [(0xcb86e5002881d48c399095a122c6b1b88df4b52e895f1cad9350b155f62a03d000000000000000,packedGroup1), (0x1100060,packedGroup2), (0x5c14901e07c009042d500009c0115800004bae3bd3af6eae2b76dd2ac0004400000000000000000,packedGroup3), (0xb7198060b1e81c00f66203700001400140000000002e003ae008220000090004001400002e07f819,group4), (0x6d0810b4d519112152c215fa67f976122ece2bc809ad7c6f5300000b681218000d8eee7baa007029,group5), (0x32e00e06e00380098000e8400002637016629df65ca309019892e9ebbdc5411754c2f14e16b3be3c,group6), (0x1ba83a150ee19715edb373500c6400a8881a0aa24a6126eafd6c4003140a05b806881bd5c605ead9,group7), (0x6e0171ea3cf223693ce4621507d8f62c343d65ecaa980e0511b95392515a1c761a09ea8c045eb255,group8), (0x6ade066c006027d392c804f7ed4408002c002a6000013,group9), (0x1000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x808b6f8f28217d6610030160001a0053600000000000,group11), (0x1faf991927ea85b6e39b28b5e6049695d3ea5610ec1e204c08238020000000000000000280080000,group13), (0xdf022d82e2d96b8ae12aa03d59230634f23e5162965d22b10152b790acc31934cf46493c900f6778,group14), (0x859e3149b15a2bc05da10c58a0ea24c4d87c839b9894fb3806a61205800d01c00014000026000000,group15), (0x6c0203fdd0243b30348481475747638323456d2ae39acb4caab1a22c59ba1fa9ec8c4ac51c4d6ed,group16), (0xb777594a0444018be07ed64bd76e507e1b0a1b843a21189346701526811bc980ee806a8ce2348159,group17), (0xe5807e03be01160d32a0304b6038120673a8aca563868419f823606ad54d360fe1a53c3b084b08dc,group18), (0x6d408c764e4a80a0802e04408d8000001d157400e00150050004c04501d9038403e20e03a0205a80,group19), (0xc6c0060c068c1105980783a0a00b2db120077d4b341883a12b8cfc3cb71d38429f0cec242d75300,group20), (0xbd00402c40b02ba01809d8328b09a093c15061a028000060e0e81c0bbc0fa721733b200681648013,group21), (0x17800de160051e003a9000560103370066038414000c0,group22), (0x58000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0x100201bb982805e800000000000000000000000000000000000000030000000018000000000000,group24), (0x86b0bb9960000000000000000003c0000035f8000027d,group25), (0xa7cd2bcbcd9c254e4cf1d737c52537811984b160300000000000000000000000000000000000000,group27), (0x5c890de4350d4000000e0180005d2003400e800906d736900007000c8000038e0000956ea8a3bf2b,group28), (0x5bbcbb7441aa59a62bec1a0cb79f2c70893e1d1c5a49ef693c8b24e15a4ba041,group29), (0x9d47ca643c8d57c007b264c000001bed0c6db7a551ae000000580000000000000000000000000000,group31), (0x11000049400000004c1b03960ea723e1a3302ad553fd0d5b00e03c042ba6735fe93d4fbe7d5,group32), (0x4680005c549c8586000000000005800015c000320002ed00014c800092aadc00000000000000,group33), (0x87400062c0000830000040000e3c000140000ac0f00004cc0004400007c00026a680000680004fce,group34)] (Packet.add 6 q1983 (Packet.add 25 q1984 (Packet.add 24 q1980 (Packet.add 2 q1977 (Packet.add 16 p266 (Packet.add 10 p268 (Packet.add 1 p270 (partial_zero s)))))))) (by decide +kernel)
lemma q1985 : Good s t1985 := Bundle.recover ready fiveMask_ok wiredM15R3S0 15 (by decide) t1985 p102 (by decide +kernel) (by decide +kernel)
lemma p272 : Good s v272 := Short.verify (d:=stride) hs stream_ok v272 [(0x7b49d9d405b656a4610bef276ef6b9ad1d6b4e5e740269ad6c4fa640ba334cda23a478b80000000,packedGroup1), (0x2001e0,packedGroup2), (0x5009382407ec0b02eb201819c80be18000d5f06a024e5f35b2ba9540c0004000000000000000000,packedGroup3), (0x12051c1a07783005082100cc0000e00400000000000a0029c03036000011000c002c0000140cbc1e,group4), (0x572fc7bb3974d405033ece777e91956a725e4633cb876728503af2a950074800763c5c8660c0786e,group5), (0x67680633c001000e6800d540000105c80a5136d1d6addec7dbe62265f5db14f498e264956fab2e16,group6), (0x3d83dbd40c465c4831584364e2cc00a5753cb1e39eac21171a4b0004a415062c0e441c65185a0a9e,group7), (0x40c0a8f47975a4ab51a02ea1b9163ecdde6b3b8ab8807d2088e64ecccad63649cf5a617a62e73745,group8), (0x5506070400a8349c392e04f5bbc01a000a0044e00001c,group9), (0x7800000000000000000000000000000000000000000000000000000000000000000000,group10), (0x7021bd4ab05e25c56f00403c00038004ac60000000000,group11), (0xdf3029b0f7368a1aa0e9942712ba2c8e07ae133a05772e48195e0170000000000000000200020000,group13), (0x30b6240042786f7e137c5cab7a3b52972ade884d5469184767ecec3ca1bd1a4650c515535d135272,group14), (0x9aa32775ea460fed51e82633202fea308b8f611e0907266195bb40c800706400064000022000000,group15), (0x170405dc9049fa6003e9000505249238fb10ea385e4bd7b7293cab7b6153f73764bc52b2ae0dc9d,group16), (0x302238a808382f333e1d9cb124a2c60d13ee1ac56b3cf514f5ed172b826933017b81699a771d8015,group17), (0x3500268344028e01f7207ab6ec8c0e341c80d7371b911d8e4335b515d064629487089d7089620d17,group18), (0x1eab961ba40fa03aa01c19a0019016cb0a000e801400ea003800902d0079c06239a038c4000a0,group19), (0x96e60075208e41b076002034050399697436e551adb17680ad13140ec3bda677dbe1bb44238528a0,group20), (0x5d813032c0900c30000748203c80e03f01a06aa0e281107560680805f41bd12fe1a2e000c1808012,group21), (0x3040059b4004d800131803ae0102c2037609901506040,group22), (0x50000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0xe00a0000b32820050c00000000000000000000000000000000000000014000220058000000000000,group24), (0xeb00486cd900000000000000000340000180a00000397,group25), (0xf5832d4343263dab1b30e28c83adac802e67b4e904c0000000000000000000000000000000000000,group27), (0xd48ad45f09d9a910cc0806800051600100098019beb98db80000800b000004700001ea91575c40d4,group28), (0x9f8c41b31afacdcf1312c65e51fd00028c5ce17b4866f0e67e9947e9a016c90,group29), (0xc3899c6080051de47553ed372f700d62175a809666d63ca5c0480000000000000000000000000000,group31), (0x284000316209ea400a0003d00e69f24c1cf0130bdd8d716ba004e002d4598cb916c2b045600,group32), (0x1c0800080b4d5f560000000000001c0004b6000240000760000ba800091586780600000000000,group33), (0xecc00068800025400000d8000e2c0007400036a030000ba8000180004020001f9b800000400076b6,group34)] (Packet.add 16 q1985 (Packet.add 15 q1983 (Packet.add 22 q1980 (Packet.add 25 q1977 (Packet.add 29 p266 (Packet.add 3 p268 (Packet.add 12 p270 (Packet.add 4 p271 (partial_zero s))))))))) (by decide +kernel)
lemma q1986 : Good s t1986 := Bundle.recover ready fiveMask_ok wiredM15R21S0 45 (by decide) t1986 p272 (by decide +kernel) (by decide +kernel)
lemma p273 : Good s v273 := Short.verify (d:=stride) hs stream_ok v273 [] (Packet.add 22 q1986 (Packet.add 9 p269 (partial_zero s))) (by decide +kernel)
lemma q1987 : Good s t1987 := Bundle.recover ready fiveMask_ok wiredM15R0S0 10 (by decide) t1987 p103 (by decide +kernel) (by decide +kernel)
lemma p274 : Good s v274 := Short.verify (d:=stride) hs stream_ok v274 [(0x4cda1bce0c6e20bc13e013a8531d0bf2d148ca532183a41fe572720c033524b9915e0b2e2000000,packedGroup1), (0x600080,packedGroup2), (0x300f503c0e08160234905c1330139d00008ec60a064a3704f424dbbac0003400000000000000000,packedGroup3), (0xa96606b977882a07cb37060a0002e003c00000000004001400901000000c0000000c00000e0c841a,group4), (0x2b9a3cda23525c8251c28b6da2078a1a8424f77e6ed2f3c84853f4212c145801e56a46390ab0344b,group5), (0xf68a0c442005c00a0480a900000200b81f201d8a5b1c9a8aef736da44e8082d2e86aa697653d4409,group6), (0x449e01334e42e510380d4911e68c00319a34d93cd4170cead2da400a4c120648041c0d1bd25eeb57,group7), (0x34c19058b092900c2243ce7ab64d56312989b1da34e059292eab71233d2d9685e8b02c576576c085,group8), (0x36e2045c00b02f847859015ee25415002000120000001,group9), (0xf000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x781a095923043c44d4a048300003c003a900000000000,group11), (0x4cc1520c36a5b2c98d75301103bd6155e7a241f31503341c150b40300000000000000004c00b0000,group13), (0x70df2b034ff4d282c61ec8b90532de900efc99af8dd0c46fc71b9dce6a6f7e55475737d5fccf44f1,group14), (0xf070a425635bbce0f10a548152ded6cda862b77ba889e22cd4d3ce0b001401800024000030000000,group15), (0x4c7b05d8405f6b48387a0181b178918c64422057ce0c68c90e5888978e73c38127401bb16f40bd8,group16), (0x66f82d601bb24c11ad6cc641153c3bba6883948771275d35852496ad8201c880b0805a4f5389836c,group17), (0x66400d0008001e00380003355f54004c3194d8e0d4f1d1ef38d3acb0da4c8e07b3c022dea55e6a28,group18), (0xcc40c5bfb4c6c04382910080c5801c07290e40005001401e800400c8819800f4027b530471c05ac0,group19), (0xd79c4000800000001d20f01a0f000a6d2858728e3b041cae7009962d780981b9a9d0b2129281d540,group20), (0x40b00020380100300070002c70600041503ca003407001c0b000001001555939238000000e8002,group21), (0xa2800f12000024000193034c05023900a6022c0702d20,group22), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0xe8020800ac180a0588000000000000000000000000000000000000000140001c0078000000000000,group24), (0x50fd8698bd0000000000000000036000008edc00003ce,group25), (0xca0cf08c32c5321417436f4b15920a181c5e41770540000000000000000000000000000000000000,group27), (0x3d1c85f154221b401dfb0100003c40078008000c488d52c000050003800004e80002dd7f882a0cbb,group28), (0xd95b9f898675d4fb00038d56e469ab9fc426b23f3a74b98f42083544749713a,group29), (0x966b5323d2584afd243ede5c40ecd653d05b643151f1499b8c500000000000000000000000000000,group31), (0x69c00068382527703cfa05dc0be0ba3689401066f640d6f2608b980b099a4bd6780c438ba21,group32), (0x1db80003f2eb63dec00000000000740006160003000026500011d80001980de005a0000000000,group33), (0xdd00004c800005700000700008b4000340001c20e80005280007000059e0000ac880000000005f96,group34)] (Packet.add 30 q1987 (Packet.add 1 q1985 (Packet.add 20 q1980 (Packet.add 27 q1977 (Packet.add 30 p266 (Packet.add 29 p268 (Packet.add 16 p270 (Packet.add 15 p271 (Packet.add 15 p272 (partial_zero s)))))))))) (by decide +kernel)
lemma q1988 : Good s t1988 := Bundle.recover ready fiveMask_ok wiredM15R0S0 15 (by decide) t1988 p102 (by decide +kernel) (by decide +kernel)
lemma q1989 : Good s t1989 := shift hs t1989 34362885120 0x1a710074e50003002a5e0057d7000e002a6700583a0019002aca00585e0013004c3b0031a5001a004131003202001a00419b00320400150046d0003333001a0041e90032ea000100472d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p275 : Good s v275 := Short.verify (d:=stride) hs stream_ok v275 [(0x468a78fc0b4ca1f7aceb6b1e3c0f43701a4735bd1866ad98b586060c8bc5ada17688e16c8000000,packedGroup1), (0x1800300,packedGroup2), (0xc11f024042c0e022c104c13582e22000003c68d51e9b76cd4f6720940000400000000000000000,packedGroup3), (0x5310f7681af0140f3a02010200004006000000000002006ba0e02600000d0006001c00003004000f,group4), (0xea496c4757c15e198791b3f7ca34ce3d3595d2ce593145b1b728a2a76418d8001de5a79ddbd04b33,group5), (0xa40c07d9800580042d80d9800003830834c1c413be99ce4b92f730644b17b2b9ad2697a9d7ef0bd6,group6), (0x7f32c3bd8f5d37a707baf095c95400465fd1f8c5ef68e374b1f2c00ba81c04b409300647593273c6,group7), (0xe3c1b8dcdd83ebe10870d75ef8163310cd17d013aa0aa251f080930e39d6d7b6c739cf7de69c0b88,group8), (0x76800d34004009981f4b00ecb1ac0d0016006a200001d,group9), (0xd000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x182fdb0e5d18d9e12820b834000060041360000000000,group11), (0xa9f2b69aa88325e4a8cb8f0fe18740a966342d5224960f2c1b890070000000000000000500018000,group13), (0x8f3b282442e9524da1c385c6f1889969131a6c171159f2016df073f30e66dd2a0b9ab5144f4bc33,group14), (0xd36baf6033de79e40ba908402738a9733d1066ce7b832245b0b08606801007400000000034000000,group15), (0x50fb0457a0587a68392480a378a98731b1ba5b1122be8295b5ad438c40467379e04fa7b51d0cc85,group16), (0x7792b9a024ab3a1e88a3a32e519999d0585b96fd00346ef96293bc7180102900e5816ed01ce080ba,group17), (0x1cc0068001003200306005936d54001be39ab9c496c6dced368941a6cb66b165433db73c87419ed7,group18), (0xa7004652b98b4186022e01c18200040293b18800a00110616003815902af035803e673077c203740,group19), (0xdde03002600580004ac0782e0e00183bdcb079e9d782d854d73e301aca909ba1d8837870a6e69420,group20), (0x4418000203800e02c00a0013d1f004e40406c6002416001c0800000780d9af1c0766000000f0018,group21), (0x9b400da780003a0002e506360a834a00d009840604940,group22), (0x4822080241f0100bf00000000000000000000000000000000000000003a0000a0050000000000000,group24), (0x5c5d803fdd000000000000000000800001692000003d3,group25), (0x35f30f73cd3acdebe8bc90b4ea6df5e023a1be880280000000000000000000000000000000000000,group27), (0x2c56e3bb04c1ca1ef1330540000ce0020001801c8cc7b2f400060006800002560000a28077d5f344,group28), (0x5b8576825979cf6ce4598c4652df846ca278ad106958e82ba75cc15bdabee8a0,group29), (0xeda913212e39b6611a717a6a70b117144a066e01257dcac421280000000000000000000000000000,group31), (0xcc00001caf7c85703c3302e8006f41616f707201c15ee46760d936027665b407d7f3bc7681b,group32), (0x6c8000e5cf7b59a7000000000001c00063a0002c00007c00012480001b9a7280ca0000000000,group33), (0x3e80006e800009c000003800090c0003400052c0a0000408000200007520000d3380000740004d3e,group34)] (Packet.add 9 q1988 (Packet.add 22 q1989 (Packet.add 3 q1984 (Packet.add 26 q1980 (Packet.add 1 q1977 (Packet.add 6 p266 (Packet.add 2 p268 (Packet.add 10 p270 (Packet.add 4 p272 (partial_zero s)))))))))) (by decide +kernel)
lemma q1990 : Good s t1990 := Bundle.recover ready fiveMask_ok wiredM15R21S0 50 (by decide) t1990 p275 (by decide +kernel) (by decide +kernel)
lemma q1991 : Good s t1991 := Bundle.recover ready fiveMask_ok wiredM15R21S0 55 (by decide) t1991 p274 (by decide +kernel) (by decide +kernel)
lemma p276 : Good s v276 := Short.verify (d:=stride) hs stream_ok v276 [] (Packet.add 1 q1990 (Packet.add 30 p273 (Packet.add 15 q1991 (partial_zero s)))) (by decide +kernel)
lemma q1992 : Good s t1992 := Bundle.recover ready fiveMask_ok wiredM15R3S0 20 (by decide) t1992 p101 (by decide +kernel) (by decide +kernel)
lemma q1993 : Good s t1993 := shift hs t1993 34362884096 0x196b00587b0010001a6e0057d7000a001a710057fa0018001af800583a0017001b2600585e000a00202500349f0007002ca500323f001200301e0031ac001d0028e40031a8000300289f00319200120028af0031cd00090029060031ba0012002e390031a60018002e670031a5000d0030370031db001900303e0031f90002002d94003290001e002a5e0031f4000f0029e60032020016002ace0032040010002dab0032a90003002a6700321e000d002aca0032480018002d9b0033330008002abe0032ea000d002db10033b6001d004fbc0016ab000600484600127c00030048760012fc00060048620012d8001200484b00130d0017004e41001a5b000900497a0015e2001b004de6001a8900020041ce0013d1000200470c0017f6000b0046d00017f400010041e90013bb000300472d001826000b004cfa00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p277 : Good s v277 := Short.verify (d:=stride) hs stream_ok v277 [(0x5c5c63403c524623046b007063b83d307484fbf510504a687ee7c2d909a0e20cf60d6e80000000,packedGroup1), (0x1c0,packedGroup2), (0x4401083005f815032a304403303be6000043c79bb97b19e9ebd2d00b00001800000000000000000,packedGroup3), (0xa86610f479c00a0dcd5a01ac00014003c000000000040072c068140000080028006000000e0f5401,group4), (0xa2c7b0d625c6a72427a39c635a913c44e97d9ed0d2f8f8854c39ebd9681648001493b33bb69064bc,group5), (0xbd60cef2002000b580038000001a1d81f1855f36f9b14ae999ef8082f79dd598a0aca3d15b1a40b,group6), (0x6c28ac0627ec48ce04fdb6fa46c00078da20f939dd06095220b8000d1c1d02fa012818f3afdf51d0,group7), (0x2d813196f1b2ee8281c7bd073b11e20e7d6ee1e95e2a938e9d7c903a793436de6a418b669307f0cb,group8), (0xc6c8030c00182144b97b05cc8e4007000200480000015,group9), (0x6800000000000000000000000000000000000000000000000000000000000000000000,group10), (0xc80d082d099d523aa580083c0000e002f1b0000000000,group11), (0xad79ca31899cdeb198cc424ea5d7ac3e0422ac8b774c5ce814f600800000000000000001c00a0000,group13), (0x3a53a30069b04836608259c8016151ac84eb5ef20c87e24388adea00885149a0575e486334e22349,group14), (0x559534d8b3f0d1e2104db15672437aa04eb344bd7b7597d99b06400c800101c00030000018000000,group15), (0x3ad602ee101c2bb0315901995ac6e6dfc2a58c75b0a4d37c93b8b4822869e4ede54a4491072daaa,group16), (0x323114aa70d34e5931c7a1ece7badba1d6b61cf739e9d5e28fe921c2829b4c00d2037a25c3ae82e8,group17), (0xce4000801d00380067c0075a2cb800781a76936ebe2de5638281c07c02f21a83d1a75ac029928c84,group18), (0xf441e13727d601a7009c0101ca000103938db0000001d0632004802b803202a206038c019de02620,group19), (0x1400022001c0007a406834080001dcfdb48fa65f2b3da932a447dab6f7c3078c5728115927ef00,group20), (0x340b003607000203400e000f439a070408037c00381d00160480000440fb48cfc5ac0000007000f,group21), (0x19c00155c0001a0003a3060a01813302680bec0d00340,group22), (0x18000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0xb02e098385a018088c0000000000000000000000000000000000000000a000240078000000000000,group24), (0x574790df6f0000000000000000002000001f580000072,group25), (0xe10778460962b90249b1b7a58a8905880f2722bb0680000000000000000000000000000000000000,group27), (0xa8e1ad7ba9503dad000b000000716000c007801c331216280004c007000003140000debbc415465d,group28), (0x4baca74c3df338bf3900d76f4b9424785a36e8202e4cc2ba13c949af9c40d2c4,group29), (0xe041981f5914b8171d8e8d6eae4029040f7752490c0fdde20e80000000000000000000000000000,group31), (0xcec0005752c8d3104c8903a40949211d96603aec0818d8500091b00384cda5e2944431c65b1,group32), (0x10c00008f3b2a9fcf0000000000008000024000180000380001e000005ed2cd83800000000000,group33), (0x3540003440003940000098000c0c0001c0006800f0000f74000000001560000745000004000044a3,group34)] (Packet.add 30 q1992 (Packet.add 1 q1993 (Packet.add 20 q1989 (Packet.add 10 q1984 (Packet.add 21 q1980 (Packet.add 2 q1977 (Packet.add 2 p266 (Packet.add 13 p268 (Packet.add 22 p270 (Packet.add 30 p271 (Packet.add 13 p272 (Packet.add 16 p275 (Packet.add 11 p274 (partial_zero s)))))))))))))) (by decide +kernel)
lemma q1994 : Good s t1994 := Bundle.recover ready fiveMask_ok wiredM15R21S1 0 (by decide) t1994 p277 (by decide +kernel) (by decide +kernel)
lemma p278 : Good s v278 := Short.verify (d:=stride) hs stream_ok v278 [] (Packet.add 22 q1994 (Packet.add 9 p276 (partial_zero s))) (by decide +kernel)
lemma q1995 : Good s t1995 := Bundle.recover ready fiveMask_ok wiredM15R3S0 25 (by decide) t1995 p100 (by decide +kernel) (by decide +kernel)
lemma q1996 : Good s t1996 := shift hs t1996 34362884096 0x16760074e50008001a6e0057d70005001a710057fa001c001af800583a0009001b2600585e0012002ca500323f001500289f003192000a002d94003290000f002a5e0031f400180029e6003202000d002ace003204001a002dab0032a90007002a6700321e0005002aca0032480002002d9b0033330016002abe0032ea000d002db10033b6000d004fbc0016ab00180048620012d8001700484b00130d000f0046b50017b800090041ce0013d1001300470c0017f600130046d00017f4001b0041e90013bb001300472d0018260014004cfa00235e00050047bd001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p279 : Good s v279 := Short.verify (d:=stride) hs stream_ok v279 [(0x6096c9a801b6629ecaef141bc634bf285e380607ec5304c993f43e08d1824000cc3a361c0000000,packedGroup1), (0x9000e0,packedGroup2), (0x701a580a02740c007d000c0148201b8000ef88a8fbb00b03d882d30e00007000000000000000000,packedGroup3), (0x75ad62c603a0652b406400000c004800000000008003960400200000b000e004c00002603c006,group4), (0x125c63b8bb6b5cf3d5e95aaeeeec6de731173e4dc7594916199cdf1eb005d000a627667240903db2,group5), (0x7b1008c7c004000cf40000c00000e710112ea2a703a4491cddb9bc640f67351adb5b9ee6d8020217,group6), (0xe6de7b190d7f687788b843f2f660005efb6ec720dedea674e0de8000501b015203381d858a146d12,group7), (0x7d017a8a6db8cf1deef7c2da782229dc1f24cd7051b99bc394d45da2753e63057d4b95c001d5709e,group8), (0xab60190000811d1b8b00486d33009000a00198000019,group9), (0x8000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x3836acc6d5d6f43dcc2008040002000567b0000000000,group11), (0x88b9765a0d5c0b8a5f359e7b22b7213bc2631137944faa581d0981400000000000000003c0088000,group13), (0x27ac8a80679898c0a1edaa98ea4ef8889144f4c1aa31eedc8b5b3443a2654a3da0b924a770c184de,group14), (0x89981905af638c69f8f2265be441820188036284dfafbae94c832e0b800107000070000038000000,group15), (0x75201c7c078eb281241027a76bc0768dbd618092f7bdd1436b47971fde44e8e31b3711bc8f3025,group16), (0xe52c45439d7bb92de1823b4e9262fa75a11548eeaea131f568cc7b31013486811881a930764d0125,group17), (0x9700090002000a0034e003d4b7b800383c983cd3abf380af195769e7637a896da7d6d655a8d892b8,group18), (0x7701d01ab90f416c821103c097801504a4f2bc00e0006001e006c0ad039e009c037b15027ca06240,group19), (0x2400034002400079e008160b8019ef37be3cd38f899c8c4e3f625c28116e0b8f33528b1f0670a0,group20), (0x5002003409000900c007800f643c09841703f600100d00080800000201283494cad0000000b0002,group21), (0x960003ba80003000021a02820c807d02860e880001580,group22), (0xa0000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0xa0020480cd602801e4000000000000000000000000000000000000000360003a0000000000000000,group24), (0x265146f99d00000000000000000280000102880000262,group25), (0x6e24e1a477575a3c3e09465f41323e4816fb44470040000000000000000000000000000000000000,group27), (0x5314e5058cb82ac2300e04c0004d8000800d00167bf996880007000d800000ba0002f977186ea5f3,group28), (0x6c90380407c84855ea764818b890663ab204b3da0227797a5e3bd7082b0956f8,group29), (0xda9591d20cf217c863d328f06cd402bb1e1cb68534007eed40580000000000000000000000000000,group31), (0x434000673330a0900093017002b268830ba02a4b0037026c0027360798b0dbaed8a4c9a2d35,group32), (0x1c00006a90dd35b50000000000034000068000300002b90000420000144e1b83600000000000,group33), (0x3740004120002990000020000810000100001100b8000c8c0000400014200039d880000300005558,group34)] (Packet.add 10 q1995 (Packet.add 21 q1996 (Packet.add 27 q1993 (Packet.add 27 q1989 (Packet.add 21 q1984 (Packet.add 29 q1980 (Packet.add 19 q1977 (Packet.add 25 p266 (Packet.add 1 p268 (Packet.add 26 p270 (Packet.add 27 p271 (Packet.add 3 p272 (Packet.add 12 p275 (Packet.add 21 p274 (Packet.add 20 p277 (partial_zero s)))))))))))))))) (by decide +kernel)
lemma q1997 : Good s t1997 := Bundle.recover ready fiveMask_ok wiredM15R21S1 5 (by decide) t1997 p279 (by decide +kernel) (by decide +kernel)
lemma p280 : Good s v280 := Short.verify (d:=stride) hs stream_ok v280 [] (Packet.add 27 q1997 (Packet.add 4 p278 (partial_zero s))) (by decide +kernel)
lemma q1998 : Good s t1998 := Bundle.recover ready fiveMask_ok wiredM15R0S0 20 (by decide) t1998 p101 (by decide +kernel) (by decide +kernel)
lemma p281 : Good s v281 := Short.verify (d:=stride) hs stream_ok v281 [(0xac1ac3c00d82e64138ce39e8634b3217773aba470f4b700775e8e9d244ec8f3d83c6e892000000,packedGroup1), (0x6003c0,packedGroup2), (0x6c0338380e1017016ce0480d28315280006c46316c36ac8682221786c0004000000000000000000,packedGroup3), (0xe7a4beec8378320b193e06e000024002000000000036003aa0d0140000180032005800002c01500b,group4), (0x99b4bc312e4a008a1c554550726277db6191b6c1e442944e65b66605540d58010d97d9d686e048d4,group5), (0xecd60c778003800ef520c2c00003653807a699f7d5f0506714305c3885f3d0262b45065f46eb2e2c,group6), (0xc90f2627836ac7dd8a18ee25cdcc0043560124449f0d8f711318c00cec16003a07600adee796de56,group7), (0x8f001beaaf646a35ea08651fcf6b487eb21161ea5f94e3b5412bd309288d60437735673157ceaf5e,group8), (0x6bec050000b00bd2103d078024f01a00380022e000011,group9), (0x3000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x802fb924a71abd2261a068260001c0049480000000000,group11), (0x49022c412c8fa6b59d869e63811d063761c300fc247a7940187dc1a00000000000000004c00a0000,group13), (0x8b52b480067e5f8f110a708ac187dd0f348734e0b99c0005eb4a21494036cb18db9d995864749e64,group14), (0xab1f1b70cf4c701954e581cbb7cf692cedae53ad926ef739afebf80b000602c0004000001a000000,group15), (0x5a860614a023901005bc035d3e1be93792d23721ddc5b354587b010cb749a8a6126f9b1dde535da,group16), (0x3e2cbd99bc5d69a54319f418e3c6410ddd98c3042f8b22605e2316680ee64c09e832411c7460177,group17), (0x3a800100040018000c800333ecc800a12365b491d14ae8be9a5d99ddcc928eb4505571ae3aeb653e,group18), (0x40014aecb86480fc82ea060072800e04537e5c00e8006026400080f702480382016ee506c5e07a20,group19), (0x2646d002e00640004c80880a058013d209550aa4bf9c5edbb52a98c3cb6af5818433442183794b40,group20), (0x3c0e000008001b0300040007745e0c90180364005c0100140e80000080c52eab902000000018018,group21), (0xd0000cf480000600004603840e81d9014002080a04e80,group22), (0x60000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0x981a0b03b438020aec0000000000000000000000000000000000000001a00020004c000000000000,group24), (0x88a9916bde00000000000000000220000099740000330,group25), (0xc78e2dcf75e371bf2e935217993fb6980cb676410240000000000000000000000000000000000000,group27), (0xf329e970d8eb672427ce05c0005760050008001878ed54280005c00c0000025a000388111f76cd70,group28), (0x2168299c3b1227c38233968d1ba31bd29dbdb04a572479555cbe2973f394d27c,group29), (0xd536766633a3fcac6207956dc4ee33beab02302ab00fcea88e980000000000000000000000000000,group31), (0xc9000004d630e770387603b60c829862faa0168bbdf6a65120da7206ddd4d0a9becef3cdef6,group32), (0xfa800084b656e98500000000000200003e6000020001ac00014c800065456d82530000000000,group33), (0xa5c00057600023300000700006680006c0002280d000015c0000400037800039ab80000240001cd0,group34)] (Packet.add 8 q1998 (Packet.add 23 q1995 (Packet.add 6 q1993 (Packet.add 11 q1989 (Packet.add 22 q1984 (Packet.add 23 q1980 (Packet.add 14 q1977 (Packet.add 4 p266 (Packet.add 30 p268 (Packet.add 5 p270 (Packet.add 15 p271 (Packet.add 9 p272 (Packet.add 23 p275 (Packet.add 7 p274 (Packet.add 3 p277 (Packet.add 14 p279 (partial_zero s))))))))))))))))) (by decide +kernel)
lemma q1999 : Good s t1999 := Bundle.recover ready fiveMask_ok wiredM15R21S1 10 (by decide) t1999 p281 (by decide +kernel) (by decide +kernel)
lemma q2000 : Good s t2000 := shift hs t2000 35500589056 0x124d0074e500030017100057d7000e00163300583a001900178900585e00130026920031a5001a0026e5003202001a0027250032040015002a1f003333001a00272b0032ea0001002a360033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2001 : Good s t2001 := shift hs t2001 35500589057 0x17890074e500030027250057d7000e00272b00583a0019002a3600585e0013003b010031a5001a003b7f003202001a003f0c0032040015003f3c003333001a003f420032ea000100434d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2002 : Good s t2002 := shift hs t2002 35500589088 0x16330074e500030026e50057d7000e002a1f00583a001900272b00585e0013003b320031a5001a003f0f003202001a003b7f00320400150043b7003333001a003f3c0032ea0001003f420033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2003 : Good s t2003 := shift hs t2003 35500589056 0x124d0074e500080017100057d700050016a40057fa001c00163300583a000900178900585e0012002e9b00323f0015002f9e003192000a002c10003290000f0029070031f400180026e5003202000d002725003204001a002bc40032a900070026f200321e00050027cf0032480002002a1f003333001600272b0032ea000d002a360033b6000d003e9c0016ab0018003b320012d80017003b0100130d000f003f0f0017b80009003b7f0013d10013003f0c0017f60013003f3e0017f4001b003b660013bb0013003f3100182600140043b700235e0005003f3c001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2004 : Good s t2004 := shift hs t2004 35500589056 0x239e00587b00100017100057d7000a0016a40057fa001800163300583a001700178900585e000a0020a900349f0007002e9b00323f0012002edf0031ac001d00301a0031a80003002f9e0031920012002ec60031cd0009002fe00031ba001200268f0031a600180026920031a5000d0026330031db00190026de0031f90002002c10003290001e0029070031f4000f0026e500320200160027250032040010002bc40032a900030026f200321e000d0027cf0032480018002a1f003333000800272b0032ea000d002a360033b6001d003e9c0016ab0006003b3300127c0003003b220012fc0006003b320012d80012003b0100130d0017003ecc001a5b0009003b2f0015e2001b003ec8001a890002003b7f0013d10002003f0c0017f6000b003f3e0017f40001003b660013bb0003003f31001826000b0043b700235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2005 : Good s t2005 := shift hs t2005 35500590080 0x16a40074e500030029070057d7000e0026f200583a00190027cf00585e0013003f320031a5001a003b64003202001a003b840032040015003f3e003333001a003b660032ea0001003f310033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2006 : Good s t2006 := shift hs t2006 35500589056 0x124d0074e500020016010057e4001c0017100057d700040016a40057fa001b00163300583a001600178900585e000d0020a900349f0015002e9b00323f000a002edf0031ac000a002f9e003192001500268f0031a600180026330031db00050026de0031f90002002c1000329000130029070031f400090026e500320200180027250032040011002bc40032a900140026f200321e00020027cf003248000c002a1f003333000600272b0032ea000b002a360033b6000b003e9c0016ab0007003f320016fc0018003ecc001a5b001b003b2f0015e20013003ec8001a890014003b6400139a0018003b840013970011003f0f0017b8000e003b7f0013d1000b003f0c0017f6000b003f3e0017f4001c003b660013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p282 : Good s v282 := Short.verify (d:=stride) hs stream_ok v282 [] (Packet.add 15 q1999 (Packet.add 16 p280 (Packet.add 23 q2001 (Packet.add 26 q2002 (Packet.add 14 q2003 (Packet.add 17 q2004 (Packet.add 1 q2005 (Packet.add 19 q2006 (partial_zero s))))))))) (by decide +kernel)
lemma q2007 : Good s t2007 := Bundle.recover ready fiveMask_ok wiredM15R0S0 25 (by decide) t2007 p100 (by decide +kernel) (by decide +kernel)
lemma q2008 : Good s t2008 := shift hs t2008 34362884128 0x1af80074e500030029e60057d7000e002d9b00583a0019002abe00585e00130048620031a5001a0046b5003202001a0041ce0032040015004cfa003333001a0047bd0032ea00010047d30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2009 : Good s t2009 := shift hs t2009 1140850689 0x14210074e500030017e40057d7000e0018a000583a0019001c9a00585e00130027e50031a5001a0028d8003202001a002bb90032040015002c28003333001a002c2e0032ea0001002e910033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2010 : Good s t2010 := shift hs t2010 1140850720 0x14290074e5000300189c0057d7000e001c7000583a00190018a000585e00130028220031a5001a002bea003202001a0028d80032040015002e86003333001a002c280032ea0001002c2e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2011 : Good s t2011 := shift hs t2011 1140850688 0x151f0074e500080014010057d700050013ed0057fa001c00142900583a000900142100585e001200163300323f0015001e66003192000a001d15003290000f00182f0031f4001800189c003202000d0017e4003204001a001c0b0032a9000700184d00321e000500186d0032480002001c7000333300160018a00032ea000d001c9a0033b6000d002b890016ab00180028220012d800170027e500130d000f002bea0017b800090028d80013d10013002bb90017f60013002bab0017f4001b0029750013bb0013002c0d0018260014002e8600235e0005002c28001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2012 : Good s t2012 := shift hs t2012 1140850688 0x198200587b00100014010057d7000a0013ed0057fa001800142900583a001700142100585e000a00121f00349f000700163300323f0012001e8d0031ac001d001eb20031a80003001e660031920012001ee60031cd0009001ecb0031ba00120017db0031a600180017c10031a5000d0018000031db00190018050031f90002001d15003290001e00182f0031f4000f00189c00320200160017e40032040010001c0b0032a9000300184d00321e000d00186d0032480018001c7000333300080018a00032ea000d001c9a0033b6001d002b890016ab000600281e00127c00030028160012fc00060028220012d800120027e500130d0017002bdb001a5b00090028510015e2001b002bac001a8900020028d80013d10002002bb90017f6000b002bab0017f400010029750013bb0003002c0d001826000b002e8600235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2013 : Good s t2013 := shift hs t2013 1140851712 0x13ed0074e5000300182f0057d7000e00184d00583a001900186d00585e0013002b540031a5001a00286c003202001a0028650032040015002bab003333001a0029750032ea0001002c0d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2014 : Good s t2014 := shift hs t2014 1140850688 0x151f0074e500020013510057e4001c0014010057d700040013ed0057fa001b00142900583a001600142100585e000d00121f00349f001500163300323f000a001e8d0031ac000a001e6600319200150017db0031a600180018000031db00050018050031f90002001d15003290001300182f0031f4000900189c00320200180017e40032040011001c0b0032a9001400184d00321e000200186d003248000c001c7000333300060018a00032ea000b001c9a0033b6000b002b890016ab0007002b540016fc0018002bdb001a5b001b0028510015e20013002bac001a89001400286c00139a00180028650013970011002bea0017b8000e0028d80013d1000b002bb90017f6000b002bab0017f4001c0029750013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p283 : Good s v283 := Short.verify (d:=stride) hs stream_ok v283 [(0x60287bd205e1a5c14112ce66a7460a209128044375f424d0275d744150309ca0458abf6d0000000,packedGroup1), (0x1500300,packedGroup2), (0x1419d0260cdc0d0670b01c01803aed80004124ab6de5337b59802e70c0002c00000000000000000,packedGroup3), (0x693c19e0b3e01204a5d102040003a00200000000002a00670078180000150014004000001e0d2812,group4), (0x7bd4ccd138f3b4c74c31d730807375ee3125809d761db80358ea8f0e94010801a9e78c384980786b,group5), (0x80f004a4200080070a800e000001449020719d471a7ca1164027069c731d355be2a4024d6401edb7,group6), (0x7d9c1a25fd3bc8169092820b62f400d4657507496531c5016870800bb808035008f818db3b8f744e,group7), (0xf4c05d84d6ef82e6783b49ed8acad487b8fc2b0551af03ea92949d9f704df0cc43d159648b9e8c99,group8), (0x4812031000080ccb1b870721382018003c0075c000009,group9), (0x4000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x181cd74ba09bb2462ac048060001600264c0000000000,group11), (0xccbd96de70a2c927cf9ade5a197b4ac85000b799c5d304c808f181b0000000000000000040008000,group13), (0xc2a921800bd35488a0e5cce98f6bd413e039f7a5c4520a446a72268c6b3230b0a55e49767ca79b73,group14), (0xe03cc52e73a7711c9b9e6a52a6b2e9542751f5dd2465ee3884ac920d00190300000c00000c000000,group15), (0x2f83029d5076beb822f982e5765bba22a2819fa78601814afd670381998e2b01f2b0fb1e0852821,group16), (0xf1c157d282bbd946060a736639e094926adeb3cee74cc169c8354a8e022d350093802de3498501f1,group17), (0x2ac00c0018001a001aa003a02eb4007213750892b66066c9cb4a088de70798785b06f12985a03631,group18), (0x7e80a5e428f141218296008048801505de57c00040003061a00281c402e1020a020fbb0123000ea0,group19), (0xa1cd9001a002400078c0980e0000199e0caf50999bec69d9ede330675faa881c71c9844329925320,group20), (0x681900300980080140058018771603b00205e000240e00240c00000481bd6976759600000058004,group21), (0x5b80011680003c00012007420302b301da083c0102aa0,group22), (0x70000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0x80140b0392001806dc000000000000000000000000000000000000000020003a0008000000000000,group24), (0xd1c3a67aa000000000000000000a00001a2240000088,group25), (0xd44bc348cfa6f468f83284fc92607d902de68c8e0080000000000000000000000000000000000000,group27), (0x2d380b13d93b50d74531008000334004400600084d9d04740001800a800000b6000233e670cdcbc7,group28), (0x337ac8750f2f782f42c2f2c2e77bba1091e490732164ce7b9f030d4f962b1e39,group29), (0xdf1db9781d88b6d56d61cac416d305ce5356a49555cbc78f81100000000000000000000000000000,group31), (0x240003ecadf69601f6a069a0dd4c33e69c00580901193b44011e60a3141bf1ef1c9924f9b9,group32), (0x1e80005d0b1ea1a400000000000740003d00001c0003c100005a00009514b600bc0000000000,group33), (0x20c0007400003c40000038000b88000500005e20e80000200006000014e0002fb3000006c00079af,group34)] (Packet.join (Packet.add 7 q2007 (Packet.add 24 q2008 (Packet.add 25 q1996 (Packet.add 26 q1993 (Packet.add 30 q1989 (Packet.add 9 q1984 (Packet.add 3 q1980 (Packet.add 18 q1977 (Packet.add 26 p266 (Packet.add 12 p268 (Packet.add 11 p270 (Packet.add 11 p271 (Packet.add 19 p272 (Packet.add 26 p275 (Packet.add 12 p274 (Packet.add 20 p277 (partial_zero s))))))))))))))))) (Packet.add 9 p279 (Packet.add 8 p281 (Packet.add 23 q2009 (Packet.add 26 q2010 (Packet.add 14 q2011 (Packet.add 17 q2012 (Packet.add 1 q2013 (Packet.add 19 q2014 (partial_zero s)))))))))) (by decide +kernel)
lemma q2015 : Good s t2015 := Bundle.recover ready fiveMask_ok wiredM15R21S1 15 (by decide) t2015 p283 (by decide +kernel) (by decide +kernel)
lemma q2016 : Good s t2016 := shift hs t2016 36507222016 0x128d0074e500030010860057d7000e0010bb00583a00190010d400585e00130013840031a5001a001489003202001a0014c1003204001500190b003333001a00152f0032ea00010019040033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2017 : Good s t2017 := shift hs t2017 36507222017 0x10d40074e500030014c10057d7000e00152f00583a001900190400585e00130024ac0031a5001a0025ae003202001a0028a90032040015002936003333001a0028f60032ea0001002c330033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2018 : Good s t2018 := shift hs t2018 36507222018 0x19040074e500030028a90057d7000e0028f600583a0019002c3300585e0013003dfd0031a5001a003eaa003202001a00439400320400150043a2003333001a0043de0032ea00010048d20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2019 : Good s t2019 := shift hs t2019 36507222049 0x152f0074e500030025ae0057d7000e00293600583a00190028f600585e00130039d10031a5001a003ec4003202001a003eaa0032040015004405003333001a0043a20032ea00010043de0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cells35 : List ℕ := [rawCell2240, rawCell2241, rawCell2242, rawCell2243, rawCell2244, rawCell2245, rawCell2246, rawCell2247, rawCell2248, rawCell2249, rawCell2250, rawCell2251, rawCell2252, rawCell2253, rawCell2254, rawCell2255, rawCell2256, rawCell2257, rawCell2258, rawCell2259, rawCell2260, rawCell2261, rawCell2262, rawCell2263, rawCell2264, rawCell2265, rawCell2266, rawCell2267, rawCell2268, rawCell2269, rawCell2270, rawCell2271, rawCell2272, rawCell2273, rawCell2274, rawCell2275, rawCell2276, rawCell2277, rawCell2278, rawCell2279, rawCell2280, rawCell2281, rawCell2282, rawCell2283, rawCell2284, rawCell2285, rawCell2286, rawCell2287, rawCell2288, rawCell2289, rawCell2290, rawCell2291, rawCell2292, rawCell2293, rawCell2294, rawCell2295, rawCell2296, rawCell2297, rawCell2298, rawCell2299, rawCell2300, rawCell2301, rawCell2302, rawCell2303]
def group35 : Short.Bucket s stream stride := ⟨cells35,by decide +kernel,directPush (x:=rawCell2240) (by decide +kernel) q1975 (directPush (x:=rawCell2241) (by decide +kernel) p265 (directPush (x:=rawCell2242) (by decide +kernel) q1976 (directPush (x:=rawCell2243) (by decide +kernel) q1977 (directPush (x:=rawCell2244) (by decide +kernel) p266 (directPush (x:=rawCell2245) (by decide +kernel) q1978 (directPush (x:=rawCell2246) (by decide +kernel) p267 (directPush (x:=rawCell2247) (by decide +kernel) q1979 (directPush (x:=rawCell2248) (by decide +kernel) q1980 (directPush (x:=rawCell2249) (by decide +kernel) p268 (directPush (x:=rawCell2250) (by decide +kernel) q1981 (directPush (x:=rawCell2251) (by decide +kernel) p269 (directPush (x:=rawCell2252) (by decide +kernel) q1982 (directPush (x:=rawCell2253) (by decide +kernel) p270 (directPush (x:=rawCell2254) (by decide +kernel) q1983 (directPush (x:=rawCell2255) (by decide +kernel) q1984 (directPush (x:=rawCell2256) (by decide +kernel) p271 (directPush (x:=rawCell2257) (by decide +kernel) q1985 (directPush (x:=rawCell2258) (by decide +kernel) p272 (directPush (x:=rawCell2259) (by decide +kernel) q1986 (directPush (x:=rawCell2260) (by decide +kernel) p273 (directPush (x:=rawCell2261) (by decide +kernel) q1987 (directPush (x:=rawCell2262) (by decide +kernel) p274 (directPush (x:=rawCell2263) (by decide +kernel) q1988 (directPush (x:=rawCell2264) (by decide +kernel) q1989 (directPush (x:=rawCell2265) (by decide +kernel) p275 (directPush (x:=rawCell2266) (by decide +kernel) q1990 (directPush (x:=rawCell2267) (by decide +kernel) q1991 (directPush (x:=rawCell2268) (by decide +kernel) p276 (directPush (x:=rawCell2269) (by decide +kernel) q1992 (directPush (x:=rawCell2270) (by decide +kernel) q1993 (directPush (x:=rawCell2271) (by decide +kernel) p277 (directPush (x:=rawCell2272) (by decide +kernel) q1994 (directPush (x:=rawCell2273) (by decide +kernel) p278 (directPush (x:=rawCell2274) (by decide +kernel) q1995 (directPush (x:=rawCell2275) (by decide +kernel) q1996 (directPush (x:=rawCell2276) (by decide +kernel) p279 (directPush (x:=rawCell2277) (by decide +kernel) q1997 (directPush (x:=rawCell2278) (by decide +kernel) p280 (directPush (x:=rawCell2279) (by decide +kernel) q1998 (directPush (x:=rawCell2280) (by decide +kernel) p281 (directPush (x:=rawCell2281) (by decide +kernel) q1999 (directPush (x:=rawCell2282) (by decide +kernel) q2000 (directPush (x:=rawCell2283) (by decide +kernel) q2001 (directPush (x:=rawCell2284) (by decide +kernel) q2002 (directPush (x:=rawCell2285) (by decide +kernel) q2003 (directPush (x:=rawCell2286) (by decide +kernel) q2004 (directPush (x:=rawCell2287) (by decide +kernel) q2005 (directPush (x:=rawCell2288) (by decide +kernel) q2006 (directPush (x:=rawCell2289) (by decide +kernel) p282 (directPush (x:=rawCell2290) (by decide +kernel) q2007 (directPush (x:=rawCell2291) (by decide +kernel) q2008 (directPush (x:=rawCell2292) (by decide +kernel) q2009 (directPush (x:=rawCell2293) (by decide +kernel) q2010 (directPush (x:=rawCell2294) (by decide +kernel) q2011 (directPush (x:=rawCell2295) (by decide +kernel) q2012 (directPush (x:=rawCell2296) (by decide +kernel) q2013 (directPush (x:=rawCell2297) (by decide +kernel) q2014 (directPush (x:=rawCell2298) (by decide +kernel) p283 (directPush (x:=rawCell2299) (by decide +kernel) q2015 (directPush (x:=rawCell2300) (by decide +kernel) q2016 (directPush (x:=rawCell2301) (by decide +kernel) q2017 (directPush (x:=rawCell2302) (by decide +kernel) q2018 (directPush (x:=rawCell2303) (by decide +kernel) q2019 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q2020 : Good s t2020 := shift hs t2020 36507222048 0x10bb0074e500030014890057d7000e00190b00583a001900152f00585e001300245d0031a5001a0028c4003202001a0025ae0032040015002c08003333001a0029360032ea00010028f60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2021 : Good s t2021 := shift hs t2021 36507222080 0x190b0074e500030028c40057d7000e002c0800583a001900293600585e0013003df00031a5001a004363003202001a003ec400320400150048fe003333001a0044050032ea00010043a20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2022 : Good s t2022 := shift hs t2022 36507222016 0x128d0074e500080010860057d7000500108f0057fa001c0010bb00583a00090010d400585e00120018de00323f00150013e7003192000a0018c7003290000f0014650031f40018001489003202000d0014c1003204001a00188c0032a9000700146000321e0005001505003248000200190b003333001600152f0032ea000d0019040033b6000d0027c60016ab001800245d0012d800170024ac00130d000f0028c40017b800090025ae0013d100130028a90017f600130028a00017f4001b00257b0013bb001300289b0018260014002c0800235e0005002936001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2023 : Good s t2023 := shift hs t2023 36507222048 0x10bb0074e500080014890057d700050014600057fa001c00190b00583a000900152f00585e0012002c6d00323f0015002604003192000a0028c6003290000f0026350031f400180028c4003202000d0025ae003204001a0028ae0032a900070028a000321e000500257b0032480002002c0800333300160029360032ea000d0028f60033b6000d003db10016ab0018003df00012d800170039d100130d000f0043630017b80009003ec40013d10013003eaa0017f600130043990017f4001b003ec90013bb0013003eb500182600140048fe00235e0005004405001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2024 : Good s t2024 := shift hs t2024 36507222016 0x107000587b00100010860057d7000a00108f0057fa00180010bb00583a00170010d400585e000a000dfd00349f00070018de00323f00120013520031ac001d0013ff0031a800030013e7003192001200144b0031cd00090014690031ba00120013f70031a600180013840031a5000d0014240031db00190013fe0031f900020018c7003290001e0014650031f4000f00148900320200160014c1003204001000188c0032a9000300146000321e000d001505003248001800190b003333000800152f0032ea000d0019040033b6001d0027c60016ab000600248800127c00030024cf0012fc000600245d0012d800120024ac00130d0017002836001a5b00090024e80015e2001b00284c001a8900020025ae0013d100020028a90017f6000b0028a00017f4000100257b0013bb000300289b001826000b002c0800235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2025 : Good s t2025 := shift hs t2025 36507222048 0x144b00587b00100014890057d7000a0014600057fa001800190b00583a001700152f00585e000a001ffc00349f0007002c6d00323f00120025280031ac001d0025790031a8000300260400319200120028df0031cd000900261a0031ba00120024880031a6001800245d0031a5000d0028360031db00190024e80031f900020028c6003290001e0026350031f4000f0028c400320200160025ae00320400100028ae0032a900030028a000321e000d00257b0032480018002c0800333300080029360032ea000d0028f60033b6001d003db10016ab0006003dca00127c00030039dd0012fc0006003df00012d800120039d100130d0017004312001a5b0009003e490015e2001b003e39001a890002003ec40013d10002003eaa0017f6000b0043990017f40001003ec90013bb0003003eb5001826000b0048fe00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2026 : Good s t2026 := shift hs t2026 36507223041 0x15050074e500030025600057d7000e00257b00583a001900289b00585e0013003e240031a5001a003abf003202001a003eb90032040015003ec9003333001a003eb50032ea00010043730033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2027 : Good s t2027 := shift hs t2027 36507223072 0x14600074e500030026350057d7000e0028a000583a001900257b00585e0013003dda0031a5001a003eb1003202001a003abf0032040015004399003333001a003ec90032ea0001003eb50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2028 : Good s t2028 := shift hs t2028 36507223040 0x108f0074e500080014650057d7000500188c0057fa001c00146000583a000900150500585e0012002b5c00323f0015002b04003192000a002a53003290000f002a390031f40018002635003202000d002560003204001a002d910032a900070028ae00321e00050028d300324800020028a0003333001600257b0032ea000d00289b0033b6000d003d8a0016ab0018003dda0012d80017003e2400130d000f003eb10017b80009003abf0013d10013003eb90017f600130043e40017f4001b003ede0013bb001300437a001826001400439900235e0005003ec9001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2029 : Good s t2029 := shift hs t2029 36507223040 0x13e700587b00100014650057d7000a00188c0057fa001800146000583a001700150500585e000a001bca00349f0007002b5c00323f00120024d50031ac001d0027890031a80003002b0400319200120026040031cd000900262c0031ba00120024670031a600180027f70031a5000d00245d0031db00190024ac0031f90002002a53003290001e002a390031f4000f00263500320200160025600032040010002d910032a900030028ae00321e000d0028d300324800180028a0003333000800257b0032ea000d00289b0033b6001d003d8a0016ab00060039ab00127c00030039d80012fc0006003dda0012d80012003e2400130d0017003df0001a5b00090039d10015e2001b003dfd001a890002003abf0013d10002003eb90017f6000b0043e40017f40001003ede0013bb000300437a001826000b00439900235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2030 : Good s t2030 := shift hs t2030 36507223040 0x108f0074e500030014650057d7000e00146000583a001900150500585e00130027f70031a5001a002635003202001a00256000320400150028a0003333001a00257b0032ea000100289b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2031 : Good s t2031 := shift hs t2031 36507224064 0x188c0074e50003002a390057d7000e0028ae00583a00190028d300585e00130043c00031a5001a003f4f003202001a003f7100320400150043e4003333001a003ede0032ea000100437a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2032 : Good s t2032 := shift hs t2032 36507222016 0x128d0074e500020010070057e4001c0010860057d7000400108f0057fa001b0010bb00583a00160010d400585e000d000dfd00349f00150018de00323f000a0013520031ac000a0013e700319200150013f70031a600180014240031db00050013fe0031f900020018c700329000130014650031f4000900148900320200180014c1003204001100188c0032a9001400146000321e0002001505003248000c00190b003333000600152f0032ea000b0019040033b6000b0027c60016ab00070027f70016fc0018002836001a5b001b0024e80015e2001300284c001a89001400263500139a001800256000139700110028c40017b8000e0025ae0013d1000b0028a90017f6000b0028a00017f4001c00257b0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2033 : Good s t2033 := shift hs t2033 36507223040 0x108f0074e500020013840057e4001c0014650057d7000400188c0057fa001b00146000583a001600150500585e000d001bca00349f0015002b5c00323f000a0024d50031ac000a002b0400319200150024670031a6001800245d0031db00050024ac0031f90002002a530032900013002a390031f4000900263500320200180025600032040011002d910032a900140028ae00321e00020028d3003248000c0028a0003333000600257b0032ea000b00289b0033b6000b003d8a0016ab00070043c00016fc0018003df0001a5b001b0039d10015e20013003dfd001a890014003f4f00139a0018003f710013970011003eb10017b8000e003abf0013d1000b003eb90017f6000b0043e40017f4001c003ede0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2034 : Good s t2034 := Bundle.recover ready fiveMask_ok wiredM15R18S0 0 (by decide) t2034 q1386 (by decide +kernel) (by decide +kernel)
lemma q2035 : Good s t2035 := shift hs t2035 36507254785 0x14c10074e500030028c20057d7000e0025ae00583a00190028a900585e00130039d80031a5001a003eef003202001a0043e90032040015003ec4003333001a003eaa0032ea00010043940033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2036 : Good s t2036 := shift hs t2036 36507254816 0x14890074e500030028c60057d7000e0028c400583a00190025ae00585e00130039ab0031a5001a0043cb003202001a003eef0032040015004363003333001a003ec40032ea0001003eaa0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2037 : Good s t2037 := shift hs t2037 36507254784 0x10860074e500080018c70057d700050014650057fa001c00148900583a00090014c100585e001200294200323f0015002789003192000a002d96003290000f002a530031f400180028c6003202000d0028c2003204001a002a390032a9000700263500321e000500256000324800020028c400333300160025ae0032ea000d0028a90033b6000d0042530016ab00180039ab0012d800170039d800130d000f0043cb0017b80009003eef0013d100130043e90017f60013003eb10017f4001b003abf0013bb0013003eb9001826001400436300235e0005003ec4001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2038 : Good s t2038 := shift hs t2038 36507254784 0x13ff00587b00100018c70057d7000a0014650057fa001800148900583a00170014c100585e000a001bb500349f000700294200323f00120025610031ac001d002b200031a8000300278900319200120025790031cd00090025d30031ba001200284b0031a600180024670031a5000d0024880031db00190024cf0031f90002002d96003290001e002a530031f4000f0028c600320200160028c20032040010002a390032a9000300263500321e000d00256000324800180028c400333300080025ae0032ea000d0028a90033b6001d0042530016ab0006003e4d00127c0003003e120012fc00060039ab0012d800120039d800130d0017003dca001a5b00090039dd0015e2001b003de2001a890002003eef0013d100020043e90017f6000b003eb10017f40001003abf0013bb0003003eb9001826000b00436300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2039 : Good s t2039 := shift hs t2039 36507255808 0x14650074e50003002a530057d7000e00263500583a001900256000585e0013003e880031a5001a003f5f003202001a003f220032040015003eb1003333001a003abf0032ea0001003eb90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2040 : Good s t2040 := shift hs t2040 36507254784 0x10860074e500020013f70057e4001c0018c70057d700040014650057fa001b00148900583a00160014c100585e000d001bb500349f001500294200323f000a0025610031ac000a002789003192001500284b0031a600180024880031db00050024cf0031f90002002d960032900013002a530031f400090028c600320200180028c20032040011002a390032a9001400263500321e0002002560003248000c0028c400333300060025ae0032ea000b0028a90033b6000b0042530016ab0007003e880016fc0018003dca001a5b001b0039dd0015e20013003de2001a890014003f5f00139a0018003f2200139700110043cb0017b8000e003eef0013d1000b0043e90017f6000b003eb10017f4001c003abf0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2041 : Good s t2041 := Bundle.recover ready fiveMask_ok wiredM15R18S0 5 (by decide) t2041 q1424 (by decide +kernel) (by decide +kernel)
lemma p284 : Good s v284 := Short.verify (d:=stride) hs stream_ok v284 [(0x134009000000000001a0000000000000000000000000000000000000000000000000000000000000,group35)] (Packet.join (Packet.add 23 q2021 (Packet.add 14 q2023 (Packet.add 28 q2025 (Packet.add 20 q2026 (Packet.add 19 q2027 (Packet.add 26 q2028 (Packet.add 22 q2029 (Packet.add 28 q2031 (Packet.add 12 q2033 (Packet.add 9 q2034 (Packet.add 20 q2035 (Packet.add 25 q2036 (Packet.add 27 q2037 (Packet.add 23 q2038 (Packet.add 7 q2039 (Packet.add 21 q2040 (partial_zero s))))))))))))))))) (Packet.add 7 q2041 (partial_zero s))) (by decide +kernel)
lemma q2042 : Good s t2042 := Bundle.recover ready fiveMask_ok wiredM15R9S0 10 (by decide) t2042 p99 (by decide +kernel) (by decide +kernel)
lemma q2043 : Good s t2043 := Bundle.recover ready fiveMask_ok wiredM15R21S1 20 (by decide) t2043 q504 (by decide +kernel) (by decide +kernel)
lemma q2044 : Good s t2044 := shift hs t2044 34362884097 0x1b260074e50003002ace0057d7000e002abe00583a0019002db100585e001300484b0031a5001a0041ce003202001a00470c00320400150047bd003333001a0047d30032ea0001004d040033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2045 : Good s t2045 := Bundle.recover ready fiveMask_ok wiredM15R21S1 25 (by decide) t2045 q511 (by decide +kernel) (by decide +kernel)
lemma q2046 : Good s t2046 := Bundle.recover ready fiveMask_ok wiredM15R21S1 30 (by decide) t2046 p45 (by decide +kernel) (by decide +kernel)
lemma q2047 : Good s t2047 := Bundle.recover ready fiveMask_ok wiredM15R21S1 35 (by decide) t2047 p46 (by decide +kernel) (by decide +kernel)
lemma q2048 : Good s t2048 := Bundle.recover ready fiveMask_ok wiredM15R21S1 40 (by decide) t2048 p65 (by decide +kernel) (by decide +kernel)
lemma q2049 : Good s t2049 := shift hs t2049 34395389952 0x1a2600587b00100014840057d7000a0015030057fa001800149100583a001700151600585e000a0019a700349f000700281900323f0012002cae0031ac001d0029890031a8000300298e003192001200299c0031cd00090029d10031ba00120028e40031a6001800289f0031a5000d0028af0031db00190029060031f900020028d9003290001e00249e0031f4000f0024f90032020016002545003204001000288e0032a9000300250600321e000d00258a00324800180028cb00333300080025950032ea000d0028e60033b6001d0045b20016ab0006003fa300127c00030040090012fc0006003fa20012d80012003fe800130d00170044e5001a5b00090040470015e2001b0044e2001a890002003ba50013d10002003fda0017f6000b003fb10017f40001003bad0013bb0003003ff1001826000b0044e100235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2050 : Good s t2050 := Quick.move hs ready readyGate15 t2050 q591 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2051 : Good s t2051 := shift hs t2051 2147483648 0x32280074e500030014000057d7000e0014b100583a001900149600585e00130012270031a5001a001316003202001a001341003204001500182b003333001a0013e40032ea000100187b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2052 : Good s t2052 := shift hs t2052 2147483649 0x14960074e500030013410057d7000e0013e400583a001900187b00585e00130017860031a5001a0018cd003202001a001ce10032040015001d78003333001a001d6e0032ea00010021a90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2053 : Good s t2053 := shift hs t2053 2147483650 0x187b0074e50003001ce10057d7000e001d6e00583a00190021a900585e0013002bb40031a5001a002c5d003202001a002ecc0032040015002f1a003333001a002f530032ea00010030b70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2054 : Good s t2054 := shift hs t2054 2147483681 0x13e40074e500030018cd0057d7000e001d7800583a0019001d6e00585e001300287e0031a5001a002c77003202001a002c5d0032040015002f28003333001a002f1a0032ea0001002f530033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2055 : Good s t2055 := shift hs t2055 2147483680 0x14b10074e500030013160057d7000e00182b00583a00190013e400585e00130017c30031a5001a001d0d003202001a0018cd00320400150021c4003333001a001d780032ea0001001d6e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2056 : Good s t2056 := shift hs t2056 2147483712 0x182b0074e50003001d0d0057d7000e0021c400583a0019001d7800585e0013002beb0031a5001a002eb8003202001a002c7700320400150030e3003333001a002f280032ea0001002f1a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2057 : Good s t2057 := shift hs t2057 1073741824 0x589a0074e5000800315d0057d700050031570057fa001c00316000583a000900316f00585e0012000e8100323f001500103c003192000a0013ea003290000f0010370031f4001800106d003202000d001084003204001a00140d0032a9000700109d00321e000500106a00324800020014dc00333300160011130032ea000d0014d60033b6000d00126a0016ab0018000faa0012d80017000f6300130d000f0013c50017b800090010100013d100130013480017f600130013ce0017f4001b0010200013bb001300138700182600140018d900235e000500145c001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2058 : Good s t2058 := shift hs t2058 2147483648 0x32280074e500080014000057d700050013bc0057fa001c0014b100583a000900149600585e00120010bb00323f001500122e003192000a00171f003290000f0012c80031f40018001316003202000d001341003204001a00176c0032a900070012e400321e0005001350003248000200182b00333300160013e40032ea000d00187b0033b6000d001bbd0016ab00180017c30012d8001700178600130d000f001d0d0017b800090018cd0013d10013001ce10017f60013001d0c0017f4001b00189f0013bb0013001cf600182600140021c400235e0005001d78001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2059 : Good s t2059 := shift hs t2059 2147483680 0x14b10074e500080013160057d700050012e40057fa001c00182b00583a00090013e400585e001200190b00323f001500174e003192000a001cc2003290000f0018670031f40018001d0d003202000d0018cd003204001a001cc50032a90007001d0c00321e000500189f00324800020021c40033330016001d780032ea000d001d6e0033b6000d002bfd0016ab0018002beb0012d8001700287e00130d000f002eb80017b80009002c770013d10013002c5d0017f60013002eed0017f4001b002c940013bb0013002c7400182600140030e300235e0005002f28001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2060 : Good s t2060 := shift hs t2060 1073741824 0x315400587b001000315d0057d7000a0031570057fa001800316000583a001700316f00585e000a000c6300349f0007000e8100323f0012000f590031ac001d000fa00031a8000300103c0031920012000feb0031cd0009000ff20031ba0012000fca0031a60018000fbd0031a5000d00104c0031db00190010430031f900020013ea003290001e0010370031f4000f00106d0032020016001084003204001000140d0032a9000300109d00321e000d00106a00324800180014dc00333300080011130032ea000d0014d60033b6001d00126a0016ab0006000f9f00127c0003000f7a0012fc0006000faa0012d80012000f6300130d001700143c001a5b000900103a0015e2001b001355001a8900020010100013d100020013480017f6000b0013ce0017f400010010200013bb0003001387001826000b0018d900235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2061 : Good s t2061 := shift hs t2061 2147483648 0x13a500587b00100014000057d7000a0013bc0057fa00180014b100583a001700149600585e000a000d9000349f00070010bb00323f00120011f30031ac001d00121d0031a8000300122e00319200120012990031cd00090012d20031ba001200128f0031a600180012270031a5000d0013050031db00190012ee0031f9000200171f003290001e0012c80031f4000f0013160032020016001341003204001000176c0032a900030012e400321e000d001350003248001800182b00333300080013e40032ea000d00187b0033b6001d001bbd0016ab00060017ee00127c00030017b60012fc00060017c30012d8001200178600130d0017001cbf001a5b00090018700015e2001b001c2b001a8900020018cd0013d10002001ce10017f6000b001d0c0017f4000100189f0013bb0003001cf6001826000b0021c400235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2062 : Good s t2062 := shift hs t2062 2147483680 0x129900587b00100013160057d7000a0012e40057fa001800182b00583a00170013e400585e000a0013e300349f000700190b00323f00120017380031ac001d0017510031a8000300174e0031920012001be80031cd00090017b40031ba00120017ee0031a600180017c30031a5000d001cbf0031db00190018700031f90002001cc2003290001e0018670031f4000f001d0d00320200160018cd0032040010001cc50032a90003001d0c00321e000d00189f00324800180021c40033330008001d780032ea000d001d6e0033b6001d002bfd0016ab0006002bf100127c00030028790012fc0006002beb0012d8001200287e00130d0017002ed0001a5b0009002c590015e2001b002c35001a890002002c770013d10002002c5d0017f6000b002eed0017f40001002c940013bb0003002c74001826000b0030e300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2063 : Good s t2063 := shift hs t2063 2147484673 0x13500074e500030018480057d7000e00189f00583a0019001cf600585e0013002bdc0031a5001a00291f003202001a002c250032040015002c94003333001a002c740032ea0001002f130033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2064 : Good s t2064 := shift hs t2064 2147484704 0x12e40074e500030018670057d7000e001d0c00583a001900189f00585e0013002be60031a5001a002c56003202001a00291f0032040015002eed003333001a002c940032ea0001002c740033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2065 : Good s t2065 := shift hs t2065 2147484672 0x13bc0074e500080012c80057d7000500176c0057fa001c0012e400583a000900135000585e001200146000323f0015001b51003192000a001c89003290000f001c840031f40018001867003202000d001848003204001a00218e0032a90007001cc500321e0005001c900032480002001d0c003333001600189f0032ea000d001cf60033b6000d002b9b0016ab0018002be60012d80017002bdc00130d000f002c560017b8000900291f0013d10013002c250017f60013002eb10017f4001b002ca00013bb0013002ecd0018260014002eed00235e0005002c94001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2066 : Good s t2066 := shift hs t2066 2147484672 0x122e00587b00100012c80057d7000a00176c0057fa00180012e400583a001700135000585e000a000f9700349f000700146000323f00120016350031ac001d0016dc0031a80003001b51003192001200174e0031cd00090017590031ba00120016de0031a60018001ba20031a5000d0017c30031db00190017860031f90002001c89003290001e001c840031f4000f0018670032020016001848003204001000218e0032a90003001cc500321e000d001c900032480018001d0c003333000800189f0032ea000d001cf60033b6001d002b9b0016ab000600285600127c00030028480012fc0006002be60012d80012002bdc00130d0017002beb001a5b000900287e0015e2001b002bb4001a89000200291f0013d10002002c250017f6000b002eb10017f40001002ca00013bb0003002ecd001826000b002eed00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2067 : Good s t2067 := shift hs t2067 2147484672 0x13bc0074e500030012c80057d7000e0012e400583a001900135000585e0013001ba20031a5001a001867003202001a0018480032040015001d0c003333001a00189f0032ea0001001cf60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2068 : Good s t2068 := shift hs t2068 2147485696 0x176c0074e50003001c840057d7000e001cc500583a0019001c9000585e0013002e900031a5001a002c3c003202001a002c8d0032040015002eb1003333001a002ca00032ea0001002ecd0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2069 : Good s t2069 := shift hs t2069 1073741824 0x589a0074e5000200313d0057e4001c00315d0057d700040031570057fa001b00316000583a001600316f00585e000d000c6300349f0015000e8100323f000a000f590031ac000a00103c0031920015000fca0031a6001800104c0031db00050010430031f900020013ea00329000130010370031f4000900106d0032020018001084003204001100140d0032a9001400109d00321e000200106a003248000c0014dc00333300060011130032ea000b0014d60033b6000b00126a0016ab000700129d0016fc001800143c001a5b001b00103a0015e20013001355001a890014000fcf00139a0018000fd500139700110013c50017b8000e0010100013d1000b0013480017f6000b0013ce0017f4001c0010200013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2070 : Good s t2070 := shift hs t2070 2147483648 0x32280074e500020013e10057e4001c0014000057d700040013bc0057fa001b0014b100583a001600149600585e000d000d9000349f00150010bb00323f000a0011f30031ac000a00122e003192001500128f0031a600180013050031db00050012ee0031f9000200171f00329000130012c80031f400090013160032020018001341003204001100176c0032a900140012e400321e0002001350003248000c00182b00333300060013e40032ea000b00187b0033b6000b001bbd0016ab0007001ba20016fc0018001cbf001a5b001b0018700015e20013001c2b001a89001400186700139a00180018480013970011001d0d0017b8000e0018cd0013d1000b001ce10017f6000b001d0c0017f4001c00189f0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2071 : Good s t2071 := shift hs t2071 2147484672 0x13bc0074e500020012270057e4001c0012c80057d7000400176c0057fa001b0012e400583a001600135000585e000d000f9700349f001500146000323f000a0016350031ac000a001b5100319200150016de0031a600180017c30031db00050017860031f90002001c890032900013001c840031f400090018670032020018001848003204001100218e0032a90014001cc500321e0002001c90003248000c001d0c003333000600189f0032ea000b001cf60033b6000b002b9b0016ab0007002e900016fc0018002beb001a5b001b00287e0015e20013002bb4001a890014002c3c00139a0018002c8d0013970011002c560017b8000e00291f0013d1000b002c250017f6000b002eb10017f4001c002ca00013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2072 : Good s t2072 := Bundle.recover ready fiveMask_ok wiredM15R18S0 10 (by decide) t2072 p15 (by decide +kernel) (by decide +kernel)
lemma q2073 : Good s t2073 := Bundle.recover ready fiveMask_ok wiredM15R18S0 15 (by decide) t2073 q2072 (by decide +kernel) (by decide +kernel)
lemma q2074 : Good s t2074 := shift hs t2074 2147516417 0x13410074e50003001c610057d7000e0018cd00583a0019001ce100585e00130028480031a5001a002c4f003202001a002eb40032040015002c77003333001a002c5d0032ea0001002ecc0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2075 : Good s t2075 := shift hs t2075 2147516448 0x13160074e50003001cc20057d7000e001d0d00583a00190018cd00585e00130028560031a5001a002eb7003202001a002c4f0032040015002eb8003333001a002c770032ea0001002c5d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2076 : Good s t2076 := shift hs t2076 2147516416 0x14000074e5000800171f0057d700050012c80057fa001c00131600583a000900134100585e001200148900323f00150016dc003192000a002118003290000f001c890031f40018001cc2003202000d001c61003204001a001c840032a9000700186700321e00050018480032480002001d0d00333300160018cd0032ea000d001ce10033b6000d002e550016ab00180028560012d8001700284800130d000f002eb70017b80009002c4f0013d10013002eb40017f60013002c560017f4001b00291f0013bb0013002c250018260014002eb800235e0005002c77001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2077 : Good s t2077 := shift hs t2077 2147516416 0x121d00587b001000171f0057d7000a0012c80057fa001800131600583a001700134100585e000a000fc700349f000700148900323f00120016cf0031ac001d001b640031a800030016dc00319200120017510031cd00090017450031ba0012001bc80031a600180016de0031a5000d0017ee0031db00190017b60031f90002002118003290001e001c890031f4000f001cc20032020016001c610032040010001c840032a9000300186700321e000d0018480032480018001d0d00333300080018cd0032ea000d001ce10033b6001d002e550016ab0006002bfb00127c0003002bce0012fc00060028560012d8001200284800130d0017002bf1001a5b00090028790015e2001b002bec001a890002002c4f0013d10002002eb40017f6000b002c560017f4000100291f0013bb0003002c25001826000b002eb800235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2078 : Good s t2078 := shift hs t2078 2147517440 0x12c80074e50003001c890057d7000e00186700583a001900184800585e0013002b850031a5001a002c84003202001a002c420032040015002c56003333001a00291f0032ea0001002c250033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2079 : Good s t2079 := shift hs t2079 2147516416 0x14000074e5000200128f0057e4001c00171f0057d700040012c80057fa001b00131600583a001600134100585e000d000fc700349f001500148900323f000a0016cf0031ac000a0016dc0031920015001bc80031a600180017ee0031db00050017b60031f900020021180032900013001c890031f40009001cc20032020018001c610032040011001c840032a9001400186700321e0002001848003248000c001d0d00333300060018cd0032ea000b001ce10033b6000b002e550016ab0007002b850016fc0018002bf1001a5b001b0028790015e20013002bec001a890014002c8400139a0018002c420013970011002eb70017b8000e002c4f0013d1000b002eb40017f6000b002c560017f4001c00291f0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2080 : Good s t2080 := Bundle.recover ready fiveMask_ok wiredM15R18S0 20 (by decide) t2080 p22 (by decide +kernel) (by decide +kernel)
lemma q2081 : Good s t2081 := Bundle.recover ready fiveMask_ok wiredM15R18S0 25 (by decide) t2081 q2080 (by decide +kernel) (by decide +kernel)
lemma p285 : Good s v285 := Short.verify (d:=stride) hs stream_ok v285 [(0x3a5a3ec608abbd913b5c6870de8eef5451f228289f0568000000000000000000000000000000000,packedGroup1), (0x16001c0,packedGroup2), (0x6014a82a03940f02a6f00c17b83d168000073aea1fb506315e78bca000002c00000000000000000,packedGroup3), (0x86f374697368160ba44600f600016005800000000004007800283a000000000000100000040c2017,group4), (0x1a504282b2a14740537a15db79c26ae54ae7ac7a3ce8992a3647097cbc0a1001c03c3d0eb2a066b4,group5), (0x2d800efa80000007800093c000032b2822461f16ddd55e21e37a2900c9978b793578b08b47c8e5f5,group6), (0x59c632b039b6e8e0ca16bca85f5800849ea5da7695c000000062800244140268073c1a4bc0723486,group7), (0x5c801869f1bd0ef7f4f7272b95863e36b158850284ae2db737023a22f679b783d215ea4a5f94bbaa,group8), (0x7a90024c00901a28f129078fcca405002c000a2000019,group9), (0x800000000000000000000000000000000000000000000000000000000000000000000,group10), (0x1005c4a95505a00ac48030340002e000bd00000000000,group11), (0x41d0f9257b2c6541d46e497c10f927cb1dab4ddad1fdeef4011540500000000000000003c0058000,group13), (0x38431501b626a12f6de41261b01f52cbb6ab857d480c33e3b22d2f90b9a28e8b82fa873864f5a5af,group14), (0x124a45b53b19a94f5ed421276a2ca81bf9c453408065066fa2b99e06000e00c0007400000c000000,group15), (0x1811052ae0342720352a82056ca727abd74ddde91a96917b13d1fda10343d4acbb1b33a4d929b12,group16), (0x5dd5d78dd6cc4d17991db2a9b007494023715d4c22ea7cf5fa7b8d040291cf012602d559eeb3838c,group17), (0xeb8175033e02160b48e0ae5501501ec94514755d0023dbc249427b693ef053bda080431a4b484ef3,group18), (0xb5814c9009a4c12c81720380bb801b02f4fb74003800c0452005811502eb0442053957008b506580,group19), (0xd40bf40a04d40482a018080193a4d5c481fa39b792335121a1cdd8ba1a82406dca4fcab00,group20), (0x31c10025c0a80e60481200252e61004d41c05b801dc01042c0601c089c0b915e6afa000001a582e0,group21), (0x28eb2200510c1b67c5e483cd261977f6819adc00b8a6005ae00694007b809825603760cb81d00220,group22), (0x2f967d817ccb312f02cd3766331b0c8f1d90b7856b536c4f3e3c7804812893e83603805b7bd26c32,group23), (0x60280801e5d0140c400005800000000000000000000000000000000003bc03a60ebb336ecb869810,group24), (0xeabb324c004fa7e7e28f883600000f0000002c56ef82f88000000000000000060d801c95c17002cf,group25), (0x917dd37717814c000018502f606c00000000000000000001afd51e0160ef092a88812001c49002ed,group26), (0x572a69ea61b2153e0bbaf604dbbb24d02422e6e306c04d878e5db4de281a7d41a170f38613a3be05,group27), (0xf025b2068b0030601b81edc162aec6b05040ce04407503e83d8331c746851,group28), (0xb04c58221b3d9b104cbe8eaeba32d54d222f4e1059a684ebc6ba07c792fd2b8bef0411049dee4000,group29), (0xf2690eb8ca3e051faea90bdea139bf5c,group30), (0xa966b025725dcda2dee2ad38aaade2343b6738f9d9229590f6880000000000000000000000000000,group31), (0x5e80002400000000501503b000000000000000000000000000ccf60e1d7d81ab4ce8fa6e8a4,group32), (0x19380005341db290c000000000001000066c000160001c100000c0000ae420280000000000000,group33), (0x31000055000025700000c8000ed4000380005e20680007300006800002e0000d1e0000018000370d,group34), (0x5f8864edda8000000000001b00004e0000a6000001c60280002804d01c00010d00005e0000,group35)] (Packet.join (Packet.add 2 q2042 (Packet.add 29 q2043 (Packet.add 20 q2044 (Packet.add 20 q2045 (Packet.add 4 q2046 (Packet.add 11 q2047 (Packet.add 15 q2048 (Packet.add 29 q2049 (Packet.add 29 q2050 (Packet.add 18 q2053 (Packet.add 21 q2054 (Packet.add 28 q2056 (Packet.add 1 q2059 (Packet.add 20 q2062 (Packet.add 27 q2063 (Packet.add 24 q2064 (partial_zero s))))))))))))))))) (Packet.add 27 q2065 (Packet.add 25 q2066 (Packet.add 13 q2068 (Packet.add 21 q2071 (Packet.add 15 q2073 (Packet.add 3 q2074 (Packet.add 6 q2075 (Packet.add 9 q2076 (Packet.add 8 q2077 (Packet.add 16 q2078 (Packet.add 8 q2079 (Packet.add 19 q2081 (partial_zero s)))))))))))))) (by decide +kernel)
def cells36 : List ℕ := [rawCell2304, rawCell2305, rawCell2306, rawCell2307, rawCell2308, rawCell2309, rawCell2310, rawCell2311, rawCell2312, rawCell2313, rawCell2314, rawCell2315, rawCell2316, rawCell2317, rawCell2318, rawCell2319, rawCell2320, rawCell2321, rawCell2322, rawCell2323, rawCell2324, rawCell2325, rawCell2326, rawCell2327, rawCell2328, rawCell2329, rawCell2330, rawCell2331, rawCell2332, rawCell2333, rawCell2334, rawCell2335, rawCell2336, rawCell2337, rawCell2338, rawCell2339, rawCell2340, rawCell2341, rawCell2342, rawCell2343, rawCell2344, rawCell2345, rawCell2346, rawCell2347, rawCell2348, rawCell2349, rawCell2350, rawCell2351, rawCell2352, rawCell2353, rawCell2354, rawCell2355, rawCell2356, rawCell2357, rawCell2358, rawCell2359, rawCell2360, rawCell2361, rawCell2362, rawCell2363, rawCell2364, rawCell2365, rawCell2366, rawCell2367]
def group36 : Short.Bucket s stream stride := ⟨cells36,by decide +kernel,directPush (x:=rawCell2304) (by decide +kernel) q2020 (directPush (x:=rawCell2305) (by decide +kernel) q2021 (directPush (x:=rawCell2306) (by decide +kernel) q2022 (directPush (x:=rawCell2307) (by decide +kernel) q2023 (directPush (x:=rawCell2308) (by decide +kernel) q2024 (directPush (x:=rawCell2309) (by decide +kernel) q2025 (directPush (x:=rawCell2310) (by decide +kernel) q2026 (directPush (x:=rawCell2311) (by decide +kernel) q2027 (directPush (x:=rawCell2312) (by decide +kernel) q2028 (directPush (x:=rawCell2313) (by decide +kernel) q2029 (directPush (x:=rawCell2314) (by decide +kernel) q2030 (directPush (x:=rawCell2315) (by decide +kernel) q2031 (directPush (x:=rawCell2316) (by decide +kernel) q2032 (directPush (x:=rawCell2317) (by decide +kernel) q2033 (directPush (x:=rawCell2318) (by decide +kernel) q2034 (directPush (x:=rawCell2319) (by decide +kernel) q2035 (directPush (x:=rawCell2320) (by decide +kernel) q2036 (directPush (x:=rawCell2321) (by decide +kernel) q2037 (directPush (x:=rawCell2322) (by decide +kernel) q2038 (directPush (x:=rawCell2323) (by decide +kernel) q2039 (directPush (x:=rawCell2324) (by decide +kernel) q2040 (directPush (x:=rawCell2325) (by decide +kernel) q2041 (directPush (x:=rawCell2326) (by decide +kernel) p284 (directPush (x:=rawCell2327) (by decide +kernel) q2042 (directPush (x:=rawCell2328) (by decide +kernel) q2043 (directPush (x:=rawCell2329) (by decide +kernel) q2044 (directPush (x:=rawCell2330) (by decide +kernel) q2045 (directPush (x:=rawCell2331) (by decide +kernel) q2046 (directPush (x:=rawCell2332) (by decide +kernel) q2047 (directPush (x:=rawCell2333) (by decide +kernel) q2048 (directPush (x:=rawCell2334) (by decide +kernel) q2049 (directPush (x:=rawCell2335) (by decide +kernel) q2050 (directPush (x:=rawCell2336) (by decide +kernel) q2051 (directPush (x:=rawCell2337) (by decide +kernel) q2052 (directPush (x:=rawCell2338) (by decide +kernel) q2053 (directPush (x:=rawCell2339) (by decide +kernel) q2054 (directPush (x:=rawCell2340) (by decide +kernel) q2055 (directPush (x:=rawCell2341) (by decide +kernel) q2056 (directPush (x:=rawCell2342) (by decide +kernel) q2057 (directPush (x:=rawCell2343) (by decide +kernel) q2058 (directPush (x:=rawCell2344) (by decide +kernel) q2059 (directPush (x:=rawCell2345) (by decide +kernel) q2060 (directPush (x:=rawCell2346) (by decide +kernel) q2061 (directPush (x:=rawCell2347) (by decide +kernel) q2062 (directPush (x:=rawCell2348) (by decide +kernel) q2063 (directPush (x:=rawCell2349) (by decide +kernel) q2064 (directPush (x:=rawCell2350) (by decide +kernel) q2065 (directPush (x:=rawCell2351) (by decide +kernel) q2066 (directPush (x:=rawCell2352) (by decide +kernel) q2067 (directPush (x:=rawCell2353) (by decide +kernel) q2068 (directPush (x:=rawCell2354) (by decide +kernel) q2069 (directPush (x:=rawCell2355) (by decide +kernel) q2070 (directPush (x:=rawCell2356) (by decide +kernel) q2071 (directPush (x:=rawCell2357) (by decide +kernel) q2072 (directPush (x:=rawCell2358) (by decide +kernel) q2073 (directPush (x:=rawCell2359) (by decide +kernel) q2074 (directPush (x:=rawCell2360) (by decide +kernel) q2075 (directPush (x:=rawCell2361) (by decide +kernel) q2076 (directPush (x:=rawCell2362) (by decide +kernel) q2077 (directPush (x:=rawCell2363) (by decide +kernel) q2078 (directPush (x:=rawCell2364) (by decide +kernel) q2079 (directPush (x:=rawCell2365) (by decide +kernel) q2080 (directPush (x:=rawCell2366) (by decide +kernel) q2081 (directPush (x:=rawCell2367) (by decide +kernel) p285 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q2082 : Good s t2082 := Bundle.recover ready fiveMask_ok wiredM15R21S1 45 (by decide) t2082 p285 (by decide +kernel) (by decide +kernel)
lemma q2083 : Good s t2083 := shift hs t2083 36507254784 0x10860074e500030018c70057d7000e00148900583a00190014c100585e00130024670031a5001a0028c6003202001a0028c200320400150028c4003333001a0025ae0032ea00010028a90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2084 : Good s t2084 := shift hs t2084 36507287552 0x18c70074e50003002d960057d7000e0028c600583a00190028c200585e0013003e900031a5001a00449b003202001a00447200320400150043cb003333001a003eef0032ea00010043e90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2085 : Good s t2085 := Bundle.recover ready fiveMask_ok wiredM15R18S0 30 (by decide) t2085 q1888 (by decide +kernel) (by decide +kernel)
lemma q2086 : Good s t2086 := Bundle.recover ready fiveMask_ok wiredM15R18S0 35 (by decide) t2086 q1891 (by decide +kernel) (by decide +kernel)
lemma q2087 : Good s t2087 := Bundle.recover ready fiveMask_ok wiredM15R18S0 40 (by decide) t2087 q1894 (by decide +kernel) (by decide +kernel)
lemma p286 : Good s v286 := Short.verify (d:=stride) hs stream_ok v286 [(0x58000000000000000000000000000,group36)] (Packet.add 9 q2082 (Packet.add 22 q2084 (Packet.add 28 q2085 (Packet.add 18 q2086 (Packet.add 5 q2087 (partial_zero s)))))) (by decide +kernel)
lemma q2088 : Good s t2088 := Bundle.recover ready fiveMask_ok wiredM15R6S0 25 (by decide) t2088 p99 (by decide +kernel) (by decide +kernel)
lemma q2089 : Good s t2089 := Bundle.recover ready fiveMask_ok wiredM15R21S1 50 (by decide) t2089 q404 (by decide +kernel) (by decide +kernel)
lemma q2090 : Good s t2090 := Bundle.recover ready fiveMask_ok wiredM15R9S0 15 (by decide) t2090 q594 (by decide +kernel) (by decide +kernel)
lemma q2091 : Good s t2091 := shift hs t2091 2147516416 0x14000074e5000300171f0057d7000e00131600583a001900134100585e00130016de0031a5001a001cc2003202001a001c610032040015001d0d003333001a0018cd0032ea0001001ce10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2092 : Good s t2092 := shift hs t2092 2147549184 0x171f0074e500030021180057d7000e001cc200583a0019001c6100585e0013002be10031a5001a002ecb003202001a002ef10032040015002eb7003333001a002c4f0032ea0001002eb40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2093 : Good s t2093 := Bundle.recover ready fiveMask_ok wiredM15R18S0 45 (by decide) t2093 p23 (by decide +kernel) (by decide +kernel)
lemma q2094 : Good s t2094 := Bundle.recover ready fiveMask_ok wiredM15R18S0 50 (by decide) t2094 q2093 (by decide +kernel) (by decide +kernel)
lemma q2095 : Good s t2095 := Bundle.recover ready fiveMask_ok wiredM15R18S0 55 (by decide) t2095 p24 (by decide +kernel) (by decide +kernel)
lemma q2096 : Good s t2096 := Bundle.recover ready fiveMask_ok wiredM15R18S1 0 (by decide) t2096 q2095 (by decide +kernel) (by decide +kernel)
lemma q2097 : Good s t2097 := Bundle.recover ready fiveMask_ok wiredM15R18S1 5 (by decide) t2097 p25 (by decide +kernel) (by decide +kernel)
lemma q2098 : Good s t2098 := Bundle.recover ready fiveMask_ok wiredM15R18S1 10 (by decide) t2098 q2097 (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
