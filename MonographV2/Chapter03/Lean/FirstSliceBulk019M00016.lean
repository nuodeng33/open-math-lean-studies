module
public import FirstSliceBulk019M00015
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
def rawCell2386 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x7abbe90209413531904dec969680e2cb6322642f0702cb98f5507958f2b55617000000000000000,1), (0x1400120,2), (0x280020300d9c03003220600c9806638000454358cb0fce374381afc8c0004800000000000000000,3), (0x47aa5c5a2240260b8339029a00022000000000000004003e40283400000e001a00700000360b3c03,4), (0xf78116ecdb6de6bb7496ab27e590b2b7de8d200a87b6984dc28a5a3180bd000d7d3d28adb00398e,5), (0x56420374e004000680005b000003bce01ac38a7de679cbd25cb65bd54e37bf122acf85deb6e0e636,6), (0xc462f6c8e66be01869d1cdb3a0c000a9ca735bacf23b555028a6800a580100780044186b70f83d04,7), (0x8a414a0b1d73af0179fc062bc976766c0424b2a17aa90e452b41b88850908c69c92f2275708a08b5,8), (0x2b480ebc008034795937054471200500120021c000000,9), (0x800000000000000000000000000000000000000000000000000000000000000000000,10), (0xd8026b18cb0a4e15bbc018140003a0008f80000000000,11), (0x41ca923042250aeb4e0de822a657c51482a4dbbb8f297f5415568130000000000000000540020000,13), (0x86f06e0045c96e89146fec178eb4105aa680da6be482c4dc97c4423710374f8c91b6a639d37e80ec,14), (0xcb58cb9451a378236627008daac1b0e4ca3d5afb6c52f86fc9b6da0700100500002c00000a000000,15), (0x256b03c87075fc7805460299832848781412f0825042bab0fe753bdaeb362e762e8ddc532871d1d,16), (0x87919d782f396571d889841aea48a7ea1c2bce4b9be5b9f96f36eb3402298f811d82b56b9a6c82e6,17), (0x4f80e70293022805d08033f7a318009e7689f143275204c1fa6d1d70c5780582725d505a770a04e2,18), (0x168013096be18125022b0081a6801e054f17d400580050572000c04e00eb05600419b9070f904ec0,19), (0x8f8e201d201880001a40983c0a013ddf42b0ac5ba0ea19c6f84f02a5f4a1331ef27754a65c299060,20), (0x5900a06340082110780d10205bc4e0bec0f04c40ba80c062a0101e03d403b6247d13800041018379,21), (0x818c3c086d7c02e796977af01e9c6d2f81b60800934000678007486068a0501d300fa03ec0503e40,22), (0xe8bd54838cc5e8ea8349ad3dec3d0fbaa2e1843a3abab8cb5015d09cfa113013e07457dbabc0924b,23), (0x40080e80ed10260c1c00060000000000000000000000000000000000038a02260efb7529f19c9016,24), (0xd191530800a77d34e46ab901c0000e000003500d112b94000000000000000006040007b381200039,25), (0x72e29e0eab32e200001e382a655c0000000000000000000294885a02ac8335371780a002193000c9,26), (0x59a93c2b1d93d7836c8a13b6580d975035bab21902004d55e5d02cc5794a3ec9822ead76a842acc4,27), (0xc2011769652c80000012034780118402d80ae4105f94d43fca03d40bec56055e9301ee99c717ab7c,28), (0x299528bd9c44b3a033654ce865a228ce122c2e291be5b0efc034ca3e9678c430d0862225c869b182,29), (0x1ee6c49a7e343104dc3e23ad51f19c409,30), (0xda1cac40a0000002751dc34000000f86319f0921f762000000880000000000000000000000000000,31), (0xd3000074a0000000241e018202772d71b74a2a4c9ac9d9ab60d8360dc524f4ede62a2a2add5,32), (0xb38000d9c3a3a7160000000000038000102000380000240001640000f13ba180000000000000,33), (0x66c0004c20002cd00000580000040007400034e0a80001cc0004800079a000132d000004800077c2,34), (0x464eaaaec4000000000000160001d8000037400001b702c000500148300001d90000338000,35), (0x8e800ab44c1641e0018013e73e00140004039000f6d4a95786000000000000000000000000000000,36), (0x8098360a82a6c800000000,37)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v287 : ℕ := Short.expand stream stride rawCell2386
def rawCell2387 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2386)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2099 : ℕ := Short.expand stream stride rawCell2387
def rawCell2388 : ℕ := by
  run_tac
    let w := short (thin 10 0x256251a1320e7d443290c84de59ad3e8b5a3e46aa49d06a141a0c20341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2100 : ℕ := Short.expand stream stride rawCell2388
def rawCell2389 : ℕ := by
  run_tac
    let w := short (thin 28 0x53b9512572962e25e4ac4a99329651828551cd053f4a0f40543084c8351b50d3caa073fb40a894809f510b24320d7ea41a249061e59abbe834f7d16927c8d4dfa5a9bfbb5b3d86a7008d5093a02c28341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2101 : ℕ := Short.expand stream stride rawCell2389
def rawCell2390 : ℕ := by
  run_tac
    let w := short (thin 40 0x8869612572aa2e25c4ac4b7932954b2251e3050942c21d4ff4068e684931904a9aa12764430f3e835f690cbf0a027e943c80a83d0990b236a107954067f68351290c3ea20848641afd4874492033dc3437c368cf2cd49f41ab929c098226b637f008f91a13f4b4b7f76827b0d0e011a5927401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2102 : ℕ := Short.expand stream stride rawCell2390
def rawCell2391 : ℕ := by
  run_tac
    let w := short (thin 10 0x22e251a02a0e3fb43289484c79e0d1d935a3df6aafeed68f61a0c02341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2103 : ℕ := Short.expand stream stride rawCell2391
def rawCell2392 : ℕ := by
  run_tac
    let w := short (thin 35 0xa77288b2cae495ca48b89772b12da4ca56ac89558c14150b08291cd0abb22187da40afc2809fa509a02a094264308da845e550a1fda0244a418fa881921905bf520b12480e3cf06094e0dc113531bf828764d60f7da8be8b4e3e4696fd2d2dfddae1ec341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2104 : ℕ := Short.expand stream stride rawCell2392
def rawCell2393 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x1c355785800000000000000500000000,37)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v288 : ℕ := Short.expand stream stride rawCell2393
def rawCell2394 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 694)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2105 : ℕ := Short.expand stream stride rawCell2394
def rawCell2395 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 690)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2106 : ℕ := Short.expand stream stride rawCell2395
def rawCell2396 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 678)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2107 : ℕ := Short.expand stream stride rawCell2396
def rawCell2397 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 692)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2108 : ℕ := Short.expand stream stride rawCell2397
def rawCell2398 : ℕ := by
  run_tac
    let w := short (thin 10 0x208a5190f94e2d92b2d2854c3575d40ba1a0bed6a257ae841f509bc6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2109 : ℕ := Short.expand stream stride rawCell2398
def rawCell2399 : ℕ := by
  run_tac
    let w := short (thin 10 0x20e65192b94e7282b25b254c34b5d061eba81742a745ae84af50883ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2110 : ℕ := Short.expand stream stride rawCell2399
def rawCell2400 : ℕ := by
  run_tac
    let w := short (thin 28 0x915950f87295d6e5e41cca98229652b12d4278a531894f1472b04ae53487cad30594722c28a3de509ca0ab16c94d69429a663ae034b5b86aeaf0c3d5302e84c2fb5985eebb81c42610dad0e8b52895ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2111 : ℕ := Short.expand stream stride rawCell2400
def rawCell2401 : ℕ := by
  run_tac
    let w := short (thin 40 0x727960f872a9d6e5c41ccb7822954a8529e562592da15d13828613c548684a48ac9526262b0c94535b9cacb4c9426312bc28e53c95cab10f95060b2864585347bcac3941482d929ad28574cc753067ea3097d4c1a5ac83575b9c7ea911dd766a7a8a05d0105f6ab0bdd4303880c21b559d16a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2112 : ℕ := Short.expand stream stride rawCell2401
def rawCell2402 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d6e518a394e22c2b23de54ccf75d3fa21a7e642a17baea071008436a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2113 : ℕ := Short.expand stream stride rawCell2402
def rawCell2403 : ℕ := by
  run_tac
    let w := short (thin 35 0x122b2884fcae3e1ca475b9770732da08a56aa14b5958954b68528278aab131586e728ad325098c4a98a39492572b043e54582caa1161421ef298e50518b64a5b4a14b331d4e67bae0e3f5d88eeb3353d68fe8861f9908861eae81741617daac2f75e40e201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2114 : ℕ := Short.expand stream stride rawCell2403
def rawCell2404 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x2cf1e580004b8dc0bd358816722c14212da058500fd000cdad0f722e1dac660076a4d2740000000,1), (0x1800300,2), (0x2c19381a0a800006b5602c0d6832608000bb1a2551636f538d3ba62340002400000000000000000,3), (0x564c752897f01601ad5c026c00010006000000000010007060782a0000030006002000000e0d601e,4), (0x449a833566c3e6c6f4fd8c9577ca7ccdee55b86d15683a1c42dec2409c1ea00091dd0ea006f03fd9,5), (0xb56e0b4f4003400e0c0026c00001f3b82ba6d46b5c25240ee989715a2d3e4450e1b6de6e52b519bd,6), (0x8add9660388e21651f28a3582f2c00671600b3d2965dd03b40b9c00af00a002203c01bc121bbc4c0,7), (0x9b407485dc9044dc1d51b7bdebf3b88e4e65f35a30e92782fd887942462f3c4ed914029bac2d23b0,8), (0xdf7c0b6c00e81394c760007cc1841400160073c00000d,9), (0x2800000000000000000000000000000000000000000000000000000000000000000000,10), (0x102a5a01e21ab48cba80002a000020068240000000000,11), (0xaa8cb630858a825abdfa789629f499949e9dc0ca01d9455c158a00100000000000000006800a0000,13), (0xd84c4e83517c86e1897ed3891cb3b646423cf82106e56840e8a075c25935092a9273c0cb38bbc867,14), (0xdba62e3b89b47343c2bb1dcc775d6b1a89c19fd24f58a6e88283d40c800606800054000014000000,15), (0x30e5001d804989e023b183baaf530af95645f4f2008ba3fd93db547f2207bbaa496b6f6819b1eb1,16), (0x87981825f4bc856d49e61f767efb8d489d66532404e6c45daa0283a502c74641d0005d6749b1027c,17), (0xd80004800c0002007b6005ebe390001005a5720b7a83e3cf6d2e06ac0171ba49bb0ceeb37215d7c3,18), (0x6480764349a60109031306416800030090b0180020008041e00580d0019d01600d2a3505432065c0,19), (0x2e0000600580004740682801000e31c63294515bb5598adc75c36964bb06754eb57783b9d21a20,20), (0x812003206800f04c00c800250fc080c190648004c1300320f000006c190fa911bfa00000048008,21), (0xae69ab837cef8b20f037f067a3cd301280c8bc000e200000600024b00aa05008404d406341605500,22), (0x289314012661dda10245993199cdc7e186ce94d5295b2761828f0c0681afd06d9380c049484ba3ba,23), (0xd0000983c9302a0f5c00048000000000000000000000000000000000006600d60259982a2ae2cc1e,24), (0x22c98be00068b020bac1e01000000100000433809e156e00000000000000003a04000ecd4100018b,25), (0xd5444991d0f56600000e5821202000000000000000000000a155820dba21ede8fe01a00476d00205,26), (0x91db1e5b88a8a5c3c1f6b9a0becdc1b02904bbb807817474c34c94532c0a0d00ad9a38f39aa887d5,27), (0x7b8504b6a3082da4a400018ba05a7e0772098c1ea76c17bb29033609bb7703c592002688e7915a0c,28), (0x97675f3fc88c8bc062e2cce4402063b7925c26e7755209c733c570f818e1a70320cde8acf099a900,29), (0x23a2de29e6b820582a22de942bd8c0546,30), (0x9b90cf1169f02b2cd307a4cd4c40688f15c4af5e680a45de0d00000000000000000000000000000,31), (0x8e40005b417f25e0469402c60d85882cd73047c5282541f000b3200d674f247c675b365baca,32), (0x180000bf8f75515c00000000000140003e80000c00010f0001aa000096acc881200000000000,33), (0xcf00000c000019100000b0000d0c0000c0000700d800031c0005c00018400033ce80000480003f50,34), (0x32936cba3c000000000000120001358000ee40000357054000300bd0040000560000888000,35), (0x16c1176c0025c09000a0e3d3370002000c0ea00021029bdaa4000000000000000000000000000000,36), (0x208ad8b28e8b80000000069c0b0120403000000000000,37)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v289 : ℕ := Short.expand stream stride rawCell2404
def rawCell2405 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 694)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2115 : ℕ := Short.expand stream stride rawCell2405
def rawCell2406 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 693)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2116 : ℕ := Short.expand stream stride rawCell2406
def rawCell2407 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 677)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2117 : ℕ := Short.expand stream stride rawCell2407
def rawCell2408 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x5969a6380e8f8c0d1704f7ce1de72ef193edf68ec810b927751fa3f3cad45c7768e564f42000000,1), (0x1a00380,2), (0x4c16802a09e8180093c00c14c013ac8000172fb44ccfe81eea8eeb4e00000c00000000000000000,3), (0x5cf7729028d0260e272802960002e001c000000000140019a0803c0000110004001400000203380f,4), (0xb732a214de72bc97e9e479ae19266d21cdeb6247f45f4b681a83f6dbcc1060002e5d54e6d7202ccb,5), (0x5ec400fa200080083d80b8000000bb4828a7de18322ccd2ab7f6addbd9ee1b8d9d5188ed64ef7358,6), (0xc197823b3516fcbe32b9d206d024005c1d7774ad7c8788c7129b4008b016016a0570119ccb2ba8a8,7), (0xb18191da21228ad2870c5492d90db740a8ff5264c15c269413ac662a1e9c6ab34f65685e5ac53781,8), (0xbf440c3000601423e3450501cc2c13000e0050a000010,9), (0xc000000000000000000000000000000000000000000000000000000000000000000000,10), (0xd007bb5a9d4751c62380d82e00038006c600000000000,11), (0xf704df5a93d5f6a552f59bed07be69bdd4a97ae32b3c3c2c0f600010000000000000000580078000,13), (0x6b72d30318275bce32a2a02a3384ee6aa493cd3a52a0dbb15cc32e0a189a92795c314835ea6b32ac,14), (0x39f93ee69a9394e07205511ed95e6743a1780ec7e06a81038ea84606001c01000050000018000000,15), (0x528a00179040d1c0025881191e6333012f090862ce500a1c50dea096c710e743af083ebd492458e,16), (0xdc25c3e5643d3991cf4b8d0f0e82f6a5aabdd0a044ed7d2c602b89bb832123008c802cc0f1ea033a,17), (0xd0c002001a0030007ac0063379dc0037b6533cc070c64705c025302eba98ddaa45be104d36f9c8bd,18), (0xe00537493e6c10980680400148007074753cc00480100074006c1ab02de075c0b833801f4802c20,19), (0xda2e4001400400006e40d82402801bb1396ed1cf7e74e6d93201ce36c974722052bfadc1c21c6dc0,20), (0x381000260300100400018003550e064807025e000810003a04800000006175b8bea400000058018,21), (0x51965400831074df0fc80f985c32cfed4139a8009c980002e0003d0036e08828b001805d01a01880,22), (0x376ceb82d99e225e81ba66ce6632381e79316b2ad6a4d89e7d70f20902502f926c0320b6b7b45c45,23), (0xd006058320680a0f5800034000000000000000000000000000000000019907260da667d5d51d3001,24), (0xdd36741c00974fdf453e182e00001e00000bb97483fcc18000000000000000360b80015740f002c7,25), (0x2abbb66e2f0a98000011a01ed05c000000000000000000035eaa7c0245de121701824003892001fa,26), (0xa656c3d4e26c287c9375ec49a7f268a80a454de605c08b8b3cb36bacd015f2c15265c70c6557782a,27), (0x5cb82c575793d2a42aa904b45019e1000c04f009372d5f5cd606c805c48800206d80b16638e85483,28), (0x6898a0c0377374304b0f456552a5efd05289aa7079ce0e74f5e18dd3d81e4e28c6e48e7c14c1d748,29), (0x1c5d21d61947d027d5dd216bd4273fab9,30), (0xb0497e513b3f0bda033c45a4ab10fda418e65072bee551f179c80000000000000000000000000000,31), (0xe8c0005a368222b0596c06e0078bd1d052a05094c35936f640aa1a0cbadb0b0f29d5d5d09a7,32), (0x9e80003bbbe800b7000000000006000033c0001600003d0000e60000701c3882d00000000000,33), (0xa9800019a0003b600000c8000dc0000580007a80c800034c0001c00072e0003479000000c0002a01,34), (0x17ba45f2988000000000001700010f000081c000028001c0004405a0260000260001b18000,35), (0x7e0076a7a62dc1d0006020cdda0001003c00e000defd6424db000000000000000000000000000000,36), (0x31f06641f12f81a000000000000ba048220601e00000000000,37)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v290 : ℕ := Short.expand stream stride rawCell2408
def rawCell2409 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2408)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2118 : ℕ := Short.expand stream stride rawCell2409
def rawCell2410 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x340000000000000000000a0000000000000000000000000000000,37)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v291 : ℕ := Short.expand stream stride rawCell2410
def rawCell2411 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2408)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2119 : ℕ := Short.expand stream stride rawCell2411
def rawCell2412 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2172)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2120 : ℕ := Short.expand stream stride rawCell2412
def rawCell2413 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2178)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2121 : ℕ := Short.expand stream stride rawCell2413
def rawCell2414 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2182)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2122 : ℕ := Short.expand stream stride rawCell2414
def rawCell2415 : ℕ := by
  run_tac
    let w := short (thin 10 0x4e0a1d5fa0e74e432e8884c6de0d141c1a2a282a55506a31da0944401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2123 : ℕ := Short.expand stream stride rawCell2415
def rawCell2416 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2189)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2124 : ℕ := Short.expand stream stride rawCell2416
def rawCell2417 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2194)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2125 : ℕ := Short.expand stream stride rawCell2417
def rawCell2418 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2198)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2126 : ℕ := Short.expand stream stride rawCell2418
def rawCell2419 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2203)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2127 : ℕ := Short.expand stream stride rawCell2419
def rawCell2420 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2207)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2128 : ℕ := Short.expand stream stride rawCell2420
def rawCell2421 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2210)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2129 : ℕ := Short.expand stream stride rawCell2421
def rawCell2422 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2214)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2130 : ℕ := Short.expand stream stride rawCell2422
def rawCell2423 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2219)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2131 : ℕ := Short.expand stream stride rawCell2423
def rawCell2424 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2223)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2132 : ℕ := Short.expand stream stride rawCell2424
def rawCell2425 : ℕ := by
  run_tac
    let w := short (thin 10 0x16d0a1d4da0e032d72091acdb960d11a41a27e82afd5068b3e00bd4401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2133 : ℕ := Short.expand stream stride rawCell2425
def rawCell2426 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2229)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2134 : ℕ := Short.expand stream stride rawCell2426
def rawCell2427 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2234)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2135 : ℕ := Short.expand stream stride rawCell2427
def rawCell2428 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2239)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2136 : ℕ := Short.expand stream stride rawCell2428
def rawCell2429 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2244)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2137 : ℕ := Short.expand stream stride rawCell2429
def rawCell2430 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2249)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2138 : ℕ := Short.expand stream stride rawCell2430
def rawCell2431 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2253)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2139 : ℕ := Short.expand stream stride rawCell2431
def rawCell2432 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2256)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2140 : ℕ := Short.expand stream stride rawCell2432
def rawCell2433 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2258)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2141 : ℕ := Short.expand stream stride rawCell2433
def rawCell2434 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2265)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2142 : ℕ := Short.expand stream stride rawCell2434
def rawCell2435 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2262)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2143 : ℕ := Short.expand stream stride rawCell2435
def rawCell2436 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2271)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2144 : ℕ := Short.expand stream stride rawCell2436
def rawCell2437 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2276)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2145 : ℕ := Short.expand stream stride rawCell2437
def rawCell2438 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2280)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2146 : ℕ := Short.expand stream stride rawCell2438
def rawCell2439 : ℕ := by
  run_tac
    let w := short (thin 10 0x2014a18fdeae252d72875acd0560d244c1a91982b3a706a676009d68a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2147 : ℕ := Short.expand stream stride rawCell2439
def rawCell2440 : ℕ := by
  run_tac
    let w := short (thin 10 0x1fbca18efeae404d724a5accf820d489c1a48982a7862ea74e00ccec01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2148 : ℕ := Short.expand stream stride rawCell2440
def rawCell2441 : ℕ := by
  run_tac
    let w := short (thin 28 0x28a290f62515e44ae3f79498052a4437ad57ef5520a6af1d3d703bfab47ef5d1f5ea71dbd4a42fa890135b1296ad43ad5b067060f820ba0ac0f91381291304e46609cb2c1b47e8272fd050f0c52ce9c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2149 : ℕ := Short.expand stream stride rawCell2441
def rawCell2442 : ℕ := by
  run_tac
    let w := short (thin 40 0x6c1420f62529e44ac3f7957805294d3081c86f592faebd5f9d46bf7ac97ff54b02eb217ed702bbab46675c8ebea2414d7c3a7abc77f5b0fdeb03ebd463b7ab485f5c2026a8252d5a875af60ce031f44033f980c7c10490560bc8a40946b8372730092260148cc0b9658028fd00e5fa059e18a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2150 : ℕ := Short.expand stream stride rawCell2442
def rawCell2443 : ℕ := by
  run_tac
    let w := short (thin 10 0x1e44a18e9eae1dbd7242face18e0d20741a41982b2cb0691fa00cbf401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2151 : ℕ := Short.expand stream stride rawCell2443
def rawCell2444 : ℕ := by
  run_tac
    let w := short (thin 35 0x514509f4cae3d89447912b6fde55a014a6b4c21521bd54bebaa97ef5a8bf6b8199d4a3afa89053598e9ea91dfd703f7ac4faf5a0edea2217d58809a9894b55a1d6ab83380f0c70624520da35c1393982881d06106608c89c0e48981723302e5960e23f401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2152 : ℕ := Short.expand stream stride rawCell2444
def rawCell2445 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2298)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2153 : ℕ := Short.expand stream stride rawCell2445
def rawCell2446 : ℕ := by
  run_tac
    let w := short (thin 10 0x4e1019d76ae3c4d72b25acdd3e0d43241a35716a77c2e8e3850c6a0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2154 : ℕ := Short.expand stream stride rawCell2446
def rawCell2447 : ℕ := by
  run_tac
    let w := short (thin 10 0x1f7ca189d6ae3edd72789acc9fe0d40341a86482a79e2e8ef8509c70a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2155 : ℕ := Short.expand stream stride rawCell2447
def rawCell2448 : ℕ := by
  run_tac
    let w := short (thin 10 0x6dd019dd6ae59cd727dbacdd0e0d1930ba80682b1ee2e8f3c509df0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2156 : ℕ := Short.expand stream stride rawCell2448
def rawCell2449 : ℕ := by
  run_tac
    let w := short (thin 28 0x2df290f14515eecae0dba097df2a44b1ad45b7551c2eaf0efd70775ab44eb5d1c9ea739ad4a2a5a896735b1f6ead3c4d5adf9061d0e0b93fc0f32615300d04e192099a70bb8c78270630523dc529e78a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2157 : ℕ := Short.expand stream stride rawCell2449
def rawCell2450 : ℕ := by
  run_tac
    let w := short (thin 40 0x6b12a0f14529eecac0dba177df294e2081c9635909a6bd174d462dbac8f03548e6eb20e9d70193ab4df75c894ea2385d7c1dfabceeb5b09d6b0393d46735ab454b5c2ce6a83edd5a789af5bf2033b04032b380ce870489fe0b9980a985083702b00a01a0143240b34e14318f00e0c605c7b8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2158 : ℕ := Short.expand stream stride rawCell2450
def rawCell2451 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d94a18916ae152d72743acdefe0d170c1a7cc82b18f06a0c6009850a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2159 : ℕ := Short.expand stream stride rawCell2451
def rawCell2452 : ℕ := by
  run_tac
    let w := short (thin 10 0x1eeca1877eae39ad722a5acddc20d41441a2e182a69c2ea31e00c18c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2160 : ℕ := Short.expand stream stride rawCell2452
def rawCell2453 : ℕ := by
  run_tac
    let w := short (thin 28 0x24e2910405144210e3dd9497652a54308550bf5521f6af464d701dfab448b5d2fc6a7393d4a83fa88e6b5b0a96ad3a1d5acfb061dc20bbdfc0f8288125c304df32099a00bb8738266942d0d3852c63c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2161 : ℕ := Short.expand stream stride rawCell2453
def rawCell2454 : ℕ := by
  run_tac
    let w := short (thin 40 0x6432a10405284210c3dd95776529478681e86109089ebd163d4685fac85b7548cb6b206bd7066bab43275c8726a243ed7c8c9abc3bf5b0916b05f8d46727ab507f5c1cd6a8152d5a743af59f6030f7c031ee80cee1049efe0bba1c0927f836e9f008b86013e640b3401430e700cd28559a70a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2162 : ℕ := Short.expand stream stride rawCell2454
def rawCell2455 : ℕ := by
  run_tac
    let w := short (thin 10 0x42101a326ae393d7283faccd405d45f41a8ca82a6802ea1ce009a50a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2163 : ℕ := Short.expand stream stride rawCell2455
def rawCell2456 : ℕ := by
  run_tac
    let w := short (thin 35 0x49c509a9cae410144108436f76559d94a69e1a15a18414227aa90bf5a835eb80c9d4a1c9a890fb59a326a90efd70245ac57e35a1c9ea241fd58735a9854b559d0eab67d80e6a02e1d0e0d93fc1374f82917d06232a08c1440e2e1816f9902cd005e439c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2164 : ℕ := Short.expand stream stride rawCell2456
def rawCell2457 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2358)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2165 : ℕ := Short.expand stream stride rawCell2457
def rawCell2458 : ℕ := by
  run_tac
    let w := short (thin 10 0x1dc8a19cbeae13ad7275dacc7ba0d432c1a32d16b00d06a192009ab8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2166 : ℕ := Short.expand stream stride rawCell2458
def rawCell2459 : ℕ := by
  run_tac
    let w := short (thin 10 0x1e28a19c2eae3bad72275acc7be0d16b8ba86582a64c2ea01a00c32401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2167 : ℕ := Short.expand stream stride rawCell2459
def rawCell2460 : ℕ := by
  run_tac
    let w := short (thin 28 0x20f290230816080ae3c51497722a538885458f552f3eaf43ed7070bab4e5f5d2326a70efd4a245a88eeb5b09d6ad3aed5a2fe2e07be0b8f740f2d71530cb04ccb459c1441b2e1826f99050c9852c03401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2168 : ℕ := Short.expand stream stride rawCell2460
def rawCell2461 : ℕ := by
  run_tac
    let w := short (thin 40 0x6472a023082a080ac3c51577722946e081e7110908d6bd3c7d462c7ac85d3548c36b2354d700d7ab43a75c86b6a25e7d7c87dabce175b1cbeb0464d461dfab448b5c1dd6a813ad5a75daf45fc533d040377c80c3df0487ba0bbb04092b3836ea300a196011968ab8288025c300df32059930a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2169 : ℕ := Short.expand stream stride rawCell2461
def rawCell2462 : ℕ := by
  run_tac
    let w := short (thin 10 0x2080a1a1f6ae0efd72245acdf920d45ac1a89982b051068b8600be6401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2170 : ℕ := Short.expand stream stride rawCell2462
def rawCell2463 : ℕ := by
  run_tac
    let w := short (thin 35 0x41e509bc0ae08c2048202b6f14559dc8a69b82159c4414235aa858f5a9aa6b80e9d4a1ada8979f59a1f6a9385d7072fac51935a077ea2122d58775a984eb559d76ab17f14efc9061d820d959c1375182916b0622660896b8ae86581665a2ae0a20e170c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2171 : ℕ := Short.expand stream stride rawCell2463
def rawCell2464 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2366)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2172 : ℕ := Short.expand stream stride rawCell2464
def rawCell2465 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2367)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2173 : ℕ := Short.expand stream stride rawCell2465
def rawCell2466 : ℕ := by
  run_tac
    let w := short (thin 10 0x46101af3eae385d7272face0fa0d1d30ba3ba16a5ae2ea196009968a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2174 : ℕ := Short.expand stream stride rawCell2466
def rawCell2467 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2381)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2175 : ℕ := Short.expand stream stride rawCell2467
def rawCell2468 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2383)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2176 : ℕ := Short.expand stream stride rawCell2468
def rawCell2469 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2385)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2177 : ℕ := Short.expand stream stride rawCell2469
def rawCell2470 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2386)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2178 : ℕ := Short.expand stream stride rawCell2470
def rawCell2471 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d38a186b6ae129d726cfacdcae0d159c1a75182b0a106a0560096c0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2179 : ℕ := Short.expand stream stride rawCell2471
def rawCell2472 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d04a1874eae37dd72253acdc620d3b041a2b382a6602ea14200c0ac01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2180 : ℕ := Short.expand stream stride rawCell2472
def rawCell2473 : ℕ := by
  run_tac
    let w := short (thin 28 0x1d8290de0515a9cae3a094974e2a52fe85444f551aa6af06bd701d3ab435b5d19aea70c9d4a1c9a88df75b094ead367d5a2002e1c620bb95c0f76081256704dd4609ba1c1b27f826e9f050cc052c28401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2181 : ℕ := Short.expand stream stride rawCell2473
def rawCell2474 : ℕ := by
  run_tac
    let w := short (thin 40 0x5f42a0de0529a9cac3a095774e29469e81e5fd091c16bd11ad46227ac84d3548ac6b234ed706b9ab4e6f5c9c26a2354d7c0d7abc3a75b06b6b0335d46193ab43935c1beea8129d5a6cfaf44005337e40374780ce31049cae0b9578a97f58363de288ace013a8c0b7438024ff00dd3e059980a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2182 : ℕ := Short.expand stream stride rawCell2474
def rawCell2475 : ℕ := by
  run_tac
    let w := short (thin 10 0x1a9ca1835eae0c9d721c9acc5745d0f7c1a1ee82ae870689fe00ba7c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2183 : ℕ := Short.expand stream stride rawCell2475
def rawCell2476 : ℕ := by
  run_tac
    let w := short (thin 35 0x3b05082b90e3781446a72b6e82559d38a69a7a1597f414705aa844f5a9a76b839bd4a709a88d5359835ea90e9d701adac4cd75a064ea20e4d586fba984a7559b3eab10014e2ba2e0abc5dbfac131ef1683df0607ba08bb040e2b3816ea302dd0e0e13fc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2184 : ℕ := Short.expand stream stride rawCell2476
def rawCell2477 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2404)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2185 : ℕ := Short.expand stream stride rawCell2477
def rawCell2478 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2408)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2186 : ℕ := Short.expand stream stride rawCell2478
def rawCell2479 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x2cde63dd6512b4549d543221b2000000000000000000000000000000000000000000000000000000,37), (0x394b42caa8d4355b5231967b8c1811eac922e9154f35326c17596a69483,38)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v292 : ℕ := Short.expand stream stride rawCell2479
def rawCell2480 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2404)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2187 : ℕ := Short.expand stream stride rawCell2480
def rawCell2481 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2167)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2188 : ℕ := Short.expand stream stride rawCell2481
def rawCell2482 : ℕ := by
  run_tac
    let w := short (thin 10 0xdf0a190794e2df2b25aa54da9cad3c515a7722aa36e869f7ca089c201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2189 : ℕ := Short.expand stream stride rawCell2482
def rawCell2483 : ℕ := by
  run_tac
    let w := short (thin 10 0x760a1b7814e7412b2e9c54cd735d074eba0d6d6a6fbae84a7509b3ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2190 : ℕ := Short.expand stream stride rawCell2483
def rawCell2484 : ℕ := by
  run_tac
    let w := short (thin 10 0x1bc0a19aa6ae0e9d721adacd9f60d3d041a77c82aec1068ace00ba8c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2191 : ℕ := Short.expand stream stride rawCell2484
def rawCell2485 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xde9c77b8b7ec1b15da49a96e02800000000000000000000000000000000000000000000000000000,37), (0x1400383be4e943877d12cd70e19cb0955999b5e1b9f5d939e8000000003ac7d7514,38)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v293 : ℕ := Short.expand stream stride rawCell2485
def rawCell2486 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2386)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2192 : ℕ := Short.expand stream stride rawCell2486
def rawCell2487 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2137)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2193 : ℕ := Short.expand stream stride rawCell2487
def rawCell2488 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2194 : ℕ := Short.expand stream stride rawCell2488
def rawCell2489 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2150)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2195 : ℕ := Short.expand stream stride rawCell2489
def rawCell2490 : ℕ := by
  run_tac
    let w := short (thin 10 0x564a1ba220e7b943357084c9ae0d463b5a28882a693068bea00beec01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2196 : ℕ := Short.expand stream stride rawCell2490
def rawCell2491 : ℕ := by
  run_tac
    let w := short (thin 10 0x684a1ba720e00ad72f7284c9160d15541a8c76ab073068d260097d401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2197 : ℕ := Short.expand stream stride rawCell2491
def rawCell2492 : ℕ := by
  run_tac
    let w := short (thin 28 0x727950270514278ae0d09491592a498c8545775555fa0f6dd430e9c835d110d54320772640ae9080802b5b3dca0dab841ad6f0609160b935c0f2aa81318ed4ca220992c41b8ba6a653d0520e6029a4c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2198 : ℕ := Short.expand stream stride rawCell2492
def rawCell2493 : ℕ := by
  run_tac
    let w := short (thin 40 0x7d32a0270528278ac0d09571592951cc51d319091ecebd17ed462bbac8667548ebeb2a9b4314ee8340cb5c8246a2abf43cdba83dd390b3a2210a86406e4c835d210c0056a87b941b570875ade0311a40327e80c48b0489ae0bbf54092cf836f5100a31da114440b258803174d0ca7a05c1cc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2199 : ℕ := Short.expand stream stride rawCell2493
def rawCell2494 : ℕ := by
  run_tac
    let w := short (thin 10 0x278a1b6ea0e726432e9084db820d418b5a87d6aa4b106a2e9a094f401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2200 : ℕ := Short.expand stream stride rawCell2494
def rawCell2495 : ℕ := by
  run_tac
    let w := short (thin 35 0xe4f2896d0ae09c14409e2b6342558564a6c731554c64147b3aa85775ad4da18032d4a091a8aafd09b6ea0974e430e88846a190a393202748418015a99ee505d5c20b6b780edc1061faa0d967c137a8829062d621f5a895540e8c769651102c9620e45d341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2201 : ℕ := Short.expand stream stride rawCell2495
def rawCell2496 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x42dc44ec2fbc28363b9b65f605800000000000000000000000000000000000000000000000000000,37), (0xad0f5bc38e83e4d0000ed9632e4a0f3ad96466442b49b4dab9c5707b37a3190bdd22f94808be3e78,38)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v294 : ℕ := Short.expand stream stride rawCell2496
def rawCell2497 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2367)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2202 : ℕ := Short.expand stream stride rawCell2497
def rawCell2498 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1635)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2203 : ℕ := Short.expand stream stride rawCell2498
def rawCell2499 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2102)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2204 : ℕ := Short.expand stream stride rawCell2499
def rawCell2500 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2107)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2205 : ℕ := Short.expand stream stride rawCell2500
def rawCell2501 : ℕ := by
  run_tac
    let w := short (thin 10 0x1734a19dc6ae060d7204faccd6e0d48141a99482b081068dba00c0fc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2206 : ℕ := Short.expand stream stride rawCell2501
def rawCell2502 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2381)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2207 : ℕ := Short.expand stream stride rawCell2502
def rawCell2503 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2383)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2208 : ℕ := Short.expand stream stride rawCell2503
def rawCell2504 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2385)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2209 : ℕ := Short.expand stream stride rawCell2504
def rawCell2505 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2127)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2210 : ℕ := Short.expand stream stride rawCell2505
def rawCell2506 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2132)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2211 : ℕ := Short.expand stream stride rawCell2506
def rawCell2507 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2146)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2212 : ℕ := Short.expand stream stride rawCell2507
def rawCell2508 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x78e0c932c32dc8970aa3bd2408000000000000000000000000000000000000000000000000000000,37), (0x16176776a704fd700007720a9bbfb2c556ec1a119098a65aa3cd7b2419eb44058ef06a857910c8fc,38), (0x205727beec32ab6,39)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v295 : ℕ := Short.expand stream stride rawCell2508
def rawCell2509 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 2408)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2213 : ℕ := Short.expand stream stride rawCell2509
def rawCell2510 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 564)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2214 : ℕ := Short.expand stream stride rawCell2510
def rawCell2511 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 565)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2215 : ℕ := Short.expand stream stride rawCell2511
def rawCell2512 : ℕ := by
  run_tac
    let w := short (thin 10 0x1898a1993eae0cfd7212face03e0d4a3c1a97682b33506919e00ca4c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2216 : ℕ := Short.expand stream stride rawCell2512
def rawCell2513 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 567)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2217 : ℕ := Short.expand stream stride rawCell2513
def rawCell2514 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 568)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2218 : ℕ := Short.expand stream stride rawCell2514
def rawCell2515 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 569)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2219 : ℕ := Short.expand stream stride rawCell2515
def rawCell2516 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 570)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2220 : ℕ := Short.expand stream stride rawCell2516
def rawCell2517 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 571)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2221 : ℕ := Short.expand stream stride rawCell2517
def rawCell2518 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 572)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2222 : ℕ := Short.expand stream stride rawCell2518
def rawCell2519 : ℕ := by
  run_tac
    let w := short (thin 10 0x2b501998eae3a0d7271bacd3fc5d4b7c1a95882a8902ea72e009fb8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2223 : ℕ := Short.expand stream stride rawCell2519
def rawCell2520 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 576)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2224 : ℕ := Short.expand stream stride rawCell2520
def rawCell2521 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 582)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2225 : ℕ := Short.expand stream stride rawCell2521
def rawCell2522 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 585)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2226 : ℕ := Short.expand stream stride rawCell2522
def rawCell2523 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 588)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2227 : ℕ := Short.expand stream stride rawCell2523
def rawCell2524 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 597)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2228 : ℕ := Short.expand stream stride rawCell2524
def rawCell2525 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 599)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2229 : ℕ := Short.expand stream stride rawCell2525
def rawCell2526 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2230 : ℕ := Short.expand stream stride rawCell2526
def rawCell2527 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 603)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2231 : ℕ := Short.expand stream stride rawCell2527
def rawCell2528 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 606)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2232 : ℕ := Short.expand stream stride rawCell2528
def rawCell2529 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x1e0b158c0ddc3cafc45333407c0000000000000000,39)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v296 : ℕ := Short.expand stream stride rawCell2529
def rawCell2530 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 2404)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2233 : ℕ := Short.expand stream stride rawCell2530
def rawCell2531 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 563)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2234 : ℕ := Short.expand stream stride rawCell2531
def rawCell2532 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1553)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2235 : ℕ := Short.expand stream stride rawCell2532
def rawCell2533 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 610)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2236 : ℕ := Short.expand stream stride rawCell2533
def rawCell2534 : ℕ := by
  run_tac
    let w := short (thin 10 0x874a1bdea0e0b4d72103ace2e9ad1bfc1a37282b27706a39a00c6c401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2237 : ℕ := Short.expand stream stride rawCell2534
def rawCell2535 : ℕ := by
  run_tac
    let w := short (thin 10 0x1944a182a6ae31ed72169acc9620d44ac1a37f82a71a2ea4ee00c73401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2238 : ℕ := Short.expand stream stride rawCell2535
def rawCell2536 : ℕ := by
  run_tac
    let w := short (thin 28 0x7cd9503745146dcae32894921d2a50fa85476f550306af7844300a9ab5ef50d01bea704ad4afd0808c7b5b05a6ad081d5a4690609620bc5d34f8958126ff04cdca09c3bc1b3b482672b050e3452c9dc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2239 : ℕ := Short.expand stream stride rawCell2536
def rawCell2537 : ℕ := by
  run_tac
    let w := short (thin 40 0x7ef2a03745286dcac32895721d2944d481e1f5090ccebd1dfd463b7ac9013549296b274e430e4c83402b5cbdca02060d7cf0883c1535b3dea10037d46095ab5fa10c18f6a80b4d5a103af48d2031554038c768c4b104a2e9abc1cc093498365f5008dfe011b940b87780276900ce56059c68a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2240 : ℕ := Short.expand stream stride rawCell2537
def rawCell2538 : ℕ := by
  run_tac
    let w := short (thin 10 0x708a1bb8a0e7e84320e7accade0d4af35a2f982a769068e5600c34c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2241 : ℕ := Short.expand stream stride rawCell2538
def rawCell2539 : ℕ := by
  run_tac
    let w := short (thin 10 0x6dca1bc220e04ad72fd084ca3a0d181c1a95e6ab0ef068ed2009cac01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2242 : ℕ := Short.expand stream stride rawCell2539
def wireM16R21S0 : ℕ × ℕ := by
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
    let x ← collect [2386, 2408]
    let y ← collect [2387, 2409]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM16R21S0 : Bundle.Follows s 34359738368 wireM16R21S0.1 wireM16R21S0.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

def wireM16R3S0 : ℕ × ℕ := by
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
    let x ← collect [694, 693]
    let y ← collect [2394, 2406]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM16R3S0 : Bundle.Follows s 32 wireM16R3S0.1 wireM16R3S0.2 :=
  Bundle.follow readyGate3 (by decide +kernel) (by decide +kernel)

def wireM16R9S0 : ℕ × ℕ := by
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
    let x ← collect [690, 692]
    let y ← collect [2395, 2397]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM16R9S0 : Bundle.Follows s 32768 wireM16R9S0.1 wireM16R9S0.2 :=
  Bundle.follow readyGate9 (by decide +kernel) (by decide +kernel)

def wireM16R12S0 : ℕ × ℕ := by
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
    let x ← collect [678, 677, 2408, 2404]
    let y ← collect [2396, 2407, 2509, 2530]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM16R12S0 : Bundle.Follows s 1048576 wireM16R12S0.1 wireM16R12S0.2 :=
  Bundle.follow readyGate12 (by decide +kernel) (by decide +kernel)

def wireM16R15S0 : ℕ × ℕ := by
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
    let x ← collect [2408, 2404, 2386, 2367, 2381, 2383, 2385]
    let y ← collect [2411, 2480, 2486, 2497, 2502, 2503, 2504]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM16R15S0 : Bundle.Follows s 33554432 wireM16R15S0.1 wireM16R15S0.2 :=
  Bundle.follow readyGate15 (by decide +kernel) (by decide +kernel)

def wireM16R18S0 : ℕ × ℕ := by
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
    let x ← collect [2172, 2178, 2182, 2189, 2194, 2198, 2203, 2207, 2210, 2214, 2219, 2223]
    let y ← collect [2412, 2413, 2414, 2416, 2417, 2418, 2419, 2420, 2421, 2422, 2423, 2424]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM16R18S0 : Bundle.Follows s 1073741824 wireM16R18S0.1 wireM16R18S0.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

def wireM16R18S1 : ℕ × ℕ := by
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
    let x ← collect [2229, 2234, 2239, 2244, 2249, 2253, 2256, 2258, 2265, 2262, 2271, 2276]
    let y ← collect [2426, 2427, 2428, 2429, 2430, 2431, 2432, 2433, 2434, 2435, 2436, 2437]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM16R18S1 : Bundle.Follows s 1073741824 wireM16R18S1.1 wireM16R18S1.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

def wireM16R18S2 : ℕ × ℕ := by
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
    let x ← collect [2280, 2298, 2358, 2366, 2367, 2381, 2383, 2385, 2386, 2404, 2408, 2167]
    let y ← collect [2438, 2445, 2457, 2464, 2465, 2467, 2468, 2469, 2470, 2477, 2478, 2481]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM16R18S2 : Bundle.Follows s 1073741824 wireM16R18S2.1 wireM16R18S2.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

def wireM16R18S3 : ℕ × ℕ := by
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
    let x ← collect [2137, 2141, 2150, 1635, 2102, 2107, 2127, 2132, 2146, 564, 565, 567]
    let y ← collect [2487, 2488, 2489, 2498, 2499, 2500, 2505, 2506, 2507, 2510, 2511, 2513]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM16R18S3 : Bundle.Follows s 1073741824 wireM16R18S3.1 wireM16R18S3.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

def wireM16R18S4 : ℕ × ℕ := by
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
    let x ← collect [568, 569, 570, 571, 572, 576, 582, 585, 588, 597, 599, 601]
    let y ← collect [2514, 2515, 2516, 2517, 2518, 2520, 2521, 2522, 2523, 2524, 2525, 2526]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM16R18S4 : Bundle.Follows s 1073741824 wireM16R18S4.1 wireM16R18S4.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

def wireM16R18S5 : ℕ × ℕ := by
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
    let x ← collect [603, 606, 563, 1553, 610]
    let y ← collect [2527, 2528, 2531, 2532, 2533]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM16R18S5 : Bundle.Follows s 1073741824 wireM16R18S5.1 wireM16R18S5.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

lemma p287 : Good s v287 := Short.verify (d:=stride) hs stream_ok v287 [(0x7abbe90209413531904dec969680e2cb6322642f0702cb98f5507958f2b55617000000000000000,packedGroup1), (0x1400120,packedGroup2), (0x280020300d9c03003220600c9806638000454358cb0fce374381afc8c0004800000000000000000,packedGroup3), (0x47aa5c5a2240260b8339029a00022000000000000004003e40283400000e001a00700000360b3c03,group4), (0xf78116ecdb6de6bb7496ab27e590b2b7de8d200a87b6984dc28a5a3180bd000d7d3d28adb00398e,group5), (0x56420374e004000680005b000003bce01ac38a7de679cbd25cb65bd54e37bf122acf85deb6e0e636,group6), (0xc462f6c8e66be01869d1cdb3a0c000a9ca735bacf23b555028a6800a580100780044186b70f83d04,group7), (0x8a414a0b1d73af0179fc062bc976766c0424b2a17aa90e452b41b88850908c69c92f2275708a08b5,group8), (0x2b480ebc008034795937054471200500120021c000000,group9), (0x800000000000000000000000000000000000000000000000000000000000000000000,group10), (0xd8026b18cb0a4e15bbc018140003a0008f80000000000,group11), (0x41ca923042250aeb4e0de822a657c51482a4dbbb8f297f5415568130000000000000000540020000,group13), (0x86f06e0045c96e89146fec178eb4105aa680da6be482c4dc97c4423710374f8c91b6a639d37e80ec,group14), (0xcb58cb9451a378236627008daac1b0e4ca3d5afb6c52f86fc9b6da0700100500002c00000a000000,group15), (0x256b03c87075fc7805460299832848781412f0825042bab0fe753bdaeb362e762e8ddc532871d1d,group16), (0x87919d782f396571d889841aea48a7ea1c2bce4b9be5b9f96f36eb3402298f811d82b56b9a6c82e6,group17), (0x4f80e70293022805d08033f7a318009e7689f143275204c1fa6d1d70c5780582725d505a770a04e2,group18), (0x168013096be18125022b0081a6801e054f17d400580050572000c04e00eb05600419b9070f904ec0,group19), (0x8f8e201d201880001a40983c0a013ddf42b0ac5ba0ea19c6f84f02a5f4a1331ef27754a65c299060,group20), (0x5900a06340082110780d10205bc4e0bec0f04c40ba80c062a0101e03d403b6247d13800041018379,group21), (0x818c3c086d7c02e796977af01e9c6d2f81b60800934000678007486068a0501d300fa03ec0503e40,group22), (0xe8bd54838cc5e8ea8349ad3dec3d0fbaa2e1843a3abab8cb5015d09cfa113013e07457dbabc0924b,group23), (0x40080e80ed10260c1c00060000000000000000000000000000000000038a02260efb7529f19c9016,group24), (0xd191530800a77d34e46ab901c0000e000003500d112b94000000000000000006040007b381200039,group25), (0x72e29e0eab32e200001e382a655c0000000000000000000294885a02ac8335371780a002193000c9,group26), (0x59a93c2b1d93d7836c8a13b6580d975035bab21902004d55e5d02cc5794a3ec9822ead76a842acc4,group27), (0xc2011769652c80000012034780118402d80ae4105f94d43fca03d40bec56055e9301ee99c717ab7c,group28), (0x299528bd9c44b3a033654ce865a228ce122c2e291be5b0efc034ca3e9678c430d0862225c869b182,group29), (0x1ee6c49a7e343104dc3e23ad51f19c409,group30), (0xda1cac40a0000002751dc34000000f86319f0921f762000000880000000000000000000000000000,group31), (0xd3000074a0000000241e018202772d71b74a2a4c9ac9d9ab60d8360dc524f4ede62a2a2add5,group32), (0xb38000d9c3a3a7160000000000038000102000380000240001640000f13ba180000000000000,group33), (0x66c0004c20002cd00000580000040007400034e0a80001cc0004800079a000132d000004800077c2,group34), (0x464eaaaec4000000000000160001d8000037400001b702c000500148300001d90000338000,group35), (0x8e800ab44c1641e0018013e73e00140004039000f6d4a95786000000000000000000000000000000,group36)] (Packet.add 25 q2088 (Packet.add 6 q2089 (Packet.add 21 q2090 (Packet.add 21 q2092 (Packet.add 27 q2094 (Packet.add 19 q2096 (Packet.add 4 q2098 (partial_zero s)))))))) (by decide +kernel)
lemma q2099 : Good s t2099 := Bundle.recover ready fiveMask_ok wiredM16R21S0 0 (by decide) t2099 p287 (by decide +kernel) (by decide +kernel)
lemma q2100 : Good s t2100 := shift hs t2100 36508270624 0x14240074e500030024880057d7000e00283600583a00190024e800585e0013003d8f0031a5001a003dca003202001a0039dd0032040015004312003333001a003e490032ea0001003e390033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2101 : Good s t2101 := shift hs t2101 36508270592 0x10070074e500080013f70057d700050013840057fa001c00142400583a00090013fe00585e001200292300323f00150024d5003192000a00284b003290000f0024670031f40018002488003202000d0024cf003204001a0027f70032a9000700245d00321e00050024ac003248000200283600333300160024e80032ea000d00284c0033b6000d0041e80016ab0018003d8f0012d80017003dc900130d000f003dca0017b800090039dd0013d10013003de20017f60013003df00017f4001b0039d10013bb0013003dfd001826001400431200235e0005003e49001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2102 : Good s t2102 := shift hs t2102 36508270592 0x135200587b00100013f70057d7000a0013840057fa001800142400583a00170013fe00585e000a001b2800349f000700292300323f00120028ba0031ac001d0025610031a800030024d500319200120025280031cd00090025970031ba00120027c60031a600180028010031a5000d00283c0031db00190028430031f9000200284b003290001e0024670031f4000f00248800320200160024cf00320400100027f70032a9000300245d00321e000d0024ac003248001800283600333300080024e80032ea000d00284c0033b6001d0041e80016ab0006003db100127c0003003dbc0012fc0006003d8f0012d80012003dc900130d0017004317001a5b0009003e1b0015e2001b004283001a8900020039dd0013d10002003de20017f6000b003df00017f400010039d10013bb0003003dfd001826000b00431200235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2103 : Good s t2103 := shift hs t2103 36508271616 0x13840074e500030024670057d7000e00245d00583a00190024ac00585e00130042ab0031a5001a0039ab003202001a0039d80032040015003df0003333001a0039d10032ea0001003dfd0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2104 : Good s t2104 := shift hs t2104 36508270592 0x10070074e500020018620057e4001c0013f70057d700040013840057fa001b00142400583a00160013fe00585e000d001b2800349f001500292300323f000a0028ba0031ac000a0024d500319200150027c60031a6001800283c0031db00050028430031f9000200284b00329000130024670031f4000900248800320200180024cf00320400110027f70032a9001400245d00321e00020024ac003248000c00283600333300060024e80032ea000b00284c0033b6000b0041e80016ab00070042ab0016fc0018004317001a5b001b003e1b0015e20013004283001a8900140039ab00139a00180039d80013970011003dca0017b8000e0039dd0013d1000b003de20017f6000b003df00017f4001c0039d10013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p288 : Good s v288 := Short.verify (d:=stride) hs stream_ok v288 [] (Packet.add 11 q2099 (Packet.add 20 p286 (Packet.add 24 q2100 (Packet.add 11 q2101 (Packet.add 21 q2102 (Packet.add 6 q2103 (Packet.add 28 q2104 (partial_zero s)))))))) (by decide +kernel)
lemma q2105 : Good s t2105 := Bundle.recover ready fiveMask_ok wiredM16R3S0 0 (by decide) t2105 p99 (by decide +kernel) (by decide +kernel)
lemma q2106 : Good s t2106 := Bundle.recover ready fiveMask_ok wiredM16R9S0 0 (by decide) t2106 q591 (by decide +kernel) (by decide +kernel)
lemma q2107 : Good s t2107 := Bundle.recover ready fiveMask_ok wiredM16R12S0 0 (by decide) t2107 q579 (by decide +kernel) (by decide +kernel)
lemma q2108 : Good s t2108 := Bundle.recover ready fiveMask_ok wiredM16R9S0 5 (by decide) t2108 q593 (by decide +kernel) (by decide +kernel)
lemma q2109 : Good s t2109 := shift hs t2109 2148532225 0x12ee0074e500030017b60057d7000e00187000583a0019001c2b00585e0013002c030031a5001a002879003202001a002bec0032040015002c59003333001a002c350032ea0001002ea60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2110 : Good s t2110 := shift hs t2110 2148532256 0x13050074e500030017ee0057d7000e001cbf00583a001900187000585e0013002c000031a5001a002bf1003202001a0028790032040015002ed0003333001a002c590032ea0001002c350033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2111 : Good s t2111 := shift hs t2111 2148532224 0x13e10074e5000800128f0057d700050012270057fa001c00130500583a00090012ee00585e001200142400323f0015001635003192000a001bc8003290000f0016de0031f400180017ee003202000d0017b6003204001a001ba20032a900070017c300321e00050017860032480002001cbf00333300160018700032ea000d001c2b0033b6000d002e5f0016ab0018002c000012d80017002c0300130d000f002bf10017b800090028790013d10013002bec0017f60013002beb0017f4001b00287e0013bb0013002bb40018260014002ed000235e0005002c59001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2112 : Good s t2112 := shift hs t2112 2148532224 0x11f300587b001000128f0057d7000a0012270057fa001800130500583a00170012ee00585e000a00100e00349f000700142400323f0012001b4b0031ac001d0016cf0031a8000300163500319200120017380031cd00090016f00031ba0012001bbd0031a60018001be10031a5000d001c7e0031db0019001c300031f90002001bc8003290001e0016de0031f4000f0017ee00320200160017b60032040010001ba20032a900030017c300321e000d0017860032480018001cbf00333300080018700032ea000d001c2b0033b6001d002e5f0016ab0006002bfd00127c0003002bc50012fc0006002c000012d80012002c0300130d0017002ebd001a5b0009002c4b0015e2001b002e81001a8900020028790013d10002002bec0017f6000b002beb0017f4000100287e0013bb0003002bb4001826000b002ed000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2113 : Good s t2113 := shift hs t2113 2148533248 0x12270074e500030016de0057d7000e0017c300583a001900178600585e0013002e6b0031a5001a002856003202001a0028480032040015002beb003333001a00287e0032ea0001002bb40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2114 : Good s t2114 := shift hs t2114 2148532224 0x13e10074e500020016d60057e4001c00128f0057d700040012270057fa001b00130500583a00160012ee00585e000d00100e00349f001500142400323f000a001b4b0031ac000a0016350031920015001bbd0031a60018001c7e0031db0005001c300031f90002001bc800329000130016de0031f400090017ee00320200180017b60032040011001ba20032a900140017c300321e0002001786003248000c001cbf00333300060018700032ea000b001c2b0033b6000b002e5f0016ab0007002e6b0016fc0018002ebd001a5b001b002c4b0015e20013002e81001a89001400285600139a00180028480013970011002bf10017b8000e0028790013d1000b002bec0017f6000b002beb0017f4001c00287e0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p289 : Good s v289 := Short.verify (d:=stride) hs stream_ok v289 [(0x2cf1e580004b8dc0bd358816722c14212da058500fd000cdad0f722e1dac660076a4d2740000000,packedGroup1), (0x1800300,packedGroup2), (0x2c19381a0a800006b5602c0d6832608000bb1a2551636f538d3ba62340002400000000000000000,packedGroup3), (0x564c752897f01601ad5c026c00010006000000000010007060782a0000030006002000000e0d601e,group4), (0x449a833566c3e6c6f4fd8c9577ca7ccdee55b86d15683a1c42dec2409c1ea00091dd0ea006f03fd9,group5), (0xb56e0b4f4003400e0c0026c00001f3b82ba6d46b5c25240ee989715a2d3e4450e1b6de6e52b519bd,group6), (0x8add9660388e21651f28a3582f2c00671600b3d2965dd03b40b9c00af00a002203c01bc121bbc4c0,group7), (0x9b407485dc9044dc1d51b7bdebf3b88e4e65f35a30e92782fd887942462f3c4ed914029bac2d23b0,group8), (0xdf7c0b6c00e81394c760007cc1841400160073c00000d,group9), (0x2800000000000000000000000000000000000000000000000000000000000000000000,group10), (0x102a5a01e21ab48cba80002a000020068240000000000,group11), (0xaa8cb630858a825abdfa789629f499949e9dc0ca01d9455c158a00100000000000000006800a0000,group13), (0xd84c4e83517c86e1897ed3891cb3b646423cf82106e56840e8a075c25935092a9273c0cb38bbc867,group14), (0xdba62e3b89b47343c2bb1dcc775d6b1a89c19fd24f58a6e88283d40c800606800054000014000000,group15), (0x30e5001d804989e023b183baaf530af95645f4f2008ba3fd93db547f2207bbaa496b6f6819b1eb1,group16), (0x87981825f4bc856d49e61f767efb8d489d66532404e6c45daa0283a502c74641d0005d6749b1027c,group17), (0xd80004800c0002007b6005ebe390001005a5720b7a83e3cf6d2e06ac0171ba49bb0ceeb37215d7c3,group18), (0x6480764349a60109031306416800030090b0180020008041e00580d0019d01600d2a3505432065c0,group19), (0x2e0000600580004740682801000e31c63294515bb5598adc75c36964bb06754eb57783b9d21a20,group20), (0x812003206800f04c00c800250fc080c190648004c1300320f000006c190fa911bfa00000048008,group21), (0xae69ab837cef8b20f037f067a3cd301280c8bc000e200000600024b00aa05008404d406341605500,group22), (0x289314012661dda10245993199cdc7e186ce94d5295b2761828f0c0681afd06d9380c049484ba3ba,group23), (0xd0000983c9302a0f5c00048000000000000000000000000000000000006600d60259982a2ae2cc1e,group24), (0x22c98be00068b020bac1e01000000100000433809e156e00000000000000003a04000ecd4100018b,group25), (0xd5444991d0f56600000e5821202000000000000000000000a155820dba21ede8fe01a00476d00205,group26), (0x91db1e5b88a8a5c3c1f6b9a0becdc1b02904bbb807817474c34c94532c0a0d00ad9a38f39aa887d5,group27), (0x7b8504b6a3082da4a400018ba05a7e0772098c1ea76c17bb29033609bb7703c592002688e7915a0c,group28), (0x97675f3fc88c8bc062e2cce4402063b7925c26e7755209c733c570f818e1a70320cde8acf099a900,group29), (0x23a2de29e6b820582a22de942bd8c0546,group30), (0x9b90cf1169f02b2cd307a4cd4c40688f15c4af5e680a45de0d00000000000000000000000000000,group31), (0x8e40005b417f25e0469402c60d85882cd73047c5282541f000b3200d674f247c675b365baca,group32), (0x180000bf8f75515c00000000000140003e80000c00010f0001aa000096acc881200000000000,group33), (0xcf00000c000019100000b0000d0c0000c0000700d800031c0005c00018400033ce80000480003f50,group34), (0x32936cba3c000000000000120001358000ee40000357054000300bd0040000560000888000,group35), (0x16c1176c0025c09000a0e3d3370002000c0ea00021029bdaa4000000000000000000000000000000,group36)] (Packet.add 14 q2105 (Packet.add 17 q2106 (Packet.add 14 q2107 (Packet.add 20 q2108 (Packet.add 24 q2090 (Packet.add 8 q2092 (Packet.add 9 q2094 (Packet.add 22 q2096 (Packet.add 14 q2098 (Packet.add 26 p287 (Packet.add 12 q2109 (Packet.add 17 q2110 (Packet.add 13 q2111 (Packet.add 5 q2112 (Packet.add 2 q2113 (Packet.add 4 q2114 (partial_zero s))))))))))))))))) (by decide +kernel)
lemma q2115 : Good s t2115 := Quick.move hs ready readyGate0 t2115 p99 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2116 : Good s t2116 := Bundle.recover ready fiveMask_ok wiredM16R3S0 5 (by decide) t2116 q594 (by decide +kernel) (by decide +kernel)
lemma q2117 : Good s t2117 := Bundle.recover ready fiveMask_ok wiredM16R12S0 5 (by decide) t2117 q578 (by decide +kernel) (by decide +kernel)
lemma p290 : Good s v290 := Short.verify (d:=stride) hs stream_ok v290 [(0x5969a6380e8f8c0d1704f7ce1de72ef193edf68ec810b927751fa3f3cad45c7768e564f42000000,packedGroup1), (0x1a00380,packedGroup2), (0x4c16802a09e8180093c00c14c013ac8000172fb44ccfe81eea8eeb4e00000c00000000000000000,packedGroup3), (0x5cf7729028d0260e272802960002e001c000000000140019a0803c0000110004001400000203380f,group4), (0xb732a214de72bc97e9e479ae19266d21cdeb6247f45f4b681a83f6dbcc1060002e5d54e6d7202ccb,group5), (0x5ec400fa200080083d80b8000000bb4828a7de18322ccd2ab7f6addbd9ee1b8d9d5188ed64ef7358,group6), (0xc197823b3516fcbe32b9d206d024005c1d7774ad7c8788c7129b4008b016016a0570119ccb2ba8a8,group7), (0xb18191da21228ad2870c5492d90db740a8ff5264c15c269413ac662a1e9c6ab34f65685e5ac53781,group8), (0xbf440c3000601423e3450501cc2c13000e0050a000010,group9), (0xc000000000000000000000000000000000000000000000000000000000000000000000,group10), (0xd007bb5a9d4751c62380d82e00038006c600000000000,group11), (0xf704df5a93d5f6a552f59bed07be69bdd4a97ae32b3c3c2c0f600010000000000000000580078000,group13), (0x6b72d30318275bce32a2a02a3384ee6aa493cd3a52a0dbb15cc32e0a189a92795c314835ea6b32ac,group14), (0x39f93ee69a9394e07205511ed95e6743a1780ec7e06a81038ea84606001c01000050000018000000,group15), (0x528a00179040d1c0025881191e6333012f090862ce500a1c50dea096c710e743af083ebd492458e,group16), (0xdc25c3e5643d3991cf4b8d0f0e82f6a5aabdd0a044ed7d2c602b89bb832123008c802cc0f1ea033a,group17), (0xd0c002001a0030007ac0063379dc0037b6533cc070c64705c025302eba98ddaa45be104d36f9c8bd,group18), (0xe00537493e6c10980680400148007074753cc00480100074006c1ab02de075c0b833801f4802c20,group19), (0xda2e4001400400006e40d82402801bb1396ed1cf7e74e6d93201ce36c974722052bfadc1c21c6dc0,group20), (0x381000260300100400018003550e064807025e000810003a04800000006175b8bea400000058018,group21), (0x51965400831074df0fc80f985c32cfed4139a8009c980002e0003d0036e08828b001805d01a01880,group22), (0x376ceb82d99e225e81ba66ce6632381e79316b2ad6a4d89e7d70f20902502f926c0320b6b7b45c45,group23), (0xd006058320680a0f5800034000000000000000000000000000000000019907260da667d5d51d3001,group24), (0xdd36741c00974fdf453e182e00001e00000bb97483fcc18000000000000000360b80015740f002c7,group25), (0x2abbb66e2f0a98000011a01ed05c000000000000000000035eaa7c0245de121701824003892001fa,group26), (0xa656c3d4e26c287c9375ec49a7f268a80a454de605c08b8b3cb36bacd015f2c15265c70c6557782a,group27), (0x5cb82c575793d2a42aa904b45019e1000c04f009372d5f5cd606c805c48800206d80b16638e85483,group28), (0x6898a0c0377374304b0f456552a5efd05289aa7079ce0e74f5e18dd3d81e4e28c6e48e7c14c1d748,group29), (0x1c5d21d61947d027d5dd216bd4273fab9,group30), (0xb0497e513b3f0bda033c45a4ab10fda418e65072bee551f179c80000000000000000000000000000,group31), (0xe8c0005a368222b0596c06e0078bd1d052a05094c35936f640aa1a0cbadb0b0f29d5d5d09a7,group32), (0x9e80003bbbe800b7000000000006000033c0001600003d0000e60000701c3882d00000000000,group33), (0xa9800019a0003b600000c8000dc0000580007a80c800034c0001c00072e0003479000000c0002a01,group34), (0x17ba45f2988000000000001700010f000081c000028001c0004405a0260000260001b18000,group35), (0x7e0076a7a62dc1d0006020cdda0001003c00e000defd6424db000000000000000000000000000000,group36)] (Packet.join (Packet.add 24 q2115 (Packet.add 7 q2116 (Packet.add 6 q2117 (Packet.add 26 q2107 (Packet.add 15 q2090 (Packet.add 12 q2092 (Packet.add 17 q2094 (Packet.add 9 q2096 (Packet.add 29 q2098 (Packet.add 2 p287 (Packet.add 30 q2109 (Packet.add 5 q2110 (Packet.add 17 q2111 (Packet.add 15 q2112 (Packet.add 16 q2113 (Packet.add 12 q2114 (partial_zero s))))))))))))))))) (Packet.add 6 p289 (partial_zero s))) (by decide +kernel)
lemma q2118 : Good s t2118 := Bundle.recover ready fiveMask_ok wiredM16R21S0 5 (by decide) t2118 p290 (by decide +kernel) (by decide +kernel)
lemma p291 : Good s v291 := Short.verify (d:=stride) hs stream_ok v291 [] (Packet.add 26 q2118 (Packet.add 5 p288 (partial_zero s))) (by decide +kernel)
lemma q2119 : Good s t2119 := Bundle.recover ready fiveMask_ok wiredM16R15S0 0 (by decide) t2119 p290 (by decide +kernel) (by decide +kernel)
lemma q2120 : Good s t2120 := Bundle.recover ready fiveMask_ok wiredM16R18S0 0 (by decide) t2120 p237 (by decide +kernel) (by decide +kernel)
lemma q2121 : Good s t2121 := Bundle.recover ready fiveMask_ok wiredM16R18S0 5 (by decide) t2121 p239 (by decide +kernel) (by decide +kernel)
lemma q2122 : Good s t2122 := Bundle.recover ready fiveMask_ok wiredM16R18S0 10 (by decide) t2122 p241 (by decide +kernel) (by decide +kernel)
lemma q2123 : Good s t2123 := shift hs t2123 2182119424 0x16cf0074e50003002b210057d7000e0027b000583a00190027a600585e001300427b0031a5001a004347003202001a004366003204001500436e003333001a003ec00032ea000100434c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2124 : Good s t2124 := Bundle.recover ready fiveMask_ok wiredM16R18S0 15 (by decide) t2124 p243 (by decide +kernel) (by decide +kernel)
lemma q2125 : Good s t2125 := Bundle.recover ready fiveMask_ok wiredM16R18S0 20 (by decide) t2125 p245 (by decide +kernel) (by decide +kernel)
lemma q2126 : Good s t2126 := Bundle.recover ready fiveMask_ok wiredM16R18S0 25 (by decide) t2126 p247 (by decide +kernel) (by decide +kernel)
lemma q2127 : Good s t2127 := Bundle.recover ready fiveMask_ok wiredM16R18S0 30 (by decide) t2127 p249 (by decide +kernel) (by decide +kernel)
lemma q2128 : Good s t2128 := Bundle.recover ready fiveMask_ok wiredM16R18S0 35 (by decide) t2128 p251 (by decide +kernel) (by decide +kernel)
lemma q2129 : Good s t2129 := Bundle.recover ready fiveMask_ok wiredM16R18S0 40 (by decide) t2129 p252 (by decide +kernel) (by decide +kernel)
lemma q2130 : Good s t2130 := Bundle.recover ready fiveMask_ok wiredM16R18S0 45 (by decide) t2130 p254 (by decide +kernel) (by decide +kernel)
lemma q2131 : Good s t2131 := Bundle.recover ready fiveMask_ok wiredM16R18S0 50 (by decide) t2131 p256 (by decide +kernel) (by decide +kernel)
lemma q2132 : Good s t2132 := Bundle.recover ready fiveMask_ok wiredM16R18S0 55 (by decide) t2132 p258 (by decide +kernel) (by decide +kernel)
lemma q2133 : Good s t2133 := shift hs t2133 2183135232 0x1b4b0074e50003002afd0057d7000e002b6000583a0019002b7600585e00130047a90031a5001a0042f8003202001a00434200320400150048ae003333001a0043930032ea000100486c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2134 : Good s t2134 := Bundle.recover ready fiveMask_ok wiredM16R18S1 0 (by decide) t2134 p260 (by decide +kernel) (by decide +kernel)
lemma q2135 : Good s t2135 := Bundle.recover ready fiveMask_ok wiredM16R18S1 5 (by decide) t2135 p262 (by decide +kernel) (by decide +kernel)
lemma q2136 : Good s t2136 := Bundle.recover ready fiveMask_ok wiredM16R18S1 10 (by decide) t2136 p264 (by decide +kernel) (by decide +kernel)
lemma q2137 : Good s t2137 := Bundle.recover ready fiveMask_ok wiredM16R18S1 15 (by decide) t2137 p266 (by decide +kernel) (by decide +kernel)
lemma q2138 : Good s t2138 := Bundle.recover ready fiveMask_ok wiredM16R18S1 20 (by decide) t2138 p268 (by decide +kernel) (by decide +kernel)
lemma q2139 : Good s t2139 := Bundle.recover ready fiveMask_ok wiredM16R18S1 25 (by decide) t2139 p270 (by decide +kernel) (by decide +kernel)
def cells37 : List ℕ := [rawCell2368, rawCell2369, rawCell2370, rawCell2371, rawCell2372, rawCell2373, rawCell2374, rawCell2375, rawCell2376, rawCell2377, rawCell2378, rawCell2379, rawCell2380, rawCell2381, rawCell2382, rawCell2383, rawCell2384, rawCell2385, rawCell2386, rawCell2387, rawCell2388, rawCell2389, rawCell2390, rawCell2391, rawCell2392, rawCell2393, rawCell2394, rawCell2395, rawCell2396, rawCell2397, rawCell2398, rawCell2399, rawCell2400, rawCell2401, rawCell2402, rawCell2403, rawCell2404, rawCell2405, rawCell2406, rawCell2407, rawCell2408, rawCell2409, rawCell2410, rawCell2411, rawCell2412, rawCell2413, rawCell2414, rawCell2415, rawCell2416, rawCell2417, rawCell2418, rawCell2419, rawCell2420, rawCell2421, rawCell2422, rawCell2423, rawCell2424, rawCell2425, rawCell2426, rawCell2427, rawCell2428, rawCell2429, rawCell2430, rawCell2431]
def group37 : Short.Bucket s stream stride := ⟨cells37,by decide +kernel,directPush (x:=rawCell2368) (by decide +kernel) q2082 (directPush (x:=rawCell2369) (by decide +kernel) q2083 (directPush (x:=rawCell2370) (by decide +kernel) q2084 (directPush (x:=rawCell2371) (by decide +kernel) q2085 (directPush (x:=rawCell2372) (by decide +kernel) q2086 (directPush (x:=rawCell2373) (by decide +kernel) q2087 (directPush (x:=rawCell2374) (by decide +kernel) p286 (directPush (x:=rawCell2375) (by decide +kernel) q2088 (directPush (x:=rawCell2376) (by decide +kernel) q2089 (directPush (x:=rawCell2377) (by decide +kernel) q2090 (directPush (x:=rawCell2378) (by decide +kernel) q2091 (directPush (x:=rawCell2379) (by decide +kernel) q2092 (directPush (x:=rawCell2380) (by decide +kernel) q2093 (directPush (x:=rawCell2381) (by decide +kernel) q2094 (directPush (x:=rawCell2382) (by decide +kernel) q2095 (directPush (x:=rawCell2383) (by decide +kernel) q2096 (directPush (x:=rawCell2384) (by decide +kernel) q2097 (directPush (x:=rawCell2385) (by decide +kernel) q2098 (directPush (x:=rawCell2386) (by decide +kernel) p287 (directPush (x:=rawCell2387) (by decide +kernel) q2099 (directPush (x:=rawCell2388) (by decide +kernel) q2100 (directPush (x:=rawCell2389) (by decide +kernel) q2101 (directPush (x:=rawCell2390) (by decide +kernel) q2102 (directPush (x:=rawCell2391) (by decide +kernel) q2103 (directPush (x:=rawCell2392) (by decide +kernel) q2104 (directPush (x:=rawCell2393) (by decide +kernel) p288 (directPush (x:=rawCell2394) (by decide +kernel) q2105 (directPush (x:=rawCell2395) (by decide +kernel) q2106 (directPush (x:=rawCell2396) (by decide +kernel) q2107 (directPush (x:=rawCell2397) (by decide +kernel) q2108 (directPush (x:=rawCell2398) (by decide +kernel) q2109 (directPush (x:=rawCell2399) (by decide +kernel) q2110 (directPush (x:=rawCell2400) (by decide +kernel) q2111 (directPush (x:=rawCell2401) (by decide +kernel) q2112 (directPush (x:=rawCell2402) (by decide +kernel) q2113 (directPush (x:=rawCell2403) (by decide +kernel) q2114 (directPush (x:=rawCell2404) (by decide +kernel) p289 (directPush (x:=rawCell2405) (by decide +kernel) q2115 (directPush (x:=rawCell2406) (by decide +kernel) q2116 (directPush (x:=rawCell2407) (by decide +kernel) q2117 (directPush (x:=rawCell2408) (by decide +kernel) p290 (directPush (x:=rawCell2409) (by decide +kernel) q2118 (directPush (x:=rawCell2410) (by decide +kernel) p291 (directPush (x:=rawCell2411) (by decide +kernel) q2119 (directPush (x:=rawCell2412) (by decide +kernel) q2120 (directPush (x:=rawCell2413) (by decide +kernel) q2121 (directPush (x:=rawCell2414) (by decide +kernel) q2122 (directPush (x:=rawCell2415) (by decide +kernel) q2123 (directPush (x:=rawCell2416) (by decide +kernel) q2124 (directPush (x:=rawCell2417) (by decide +kernel) q2125 (directPush (x:=rawCell2418) (by decide +kernel) q2126 (directPush (x:=rawCell2419) (by decide +kernel) q2127 (directPush (x:=rawCell2420) (by decide +kernel) q2128 (directPush (x:=rawCell2421) (by decide +kernel) q2129 (directPush (x:=rawCell2422) (by decide +kernel) q2130 (directPush (x:=rawCell2423) (by decide +kernel) q2131 (directPush (x:=rawCell2424) (by decide +kernel) q2132 (directPush (x:=rawCell2425) (by decide +kernel) q2133 (directPush (x:=rawCell2426) (by decide +kernel) q2134 (directPush (x:=rawCell2427) (by decide +kernel) q2135 (directPush (x:=rawCell2428) (by decide +kernel) q2136 (directPush (x:=rawCell2429) (by decide +kernel) q2137 (directPush (x:=rawCell2430) (by decide +kernel) q2138 (directPush (x:=rawCell2431) (by decide +kernel) q2139 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q2140 : Good s t2140 := Bundle.recover ready fiveMask_ok wiredM16R18S1 30 (by decide) t2140 p271 (by decide +kernel) (by decide +kernel)
lemma q2141 : Good s t2141 := Bundle.recover ready fiveMask_ok wiredM16R18S1 35 (by decide) t2141 p272 (by decide +kernel) (by decide +kernel)
lemma q2142 : Good s t2142 := Bundle.recover ready fiveMask_ok wiredM16R18S1 40 (by decide) t2142 p275 (by decide +kernel) (by decide +kernel)
lemma q2143 : Good s t2143 := Bundle.recover ready fiveMask_ok wiredM16R18S1 45 (by decide) t2143 p274 (by decide +kernel) (by decide +kernel)
lemma q2144 : Good s t2144 := Bundle.recover ready fiveMask_ok wiredM16R18S1 50 (by decide) t2144 p277 (by decide +kernel) (by decide +kernel)
lemma q2145 : Good s t2145 := Bundle.recover ready fiveMask_ok wiredM16R18S1 55 (by decide) t2145 p279 (by decide +kernel) (by decide +kernel)
lemma q2146 : Good s t2146 := Bundle.recover ready fiveMask_ok wiredM16R18S2 0 (by decide) t2146 p281 (by decide +kernel) (by decide +kernel)
lemma q2147 : Good s t2147 := shift hs t2147 2214592513 0x1d9c0074e50003002d290057d7000e002d8000583a0019002f6800585e00130044d90031a5001a00454d003202001a0049dd0032040015004a97003333001a004a610032ea0001004f3c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2148 : Good s t2148 := shift hs t2148 2214592544 0x1d860074e50003002d0d0057d7000e002f3200583a0019002d8000585e00130044a40031a5001a0049d7003202001a00454d0032040015004f52003333001a004a970032ea0001004a610033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2149 : Good s t2149 := shift hs t2149 2214592512 0x18210074e50008001d480057d70005001d280057fa001c001d8600583a0009001d9c00585e0012002d4900323f0015003129003192000a002f42003290000f002d010031f40018002d0d003202000d002d29003204001a002f190032a90007002d0900321e0005002d450032480002002f320033330016002d800032ea000d002f680033b6000d0048f70016ab00180044a40012d800170044d900130d000f0049d70017b8000900454d0013d100130049dd0017f60013004a290017f4001b0045420013bb0013004a420018260014004f5200235e0005004a97001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2150 : Good s t2150 := shift hs t2150 2214592512 0x272300587b0010001d480057d7000a001d280057fa0018001d8600583a0017001d9c00585e000a0026fa00349f0007002d4900323f00120031230031ac001d0031270031a80003003129003192001200312d0031cd00090031330031ba0012002cac0031a60018002c8b0031a5000d002cc70031db0019002d050031f90002002f42003290001e002d010031f4000f002d0d0032020016002d290032040010002f190032a90003002d0900321e000d002d450032480018002f320033330008002d800032ea000d002f680033b6001d0048f70016ab00060044ac00127c00030044bd0012fc00060044a40012d800120044d900130d00170049d8001a5b000900452f0015e2001b0049fd001a89000200454d0013d100020049dd0017f6000b004a290017f400010045420013bb0003004a42001826000b004f5200235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2151 : Good s t2151 := shift hs t2151 2214593536 0x1d280074e50003002d010057d7000e002d0900583a0019002d4500585e00130049270031a5001a0044d2003202001a0044dd0032040015004a29003333001a0045420032ea0001004a420033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2152 : Good s t2152 := shift hs t2152 2214592512 0x18210074e50002001d6a0057e4001c001d480057d70004001d280057fa001b001d8600583a0016001d9c00585e000d0026fa00349f0015002d4900323f000a0031230031ac000a0031290031920015002cac0031a60018002cc70031db0005002d050031f90002002f420032900013002d010031f40009002d0d0032020018002d290032040011002f190032a90014002d0900321e0002002d45003248000c002f320033330006002d800032ea000b002f680033b6000b0048f70016ab00070049270016fc00180049d8001a5b001b00452f0015e200130049fd001a8900140044d200139a00180044dd00139700110049d70017b8000e00454d0013d1000b0049dd0017f6000b004a290017f4001c0045420013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2153 : Good s t2153 := Bundle.recover ready fiveMask_ok wiredM16R18S2 5 (by decide) t2153 p283 (by decide +kernel) (by decide +kernel)
lemma q2154 : Good s t2154 := shift hs t2154 3221225474 0x219a0074e50003002edc0057d7000e002ef200583a00190030c000585e00130048130031a5001a004928003202001a004ee60032040015004f4d003333001a004f1d0032ea00010054630033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2155 : Good s t2155 := shift hs t2155 3221225505 0x1d760074e50003002c680057d7000e002f1b00583a0019002ef200585e00130043430031a5001a0048ca003202001a0049280032040015004f5e003333001a004f4d0032ea0001004f1d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2156 : Good s t2156 := shift hs t2156 3221225536 0x22190074e50003002ee80057d7000e0030ca00583a0019002f1b00585e00130048070031a5001a004eb5003202001a0048ca0032040015005486003333001a004f5e0032ea0001004f4d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2157 : Good s t2157 := shift hs t2157 3221225504 0x18760074e50008001d210057d70005001d520057fa001c00221900583a0009001d7600585e0012002d8600323f0015002c9b003192000a002eb3003290000f002c1d0031f40018002ee8003202000d002c68003204001a002ec10032a90007002ec800321e0005002c8000324800020030ca0033330016002f1b0032ea000d002ef20033b6000d0047c00016ab00180048070012d8001700434300130d000f004eb50017b800090048ca0013d100130049280017f60013004edd0017f4001b00498b0013bb00130048f5001826001400548600235e0005004f5e001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2158 : Good s t2158 := shift hs t2158 3221225504 0x1c4800587b0010001d210057d7000a001d520057fa001800221900583a0017001d7600585e000a00277200349f0007002d8600323f0012002c620031ac001d002ca20031a80003002c9b0031920012002eee0031cd0009002cfb0031ba0012002c170031a60018002bf70031a5000d002eab0031db0019002c570031f90002002eb3003290001e002c1d0031f4000f002ee80032020016002c680032040010002ec10032a90003002ec800321e000d002c8000324800180030ca0033330008002f1b0032ea000d002ef20033b6001d0047c00016ab000600482400127c00030043770012fc00060048070012d8001200434300130d0017004ebf001a5b00090049140015e2001b0048d9001a8900020048ca0013d100020049280017f6000b004edd0017f4000100498b0013bb00030048f5001826000b00548600235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2159 : Good s t2159 := shift hs t2159 3221226497 0x1cfc0074e50003002c500057d7000e002c8000583a0019002ecf00585e00130048830031a5001a0043a5003202001a004890003204001500498b003333001a0048f50032ea0001004e990033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2160 : Good s t2160 := shift hs t2160 3221226528 0x1d520074e50003002c1d0057d7000e002ec800583a0019002c8000585e00130048340031a5001a0048ec003202001a0043a50032040015004edd003333001a00498b0032ea00010048f50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2161 : Good s t2161 := shift hs t2161 3221226496 0x17e50074e50008001db70057d7000500216a0057fa001c001d5200583a0009001cfc00585e0012002a7a00323f0015002f5d003192000a002f6c003290000f002f920031f40018002c1d003202000d002c50003204001a0031260032a90007002ec100321e0005002f4d0032480002002ec80033330016002c800032ea000d002ecf0033b6000d0047410016ab00180048340012d8001700488300130d000f0048ec0017b800090043a50013d100130048900017f60013004ecf0017f4001b0049370013bb0013004ed90018260014004edd00235e000500498b001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2162 : Good s t2162 := shift hs t2162 3221226496 0x1bda00587b0010001db70057d7000a00216a0057fa0018001d5200583a0017001cfc00585e000a00242500349f0007002a7a00323f0012002c410031ac001d002c910031a80003002f5d0031920012002c9b0031cd0009002cc40031ba0012002b990031a60018002e630031a5000d002bf70031db0019002c120031f90002002f6c003290001e002f920031f4000f002c1d0032020016002c5000320400100031260032a90003002ec100321e000d002f4d0032480018002ec80033330008002c800032ea000d002ecf0033b6001d0047410016ab00060042b300127c00030042b20012fc00060048340012d8001200488300130d0017004807001a5b00090043430015e2001b004813001a8900020043a50013d100020048900017f6000b004ecf0017f400010049370013bb0003004ed9001826000b004edd00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2163 : Good s t2163 := shift hs t2163 3221227520 0x216a0074e50003002f920057d7000e002ec100583a0019002f4d00585e0013004edf0031a5001a004982003202001a00498e0032040015004ecf003333001a0049370032ea0001004ed90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2164 : Good s t2164 := shift hs t2164 3221226496 0x17e50074e50002001c3e0057e4001c001db70057d7000400216a0057fa001b001d5200583a0016001cfc00585e000d00242500349f0015002a7a00323f000a002c410031ac000a002f5d0031920015002b990031a60018002bf70031db0005002c120031f90002002f6c0032900013002f920031f40009002c1d0032020018002c5000320400110031260032a90014002ec100321e0002002f4d003248000c002ec80033330006002c800032ea000b002ecf0033b6000b0047410016ab0007004edf0016fc0018004807001a5b001b0043430015e20013004813001a89001400498200139a001800498e00139700110048ec0017b8000e0043a50013d1000b0048900017f6000b004ecf0017f4001c0049370013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2165 : Good s t2165 := Bundle.recover ready fiveMask_ok wiredM16R18S2 10 (by decide) t2165 q2073 (by decide +kernel) (by decide +kernel)
lemma q2166 : Good s t2166 := shift hs t2166 3221258241 0x1d090074e50003002ec50057d7000e002c6800583a0019002edc00585e00130042b20031a5001a004929003202001a004ebc00320400150048ca003333001a0049280032ea0001004ee60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2167 : Good s t2167 := shift hs t2167 3221258272 0x1d210074e50003002eb30057d7000e002ee800583a0019002c6800585e00130042b30031a5001a004e66003202001a0049290032040015004eb5003333001a0048ca0032ea00010049280033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2168 : Good s t2168 := shift hs t2168 3221258240 0x17a60074e5000800217a0057d70005001db70057fa001c001d2100583a0009001d0900585e0012002a2600323f0015002c91003192000a003115003290000f002f6c0031f40018002eb3003202000d002ec5003204001a002f920032a90007002c1d00321e0005002c500032480002002ee80033330016002c680032ea000d002edc0033b6000d004d0e0016ab00180042b30012d800170042b200130d000f004e660017b800090049290013d10013004ebc0017f600130048ec0017f4001b0043a50013bb00130048900018260014004eb500235e00050048ca001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2169 : Good s t2169 := shift hs t2169 3221258240 0x1bde00587b001000217a0057d7000a001db70057fa0018001d2100583a0017001d0900585e000a0023d200349f0007002a2600323f0012002c480031ac001d002ef50031a80003002c910031920012002ca20031cd0009002cb40031ba0012002e820031a60018002b990031a5000d002c170031db0019002c040031f90002003115003290001e002f6c0031f4000f002eb30032020016002ec50032040010002f920032a90003002c1d00321e000d002c500032480018002ee80033330008002c680032ea000d002edc0033b6001d004d0e0016ab000600486400127c00030048400012fc00060042b30012d800120042b200130d0017004824001a5b00090043770015e2001b004815001a8900020049290013d10002004ebc0017f6000b0048ec0017f400010043a50013bb0003004890001826000b004eb500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2170 : Good s t2170 := shift hs t2170 3221259264 0x1db70074e50003002f6c0057d7000e002c1d00583a0019002c5000585e00130048a80031a5001a004979003202001a00495d00320400150048ec003333001a0043a50032ea00010048900033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2171 : Good s t2171 := shift hs t2171 3221258240 0x17a60074e50002001c870057e4001c00217a0057d70004001db70057fa001b001d2100583a0016001d0900585e000d0023d200349f0015002a2600323f000a002c480031ac000a002c910031920015002e820031a60018002c170031db0005002c040031f900020031150032900013002f6c0031f40009002eb30032020018002ec50032040011002f920032a90014002c1d00321e0002002c50003248000c002ee80033330006002c680032ea000b002edc0033b6000b004d0e0016ab00070048a80016fc0018004824001a5b001b0043770015e20013004815001a89001400497900139a001800495d0013970011004e660017b8000e0049290013d1000b004ebc0017f6000b0048ec0017f4001c0043a50013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2172 : Good s t2172 := Bundle.recover ready fiveMask_ok wiredM16R18S2 15 (by decide) t2172 q2081 (by decide +kernel) (by decide +kernel)
lemma q2173 : Good s t2173 := Bundle.recover ready fiveMask_ok wiredM16R18S2 20 (by decide) t2173 p285 (by decide +kernel) (by decide +kernel)
lemma q2174 : Good s t2174 := shift hs t2174 3221291008 0x217a0074e500030031150057d7000e002eb300583a0019002ec500585e00130049020031a5001a004f35003202001a004f490032040015004e66003333001a0049290032ea0001004ebc0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2175 : Good s t2175 := Bundle.recover ready fiveMask_ok wiredM16R18S2 25 (by decide) t2175 q2094 (by decide +kernel) (by decide +kernel)
lemma q2176 : Good s t2176 := Bundle.recover ready fiveMask_ok wiredM16R18S2 30 (by decide) t2176 q2096 (by decide +kernel) (by decide +kernel)
lemma q2177 : Good s t2177 := Bundle.recover ready fiveMask_ok wiredM16R18S2 35 (by decide) t2177 q2098 (by decide +kernel) (by decide +kernel)
lemma q2178 : Good s t2178 := Bundle.recover ready fiveMask_ok wiredM16R18S2 40 (by decide) t2178 p287 (by decide +kernel) (by decide +kernel)
lemma q2179 : Good s t2179 := shift hs t2179 3222274049 0x1ce50074e50003002c040057d7000e002c5700583a0019002e9500585e00130047ef0031a5001a004377003202001a0048150032040015004914003333001a0048d90032ea0001004e670033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2180 : Good s t2180 := shift hs t2180 3222274080 0x1cd80074e50003002c170057d7000e002eab00583a0019002c5700585e00130047dc0031a5001a004824003202001a0043770032040015004ebf003333001a0049140032ea00010048d90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2181 : Good s t2181 := shift hs t2181 3222274048 0x176f0074e50008001c870057d70005001c3e0057fa001c001cd800583a0009001ce500585e00120029e100323f0015002c41003192000a002e82003290000f002b990031f40018002c17003202000d002c04003204001a002e630032a90007002bf700321e0005002c120032480002002eab0033330016002c570032ea000d002e950033b6000d004c8f0016ab00180047dc0012d800170047ef00130d000f0048240017b800090043770013d100130048150017f600130048070017f4001b0043430013bb00130048130018260014004ebf00235e0005004914001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2182 : Good s t2182 := shift hs t2182 3222274048 0x1b8b00587b0010001c870057d7000a001c3e0057fa0018001cd800583a0017001ce500585e000a0023b100349f00070029e100323f0012002eb00031ac001d002c480031a80003002c410031920012002c620031cd0009002c860031ba0012002e7c0031a60018002e8a0031a5000d002ec90031db0019002eb20031f90002002e82003290001e002b990031f4000f002c170032020016002c040032040010002e630032a90003002bf700321e000d002c120032480018002eab0033330008002c570032ea000d002e950033b6001d004c8f0016ab00060047c000127c000300480b0012fc00060047dc0012d800120047ef00130d0017004e3e001a5b00090048b90015e2001b004d7e001a8900020043770013d100020048150017f6000b0048070017f400010043430013bb0003004813001826000b004ebf00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2183 : Good s t2183 := shift hs t2183 3222275072 0x1c3e0074e50003002b990057d7000e002bf700583a0019002c1200585e0013004cec0031a5001a0042b3003202001a0042b20032040015004807003333001a0043430032ea00010048130033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2184 : Good s t2184 := shift hs t2184 3222274048 0x176f0074e500020021100057e4001c001c870057d70004001c3e0057fa001b001cd800583a0016001ce500585e000d0023b100349f00150029e100323f000a002eb00031ac000a002c410031920015002e7c0031a60018002ec90031db0005002eb20031f90002002e820032900013002b990031f40009002c170032020018002c040032040011002e630032a90014002bf700321e0002002c12003248000c002eab0033330006002c570032ea000b002e950033b6000b004c8f0016ab0007004cec0016fc0018004e3e001a5b001b0048b90015e20013004d7e001a8900140042b300139a00180042b200139700110048240017b8000e0043770013d1000b0048150017f6000b0048070017f4001c0043430013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2185 : Good s t2185 := Bundle.recover ready fiveMask_ok wiredM16R18S2 45 (by decide) t2185 p289 (by decide +kernel) (by decide +kernel)
lemma q2186 : Good s t2186 := Bundle.recover ready fiveMask_ok wiredM16R18S2 50 (by decide) t2186 p290 (by decide +kernel) (by decide +kernel)
lemma p292 : Good s v292 := Short.verify (d:=stride) hs stream_ok v292 [(0x2cde63dd6512b4549d543221b2000000000000000000000000000000000000000000000000000000,group37)] (Packet.join (Packet.add 3 q2140 (Packet.add 4 q2141 (Packet.add 5 q2142 (Packet.add 13 q2143 (Packet.add 10 q2144 (Packet.add 11 q2145 (Packet.add 22 q2146 (Packet.add 14 q2147 (Packet.add 1 q2148 (Packet.add 22 q2149 (Packet.add 9 q2150 (Packet.add 6 q2151 (Packet.add 21 q2152 (Packet.add 25 q2153 (Packet.add 19 q2154 (Packet.add 10 q2155 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 17 q2156 (Packet.add 20 q2157 (Packet.add 11 q2158 (Packet.add 4 q2159 (Packet.add 9 q2160 (Packet.add 22 q2161 (Packet.add 26 q2162 (Packet.add 3 q2163 (Packet.add 1 q2164 (Packet.add 12 q2165 (Packet.add 16 q2166 (Packet.add 17 q2167 (Packet.add 27 q2168 (Packet.add 19 q2169 (Packet.add 5 q2170 (Packet.add 3 q2171 (partial_zero s))))))))))))))))) (Packet.add 3 q2172 (Packet.add 9 q2173 (Packet.add 13 q2174 (Packet.add 11 q2175 (Packet.add 21 q2176 (Packet.add 1 q2177 (Packet.add 21 q2178 (Packet.add 17 q2179 (Packet.add 10 q2180 (Packet.add 5 q2181 (Packet.add 11 q2182 (Packet.add 8 q2183 (Packet.add 11 q2184 (Packet.add 10 q2185 (Packet.add 14 q2186 (partial_zero s)))))))))))))))))) (by decide +kernel)
lemma q2187 : Good s t2187 := Bundle.recover ready fiveMask_ok wiredM16R15S0 5 (by decide) t2187 p289 (by decide +kernel) (by decide +kernel)
lemma q2188 : Good s t2188 := Bundle.recover ready fiveMask_ok wiredM16R18S2 55 (by decide) t2188 p235 (by decide +kernel) (by decide +kernel)
lemma q2189 : Good s t2189 := shift hs t2189 3221225472 0x19130074e500030017a60057d7000e00187600583a001900186c00585e0013001c3e0031a5001a001d21003202001a001d090032040015002219003333001a001d760032ea000100219a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2190 : Good s t2190 := shift hs t2190 3222274048 0x176f0074e50003001c870057d7000e001cd800583a0019001ce500585e0013002e8a0031a5001a002c17003202001a002c040032040015002eab003333001a002c570032ea0001002e950033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2191 : Good s t2191 := shift hs t2191 3222306816 0x1c870074e50003002e820057d7000e002c1700583a0019002c0400585e00130047410031a5001a004864003202001a0048400032040015004824003333001a0043770032ea00010048150033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p293 : Good s v293 := Short.verify (d:=stride) hs stream_ok v293 [(0xde9c77b8b7ec1b15da49a96e02800000000000000000000000000000000000000000000000000000,group37)] (Packet.join (Packet.add 3 q2187 (Packet.add 28 q2188 (Packet.add 20 q2140 (Packet.add 8 q2141 (Packet.add 29 q2142 (Packet.add 26 q2143 (Packet.add 7 q2144 (Packet.add 22 q2145 (Packet.add 14 q2146 (Packet.add 26 q2154 (Packet.add 19 q2155 (Packet.add 19 q2156 (Packet.add 12 q2157 (Packet.add 23 q2158 (Packet.add 30 q2159 (Packet.add 25 q2160 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 13 q2161 (Packet.add 24 q2162 (Packet.add 11 q2163 (Packet.add 27 q2164 (Packet.add 12 q2165 (Packet.add 6 q2166 (Packet.add 11 q2167 (Packet.add 21 q2168 (Packet.add 4 q2169 (Packet.add 12 q2170 (Packet.add 25 q2171 (Packet.add 25 q2172 (Packet.add 16 q2173 (Packet.add 3 q2174 (Packet.add 14 q2175 (Packet.add 13 q2176 (partial_zero s))))))))))))))))) (Packet.add 22 q2177 (Packet.add 4 q2178 (Packet.add 26 q2179 (Packet.add 23 q2180 (Packet.add 3 q2181 (Packet.add 14 q2182 (Packet.add 8 q2183 (Packet.add 9 q2184 (Packet.add 7 q2185 (Packet.add 25 q2186 (Packet.add 23 p292 (Packet.add 20 q2191 (partial_zero s))))))))))))))) (by decide +kernel)
lemma q2192 : Good s t2192 := Bundle.recover ready fiveMask_ok wiredM16R15S0 10 (by decide) t2192 p287 (by decide +kernel) (by decide +kernel)
lemma q2193 : Good s t2193 := Bundle.recover ready fiveMask_ok wiredM16R18S3 0 (by decide) t2193 p227 (by decide +kernel) (by decide +kernel)
lemma q2194 : Good s t2194 := Bundle.recover ready fiveMask_ok wiredM16R18S3 5 (by decide) t2194 p229 (by decide +kernel) (by decide +kernel)
lemma q2195 : Good s t2195 := Bundle.recover ready fiveMask_ok wiredM16R18S3 10 (by decide) t2195 p233 (by decide +kernel) (by decide +kernel)
lemma q2196 : Good s t2196 := shift hs t2196 2182086657 0x16f00074e500030027a60057d7000e00281b00583a0019002b1a00585e001300432f0031a5001a003ec0003202001a00434c003204001500440d003333001a0043be0032ea00010048a10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2197 : Good s t2197 := shift hs t2197 2182086688 0x17380074e500030027b00057d7000e002b3800583a001900281b00585e00130043090031a5001a00436e003202001a003ec000320400150048fd003333001a00440d0032ea00010043be0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2198 : Good s t2198 := shift hs t2198 2182086656 0x11f30074e500080016cf0057d700050016350057fa001c00173800583a00090016f000585e001200252800323f0015002c8b003192000a002b21003290000f00273f0031f400180027b0003202000d0027a6003204001a002ae80032a9000700278800321e00050027aa0032480002002b38003333001600281b0032ea000d002b1a0033b6000d00477b0016ab00180043090012d8001700432f00130d000f00436e0017b80009003ec00013d1001300434c0017f6001300431c0017f4001b003eb30013bb001300436200182600140048fd00235e000500440d001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2199 : Good s t2199 := shift hs t2199 2182086656 0x1d6a00587b00100016cf0057d7000a0016350057fa001800173800583a00170016f000585e000a001e7d00349f000700252800323f0012002f070031ac001d002cac0031a80003002c8b0031920012002cc70031cd0009002d050031ba0012002afd0031a60018002ad90031a5000d002b600031db0019002b760031f90002002b21003290001e00273f0031f4000f0027b000320200160027a60032040010002ae80032a9000300278800321e000d0027aa0032480018002b38003333000800281b0032ea000d002b1a0033b6001d00477b0016ab00060042f800127c00030043420012fc00060043090012d8001200432f00130d00170048ae001a5b00090043930015e2001b00486c001a890002003ec00013d1000200434c0017f6000b00431c0017f40001003eb30013bb0003004362001826000b0048fd00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2200 : Good s t2200 := shift hs t2200 2182087680 0x16350074e5000300273f0057d7000e00278800583a00190027aa00585e00130047a40031a5001a003e2a003202001a003e76003204001500431c003333001a003eb30032ea00010043620033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2201 : Good s t2201 := shift hs t2201 2182086656 0x11f30074e50002001b4b0057e4001c0016cf0057d700040016350057fa001b00173800583a00160016f000585e000d001e7d00349f001500252800323f000a002f070031ac000a002c8b0031920015002afd0031a60018002b600031db0005002b760031f90002002b21003290001300273f0031f400090027b000320200180027a60032040011002ae80032a9001400278800321e00020027aa003248000c002b38003333000600281b0032ea000b002b1a0033b6000b00477b0016ab00070047a40016fc00180048ae001a5b001b0043930015e2001300486c001a890014003e2a00139a0018003e76001397001100436e0017b8000e003ec00013d1000b00434c0017f6000b00431c0017f4001c003eb30013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cells38 : List ℕ := [rawCell2432, rawCell2433, rawCell2434, rawCell2435, rawCell2436, rawCell2437, rawCell2438, rawCell2439, rawCell2440, rawCell2441, rawCell2442, rawCell2443, rawCell2444, rawCell2445, rawCell2446, rawCell2447, rawCell2448, rawCell2449, rawCell2450, rawCell2451, rawCell2452, rawCell2453, rawCell2454, rawCell2455, rawCell2456, rawCell2457, rawCell2458, rawCell2459, rawCell2460, rawCell2461, rawCell2462, rawCell2463, rawCell2464, rawCell2465, rawCell2466, rawCell2467, rawCell2468, rawCell2469, rawCell2470, rawCell2471, rawCell2472, rawCell2473, rawCell2474, rawCell2475, rawCell2476, rawCell2477, rawCell2478, rawCell2479, rawCell2480, rawCell2481, rawCell2482, rawCell2483, rawCell2484, rawCell2485, rawCell2486, rawCell2487, rawCell2488, rawCell2489, rawCell2490, rawCell2491, rawCell2492, rawCell2493, rawCell2494, rawCell2495]
def group38 : Short.Bucket s stream stride := ⟨cells38,by decide +kernel,directPush (x:=rawCell2432) (by decide +kernel) q2140 (directPush (x:=rawCell2433) (by decide +kernel) q2141 (directPush (x:=rawCell2434) (by decide +kernel) q2142 (directPush (x:=rawCell2435) (by decide +kernel) q2143 (directPush (x:=rawCell2436) (by decide +kernel) q2144 (directPush (x:=rawCell2437) (by decide +kernel) q2145 (directPush (x:=rawCell2438) (by decide +kernel) q2146 (directPush (x:=rawCell2439) (by decide +kernel) q2147 (directPush (x:=rawCell2440) (by decide +kernel) q2148 (directPush (x:=rawCell2441) (by decide +kernel) q2149 (directPush (x:=rawCell2442) (by decide +kernel) q2150 (directPush (x:=rawCell2443) (by decide +kernel) q2151 (directPush (x:=rawCell2444) (by decide +kernel) q2152 (directPush (x:=rawCell2445) (by decide +kernel) q2153 (directPush (x:=rawCell2446) (by decide +kernel) q2154 (directPush (x:=rawCell2447) (by decide +kernel) q2155 (directPush (x:=rawCell2448) (by decide +kernel) q2156 (directPush (x:=rawCell2449) (by decide +kernel) q2157 (directPush (x:=rawCell2450) (by decide +kernel) q2158 (directPush (x:=rawCell2451) (by decide +kernel) q2159 (directPush (x:=rawCell2452) (by decide +kernel) q2160 (directPush (x:=rawCell2453) (by decide +kernel) q2161 (directPush (x:=rawCell2454) (by decide +kernel) q2162 (directPush (x:=rawCell2455) (by decide +kernel) q2163 (directPush (x:=rawCell2456) (by decide +kernel) q2164 (directPush (x:=rawCell2457) (by decide +kernel) q2165 (directPush (x:=rawCell2458) (by decide +kernel) q2166 (directPush (x:=rawCell2459) (by decide +kernel) q2167 (directPush (x:=rawCell2460) (by decide +kernel) q2168 (directPush (x:=rawCell2461) (by decide +kernel) q2169 (directPush (x:=rawCell2462) (by decide +kernel) q2170 (directPush (x:=rawCell2463) (by decide +kernel) q2171 (directPush (x:=rawCell2464) (by decide +kernel) q2172 (directPush (x:=rawCell2465) (by decide +kernel) q2173 (directPush (x:=rawCell2466) (by decide +kernel) q2174 (directPush (x:=rawCell2467) (by decide +kernel) q2175 (directPush (x:=rawCell2468) (by decide +kernel) q2176 (directPush (x:=rawCell2469) (by decide +kernel) q2177 (directPush (x:=rawCell2470) (by decide +kernel) q2178 (directPush (x:=rawCell2471) (by decide +kernel) q2179 (directPush (x:=rawCell2472) (by decide +kernel) q2180 (directPush (x:=rawCell2473) (by decide +kernel) q2181 (directPush (x:=rawCell2474) (by decide +kernel) q2182 (directPush (x:=rawCell2475) (by decide +kernel) q2183 (directPush (x:=rawCell2476) (by decide +kernel) q2184 (directPush (x:=rawCell2477) (by decide +kernel) q2185 (directPush (x:=rawCell2478) (by decide +kernel) q2186 (directPush (x:=rawCell2479) (by decide +kernel) p292 (directPush (x:=rawCell2480) (by decide +kernel) q2187 (directPush (x:=rawCell2481) (by decide +kernel) q2188 (directPush (x:=rawCell2482) (by decide +kernel) q2189 (directPush (x:=rawCell2483) (by decide +kernel) q2190 (directPush (x:=rawCell2484) (by decide +kernel) q2191 (directPush (x:=rawCell2485) (by decide +kernel) p293 (directPush (x:=rawCell2486) (by decide +kernel) q2192 (directPush (x:=rawCell2487) (by decide +kernel) q2193 (directPush (x:=rawCell2488) (by decide +kernel) q2194 (directPush (x:=rawCell2489) (by decide +kernel) q2195 (directPush (x:=rawCell2490) (by decide +kernel) q2196 (directPush (x:=rawCell2491) (by decide +kernel) q2197 (directPush (x:=rawCell2492) (by decide +kernel) q2198 (directPush (x:=rawCell2493) (by decide +kernel) q2199 (directPush (x:=rawCell2494) (by decide +kernel) q2200 (directPush (x:=rawCell2495) (by decide +kernel) q2201 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma p294 : Good s v294 := Short.verify (d:=stride) hs stream_ok v294 [(0x42dc44ec2fbc28363b9b65f605800000000000000000000000000000000000000000000000000000,group37), (0xad0f5bc38e83e4d0000ed9632e4a0f3ad96466442b49b4dab9c5707b37a3190bdd22f94808be3e78,group38)] (partial_zero s) (by decide +kernel)
lemma q2202 : Good s t2202 := Bundle.recover ready fiveMask_ok wiredM16R15S0 15 (by decide) t2202 p285 (by decide +kernel) (by decide +kernel)
lemma q2203 : Good s t2203 := Bundle.recover ready fiveMask_ok wiredM16R18S3 15 (by decide) t2203 p200 (by decide +kernel) (by decide +kernel)
lemma q2204 : Good s t2204 := Bundle.recover ready fiveMask_ok wiredM16R18S3 20 (by decide) t2204 p219 (by decide +kernel) (by decide +kernel)
lemma q2205 : Good s t2205 := Bundle.recover ready fiveMask_ok wiredM16R18S3 25 (by decide) t2205 p221 (by decide +kernel) (by decide +kernel)
lemma q2206 : Good s t2206 := shift hs t2206 2181103616 0x1b640074e50003002ee60057d7000e002b8e00583a0019002b5500585e001300441f0031a5001a0049c6003202001a004a580032040015004904003333001a0044320032ea00010048e30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2207 : Good s t2207 := Bundle.recover ready fiveMask_ok wiredM16R15S0 20 (by decide) t2207 q2094 (by decide +kernel) (by decide +kernel)
lemma q2208 : Good s t2208 := Bundle.recover ready fiveMask_ok wiredM16R15S0 25 (by decide) t2208 q2096 (by decide +kernel) (by decide +kernel)
lemma q2209 : Good s t2209 := Bundle.recover ready fiveMask_ok wiredM16R15S0 30 (by decide) t2209 q2098 (by decide +kernel) (by decide +kernel)
lemma q2210 : Good s t2210 := Bundle.recover ready fiveMask_ok wiredM16R18S3 30 (by decide) t2210 p223 (by decide +kernel) (by decide +kernel)
lemma q2211 : Good s t2211 := Bundle.recover ready fiveMask_ok wiredM16R18S3 35 (by decide) t2211 p225 (by decide +kernel) (by decide +kernel)
lemma q2212 : Good s t2212 := Bundle.recover ready fiveMask_ok wiredM16R18S3 40 (by decide) t2212 p231 (by decide +kernel) (by decide +kernel)
lemma p295 : Good s v295 := Short.verify (d:=stride) hs stream_ok v295 [(0x78e0c932c32dc8970aa3bd2408000000000000000000000000000000000000000000000000000000,group37), (0x16176776a704fd700007720a9bbfb2c556ec1a119098a65aa3cd7b2419eb44058ef06a857910c8fc,group38)] (Packet.add 21 q2202 (Packet.add 10 q2203 (Packet.add 6 q2204 (Packet.add 12 q2205 (Packet.add 23 q2206 (Packet.add 15 q2207 (Packet.add 15 q2208 (Packet.add 18 q2209 (Packet.add 11 q2210 (Packet.add 1 q2211 (Packet.add 4 q2212 (Packet.add 22 p294 (partial_zero s))))))))))))) (by decide +kernel)
lemma q2213 : Good s t2213 := Bundle.recover ready fiveMask_ok wiredM16R12S0 10 (by decide) t2213 p290 (by decide +kernel) (by decide +kernel)
lemma q2214 : Good s t2214 := Bundle.recover ready fiveMask_ok wiredM16R18S3 45 (by decide) t2214 q479 (by decide +kernel) (by decide +kernel)
lemma q2215 : Good s t2215 := Bundle.recover ready fiveMask_ok wiredM16R18S3 50 (by decide) t2215 q480 (by decide +kernel) (by decide +kernel)
lemma q2216 : Good s t2216 := shift hs t2216 2149613568 0x1bbd0074e50003002e550057d7000e002bfd00583a0019002bc500585e00130048d30031a5001a004a0b003202001a004a3a0032040015004a5e003333001a00452b0032ea0001004a0d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2217 : Good s t2217 := Bundle.recover ready fiveMask_ok wiredM16R18S3 55 (by decide) t2217 q482 (by decide +kernel) (by decide +kernel)
lemma q2218 : Good s t2218 := Bundle.recover ready fiveMask_ok wiredM16R18S4 0 (by decide) t2218 q483 (by decide +kernel) (by decide +kernel)
lemma q2219 : Good s t2219 := Bundle.recover ready fiveMask_ok wiredM16R18S4 5 (by decide) t2219 q484 (by decide +kernel) (by decide +kernel)
lemma q2220 : Good s t2220 := Bundle.recover ready fiveMask_ok wiredM16R18S4 10 (by decide) t2220 q485 (by decide +kernel) (by decide +kernel)
lemma q2221 : Good s t2221 := Bundle.recover ready fiveMask_ok wiredM16R18S4 15 (by decide) t2221 q486 (by decide +kernel) (by decide +kernel)
lemma q2222 : Good s t2222 := Bundle.recover ready fiveMask_ok wiredM16R18S4 20 (by decide) t2222 p85 (by decide +kernel) (by decide +kernel)
lemma q2223 : Good s t2223 := shift hs t2223 2150629376 0x210f0074e50003002e5f0057d7000e002ece00583a0019002ebb00585e001300508e0031a5001a004a33003202001a004a1c0032040015004fd7003333001a004a8f0032ea0001004f860033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2224 : Good s t2224 := Bundle.recover ready fiveMask_ok wiredM16R18S4 25 (by decide) t2224 p86 (by decide +kernel) (by decide +kernel)
lemma q2225 : Good s t2225 := Bundle.recover ready fiveMask_ok wiredM16R18S4 30 (by decide) t2225 p87 (by decide +kernel) (by decide +kernel)
lemma q2226 : Good s t2226 := Bundle.recover ready fiveMask_ok wiredM16R18S4 35 (by decide) t2226 p88 (by decide +kernel) (by decide +kernel)
lemma q2227 : Good s t2227 := Bundle.recover ready fiveMask_ok wiredM16R18S4 40 (by decide) t2227 p89 (by decide +kernel) (by decide +kernel)
lemma q2228 : Good s t2228 := Bundle.recover ready fiveMask_ok wiredM16R18S4 45 (by decide) t2228 p92 (by decide +kernel) (by decide +kernel)
lemma q2229 : Good s t2229 := Bundle.recover ready fiveMask_ok wiredM16R18S4 50 (by decide) t2229 p93 (by decide +kernel) (by decide +kernel)
lemma q2230 : Good s t2230 := Bundle.recover ready fiveMask_ok wiredM16R18S4 55 (by decide) t2230 p94 (by decide +kernel) (by decide +kernel)
lemma q2231 : Good s t2231 := Bundle.recover ready fiveMask_ok wiredM16R18S5 0 (by decide) t2231 p95 (by decide +kernel) (by decide +kernel)
lemma q2232 : Good s t2232 := Bundle.recover ready fiveMask_ok wiredM16R18S5 5 (by decide) t2232 p96 (by decide +kernel) (by decide +kernel)
lemma p296 : Good s v296 := Short.verify (d:=stride) hs stream_ok v296 [] (Packet.join (Packet.add 30 q2213 (Packet.add 1 q2214 (Packet.add 8 q2215 (Packet.add 19 q2216 (Packet.add 25 q2217 (Packet.add 20 q2218 (Packet.add 8 q2219 (Packet.add 28 q2220 (Packet.add 23 q2221 (Packet.add 18 q2222 (Packet.add 7 q2223 (Packet.add 28 q2224 (Packet.add 14 q2225 (Packet.add 3 q2226 (Packet.add 24 q2227 (Packet.add 24 q2228 (partial_zero s))))))))))))))))) (Packet.add 10 q2229 (Packet.add 12 q2230 (Packet.add 1 q2231 (Packet.add 30 q2232 (partial_zero s)))))) (by decide +kernel)
lemma q2233 : Good s t2233 := Bundle.recover ready fiveMask_ok wiredM16R12S0 15 (by decide) t2233 p289 (by decide +kernel) (by decide +kernel)
lemma q2234 : Good s t2234 := Bundle.recover ready fiveMask_ok wiredM16R18S5 10 (by decide) t2234 q478 (by decide +kernel) (by decide +kernel)
lemma q2235 : Good s t2235 := Bundle.recover ready fiveMask_ok wiredM16R18S5 15 (by decide) t2235 p192 (by decide +kernel) (by decide +kernel)
lemma q2236 : Good s t2236 := Bundle.recover ready fiveMask_ok wiredM16R18S5 20 (by decide) t2236 p98 (by decide +kernel) (by decide +kernel)
lemma q2237 : Good s t2237 := shift hs t2237 2181038113 0x17b40074e5000300281f0057d7000e002be200583a0019002baf00585e0013003eb30031a5001a004443003202001a00443600320400150049ff003333001a0049aa0032ea000100499c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2238 : Good s t2238 := shift hs t2238 2181038144 0x1be80074e50003002b820057d7000e002e4c00583a0019002be200585e001300431c0031a5001a004959003202001a0044430032040015004f1c003333001a0049ff0032ea00010049aa0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2239 : Good s t2239 := shift hs t2239 2181038112 0x12990074e500080017510057d7000500174e0057fa001c001be800583a00090017b400585e00120028df00323f0015002d09003192000a002b8e003290000f0027e60031f40018002b82003202000d00281f003204001a002b650032a90007002b7800321e000500284a0032480002002e4c0033330016002be20032ea000d002baf0033b6000d0042f80016ab001800431c0012d80017003eb300130d000f0049590017b800090044430013d100130044360017f6001300493b0017f4001b0044780013bb00130044590018260014004f1c00235e00050049ff001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2240 : Good s t2240 := shift hs t2240 2181038112 0x1d8600587b00100017510057d7000a00174e0057fa0018001be800583a00170017b400585e000a0022cc00349f00070028df00323f0012002cc70031ac001d002d0d0031a80003002d090031920012002f320031cd0009002d800031ba00120027b00031a600180027880031a5000d002b380031db001900281b0031f90002002b8e003290001e0027e60031f4000f002b82003202001600281f0032040010002b650032a90003002b7800321e000d00284a0032480018002e4c0033330008002be20032ea000d002baf0033b6001d0042f80016ab000600436e00127c0003003ec00012fc000600431c0012d80012003eb300130d00170048fd001a5b000900440d0015e2001b0043be001a8900020044430013d100020044360017f6000b00493b0017f400010044780013bb0003004459001826000b004f1c00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2241 : Good s t2241 := shift hs t2241 2181039105 0x17590074e500030027d30057d7000e00284a00583a0019002ba100585e001300437b0031a5001a003f57003202001a0043bd0032040015004478003333001a0044590032ea000100492d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2242 : Good s t2242 := shift hs t2242 2181039136 0x174e0074e500030027e60057d7000e002b7800583a001900284a00585e00130043520031a5001a0043c7003202001a003f57003204001500493b003333001a0044780032ea00010044590033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
