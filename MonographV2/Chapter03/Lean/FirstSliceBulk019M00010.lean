module
public import FirstSliceBulk019M00009
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
def rawCell1416 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 837)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1235 : ℕ := Short.expand stream stride rawCell1416
def rawCell1417 : ℕ := by
  run_tac
    let w := short (thin 40 0x9b69614612a8028ac0209570aa294021a9ea38a92b96bd1f740658c848ac10499ea129f643152c8355fb5cabeea270f43c6fa83ce590b23a2107864067fa83511d0c3d8a0846741b0cc8756a2034bab439d968d346d4a835aba00c0917b8368eb008c91a139634b68c68264ed0dbcda5889c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1236 : ℕ := Short.expand stream stride rawCell1417
def rawCell1418 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x6f28644601179605b29e541c375b6787d86b6c60f8790141d392ce6f84447b20ba7645300000000,1), (0x9001e0,2), (0x4c19d03003800f060ae06c1b0833dd8000475397d08a1dc2f284c15440005400000000000000000,3), (0xd0c91a52a5883602ad7806760002c00440000000000a003fa00010000006002400480000220de41d,4), (0x70634b9f49a811d6445ce39b8e38e20da7c5dc1525f453d4030270ec8407e801c203d7aa0cc07b93,5), (0x3b520b146003000d9000c2000002a3801f21b1497edad819c81b4598e18827a757812575e7e7a99c,6), (0xc9d74c1b750ce620c8066800b201c03a80b4418db1530bd62,7), (0xd8140d00000000504c1d01e8df3000000000000000000,9), (0x8000000000000000000000000000000000000000000000000000000000000000000000,10), (0xf00691e7309acae15b00882a0001c0065ba0000000000,11), (0x400060000,13), (0x200000000000000000000000000000a0000000000000000000000000000000000000000000000000,18), (0xf540bd0041ea003b81310741e1000803ac624c001801103ae00101b30323049e05994f0580003000,19), (0x600000002c0005a80e810028000000000000000000000000000000000000000000000000d8000,20), (0x2c0a00360780070640050000000008180a0548003c06000c08800004c015158c5a6c00000060019,21), (0x155db81901680,22)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v181 : ℕ := Short.expand stream stride rawCell1418
def rawCell1419 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 834)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1237 : ℕ := Short.expand stream stride rawCell1419
def rawCell1420 : ℕ := by
  run_tac
    let w := short (thin 28 0x7dc951461294028ae0209490aa2a551c554b1905387a0f37d43072c8351d10d3c32073fd40a88e809ec50b233a0d86641ab5106268dabd06b4f6a0692648d4dcb1a9b4635b3276a6de6d5044e02bba341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1238 : ℕ := Short.expand stream stride rawCell1420
def rawCell1421 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x6addc11c0f42c4ba285210051bce1542b674a22165da05873245805390ecf440928e19340000000,1), (0x900060,2), (0x501db8100bc41402d8e0380bd023130000d461a582a05e4f5090ec7c00005c00000000000000000,3), (0x5db4eea71c082e09ead405600003c00440000000002c003160b82e00000e0026007400001c049004,4), (0x4ea7abbe5e2b95262415b92e38250c11ec2f193190d6ba66e4311aa25c1b0801d9b9511020e0431e,5), (0x8a5c0730e006000d0000b100000106d0092ba1ba4778d3a426b4c1365b1736713e87b64765df5840,6), (0x9c1d6c749512321a5340010008380a034007381e39530a01f0,7), (0xb01e0280000001c034170193329c00000000000000000,9), (0x7000000000000000000000000000000000000000000000000000000000000000000000,10), (0x88398d2277d28bec8240a83a00016002d970000000000,11), (0xc00a0000,13), (0xd8000000000000000000000000000018000000000000000000000000000000000000000000000000,18), (0x26c13043d28981b401aa0141af001102e50ca800b001b0540006c052828501a60e0bc30380007400,19), (0x2c0001e8060140a800000000000000000000000000000000000000000000000098000,20), (0x7019000801001801800a8000000004c41303bc007409003c0b00000580b564eeeaa400000078001,21), (0xc98b00edc0506200,22)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v182 : ℕ := Short.expand stream stride rawCell1421
def rawCell1422 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 837)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1239 : ℕ := Short.expand stream stride rawCell1422
def rawCell1423 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x605ae6620f76f35374b7f9ae9b7d54edbd666b67c1f076f1c890e851dc7af28e9dded2b86000000,1), (0x1800060,2), (0x481a5802031817075ec04c0960092500001fac3c4f9b008fd24fccc180003800000000000000000,3), (0x1a04b82ab9c83a0d460204a80000e00580000000001e001540002a00001b0006001000001e041c0b,4), (0x43452c602c5ce8083e76f3561aec62ee427c38c7a6fd211e47dcdddc74197000004906dcd2d00805,5), (0xc4e80bcdc00540034bc01780000142201a4aea22a5746175c71aaeea405cc752a0656303f4b32580,6), (0x712d077364c3557076018dc00008030602025c12bddf670fc4,7), (0x703c0480000000d03c18047604e800000000000000000,9), (0xe800000000000000000000000000000000000000000000000000000000000000000000,10), (0x881361a0556700a1b9009028000260028e40000000000,11), (0xa8000,13), (0x58000000000000000000000000000061400000000000000000000000000000000000000000000000,18), (0x4b01bdd3aa128170001801c14b801306c4a1e400c8007043a0030045034402480026710740004c00,19), (0x74058000000180001600c018008000000000000000000000000000000000000000000000000c0000,20), (0x600f000000801307800f0000000004cc110556005c0900080e80000040497b484b8e00000040017,21), (0x374093ba0f701a02f60,22)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v183 : ℕ := Short.expand stream stride rawCell1423
def rawCell1424 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 834)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1240 : ℕ := Short.expand stream stride rawCell1424
def rawCell1425 : ℕ := by
  run_tac
    let w := short (thin 10 0x104a19cb20e7b14328ce84e68dad35035a3246aa227069dd1a0bd6b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1241 : ℕ := Short.expand stream stride rawCell1425
def rawCell1426 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x2f38789a04984131ca6abfcf25b5a7fa4cce89e5b1ac48afcb204f4a8ec36a0fe85a6bae8000000,1), (0x1700280,2), (0x2c0bf0060f581903bb7048142038b4800045161335d7ee96a1bdeb68c0007800000000000000000,3), (0xb6552f4b34c82e02c45e0024000340008000000000020071005016000019002e00400000040a2807,4), (0x3166185752ece2f34cfc7d22bdceb254934d4c92aae112a8d8a60a0330085000b6d8b11cb18064d1,5), (0x64a083100060000d84042c0000042982c04df4b2f8e0e5481571651c0a279744ac8719cc458c5fb,6), (0x9ef28ea047c0120bc7496a8002700004340e9001086de8ac6d,7), (0x20020600000001000c190690701800000000000000000,9), (0xe800000000000000000000000000000000000000000000000000000000000000000000,10), (0x401ddd5d13453de59220b0080003c0032a40000000000,11), (0x3800b0000,13), (0xc00000000000000000000000000000a1c00000000000000000000000000000000000000000000000,18), (0x43005bde15a9c01e02c50180e2800200233310005000200e8005c09e01d902580ec02b0080006400,19), (0xba5a0000000640003900a83804800000000000000000000000000000000000000000000000028000,20), (0x6c0c003c09800d0700040000000007c801043200100500060f000004c11c796e2924000000b0011,21), (0x3837808d051a02b41d04500,22)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v184 : ℕ := Short.expand stream stride rawCell1426
def rawCell1427 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 826)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1242 : ℕ := Short.expand stream stride rawCell1427
def rawCell1428 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 596)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1243 : ℕ := Short.expand stream stride rawCell1428
def rawCell1429 : ℕ := by
  run_tac
    let w := short (thin 10 0x2a8a1a3a20e4674330cc84e835ad19235a72c6aaee8d69eb5a08e3c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1244 : ℕ := Short.expand stream stride rawCell1429
def rawCell1430 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x243930160569daddd700c53ce5a368af65648c4a2edd78000000000000000000000000000000000,1), (0x1300120,2), (0xc1a60120e2012061ab00015a83bb90000449c3965d889ac3e630d5e40006c00000000000000000,3), (0xeb70e22477b03009e80d036e000240048000000000240010a020100000030006000800001e0b141e,4), (0x7e08a9463ea1273ec657ec48e30dae96cefa06e32151e199c211c3dbac07b000263d9ec71be00dd0,5), (0x81f206ecc00340098000b1800001d7482a675887bb36e010254cd4438ba0783c2c801a0164521f8a,6), (0x72dad7d1be0f8b9331ab2a400d3c1c064c01e40c61d54f55de,7), (0xd8340700000001e06c1804721d6800000000000000000,9), (0x4000000000000000000000000000000000000000000000000000000000000000000000,10), (0xa830354f6d192e9d70e04834000180063570000000000,11), (0xd8c34b464cb45a9bd4197d29bf13a11a93bef52e4f2af78402e280b00000000000000003c00d8000,13), (0xd0c3b901eba530ed99bb5dd4bbf0371427dc7454b24a7bf3121a1968c9e89ccec93c619a486f1f26,14), (0xe5c1ca4c9127a898e54419d988eba0055c0abd8fca350e35878aaa09801c01c00030000032000000,15), (0x18000500002c000010050220000072135a81b2ddcc1c575173714561d0817a873b5cdcd979f75f3,16), (0xedecf79907781f7dac614419352fdeb32091407b389c939f6dc94ea00000d3c00000a00000000040,17), (0xaf01bc030f000a0aac20e1248db415bc6a144482c597c596a294df8d049ed8afcf25ef8ed7a9451b,18), (0xc040b7b7bbda00128255020167000f00ef76b000d0004049a004818702d1052c0b6ad20473404dc0,19), (0x4ca02800c05400802801815e791323a4c73b0bd6878c40b07cf1f9df4637639ae03911bea0,20), (0x4a41303a800803802800f02ad4e34029813070403940c043c0a0180e50033cdcf33ce00000700100,21), (0x3507824000018003200380000000,22)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v185 : ℕ := Short.expand stream stride rawCell1430
def rawCell1431 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 826)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1245 : ℕ := Short.expand stream stride rawCell1431
def rawCell1432 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 489)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1246 : ℕ := Short.expand stream stride rawCell1432
def rawCell1433 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 825)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1247 : ℕ := Short.expand stream stride rawCell1433
def rawCell1434 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x5d28563205e66dba5f99b03d4d9ea79395ae2d726f97c042378df69ed2e88d7a000000000000000,1), (0x300240,2), (0x401b81e00d01900414060005026600000b3585eceee10b679991e9380002400000000000000000,3), (0xab30312cfd48000c80eb051a0003c00600000000000e0041202030000008000a005c0000320b381d,4), (0xa93ac1dfe80f8dce55ec13ddf4eaf40164af43cd70d9ccd2a00000658092800c57737ad6a702254,5), (0xdaa07a84001c00480006a800001afc00a70d341edc5dae3a0ce893a7b54ce3a0c5a696182180440,6), (0x94c1d60caa355ed91502ba4004480c066e0428184e90250e8a,7), (0x28040a00000001000c050774eacc00000000000000000,9), (0x6800000000000000000000000000000000000000000000000000000000000000000000,10), (0x8026f191feb1099cd0a0201a000140065d60000000000,11), (0xd965093a88321cab562c5b3cc8ce99550dad2b012f287d2c034241a00000000000000000c00e8000,13), (0x9c04bc80249f4d55f0788f0671a262b1cd17f6a00e9d30e63b4c751095db9a0286de3bdec907ba79,14), (0x7a1dab61fb53d6c72bb6a852ac294042dd76eb7d8593defb92b2640d001a0440004800003c000000,15), (0x7000060000780000000a82c00000fa4a9961938748c1aee86e5cc76f5b12d1087045d96898812d4,16), (0x38690335d7c9b45b0c89bd0f0e82355eed4b082e9747a845c019294100001c800001200000000240,17), (0xb5415b81fd048006d6e0dd1c14c8191aa9d1ac49f76eb689af4f5b3b2bad24dc25223d61ee8be2f5,18), (0xa30092d96c0e014980a5024191001805f6c50c00800100038003804d80dc07620cd3d20365d04400,19), (0xd473d068000841507540582807814ebab156bd2086872cd31a44bb0c93cfe52c772bd771d61b9ee0,20), (0xa441804a20b815d0340b3025c9f0004080b0422096817044a0f00a0ebc037d483ee1a006c0378299,21), (0x45d29a50022000003002600040000000,22)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v186 : ℕ := Short.expand stream stride rawCell1434
def rawCell1435 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 826)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1248 : ℕ := Short.expand stream stride rawCell1435
def rawCell1436 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 822)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1249 : ℕ := Short.expand stream stride rawCell1436
def rawCell1437 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 809)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1250 : ℕ := Short.expand stream stride rawCell1437
def rawCell1438 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 824)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1251 : ℕ := Short.expand stream stride rawCell1438
def rawCell1439 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x72ba62f20dbfa89980724c0893d179b4b3c26eab5254061ae0d8942526f2de4067444cb80000000,1), (0x6001c0,2), (0x68174010048c0207a790080c5035c50000b900cde4937146058c340a00005000000000000000000,3), (0x6ca3e9318a78360a1f0005340001c003000000000006006b8008300000030018007000000608840d,4), (0x3177576ab05926eaf5065b292c2738ac8cee0b08643b3560e013fd56ec001800410e2ed0f6201380,5), (0xa64806bb400200053000d6000000733022ee95e70b2b9f4e758f9247aeb22247adb5909950f4592a,6), (0xe9f3a5f14c3aa5d47140bc40071c1d035809100cd91d550da4,7), (0x58380880000001501c09059678f800000000000000000,9), (0x3800000000000000000000000000000000000000000000000000000000000000000000,10), (0x182e3654ddc201a19d2010180000a002f8d0000000000,11), (0x3958340bdcb6a1c54ed67aa3849dee8842ce100e5c75d1a415b6c1000000000000000007000c0000,13), (0x38c7ae819298c2f0b1d76253b9e5fd09855b5bdc3687bd120c8b4bdba9db827b2a6c7df5c40d9724,14), (0xd2892b50d3ca59da5af332a1c960d3370797792f389427119c46f00080180240005c00001a000000,15), (0x6c000440001800001c0183c00000e3ef50621710dfcf0056bf340d9ae7e6a6fdabed0e1577b612b,16), (0x400309011d30d32515605068adc71e735510fabaa8b24991d0f5664d8000bf000001000000000380,17), (0x7e400180090032001b60038c075c00f01050aac1dba21ede8fe362edb60522c98be1a2c08360af80,18), (0xe2c1b52692bd4059806e020045800d00c91010005001701ae000802e836f02cc08bf54070ba067c0,19), (0x40002e005c00026005808050011d14978a79ae0880b05447a50af630197675f3fc88c8bc78520,20), (0xc0d0014078007044001800b51ac05541e0138000011002c0b00000681626a47139e00000088005,21), (0x51d170300002a405620d82e3055e0c380007a60,22)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v187 : ℕ := Short.expand stream stride rawCell1439
def rawCell1440 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 826)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1252 : ℕ := Short.expand stream stride rawCell1440
def rawCell1441 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 825)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1253 : ℕ := Short.expand stream stride rawCell1441
def rawCell1442 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 808)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1254 : ℕ := Short.expand stream stride rawCell1442
def rawCell1443 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x10c409c605f8084bc0aed87211220cbb827b63d0d24bd4cfd551cf3262cdf84bbfa0ff458000000,1), (0x1a00060,2), (0x240730260254040582d0540f500d1d8000007b2e90e2d49c6cd693b980000400000000000000000,3), (0xa2b90b44d0381e080bd90378000040068000000000220044a030200000090010001c00001a094816,4), (0x3aa8cbaee124dc542783001119a5784ef749088acbf99de9c40b538434017000816c408447c0783e,5), (0xed820ac100060009940015800002ba2038169dc74129b4e187cf91146f88c07d810c162c525cc389,6), (0xb3e1b2c94b8048e9df0d62c0085016041202480305a179a835,7), (0xa0160500000000b04c060418f07800000000000000000,9), (0x1800000000000000000000000000000000000000000000000000000000000000000000,10), (0x682ced97d09db3984080a00e00002001a8a0000000000,11), (0x6372edfa11a4af1d1a94468f35b1183bdf98f41851e4172c05a081700000000000000000400f0000,13), (0x639d208336339e87e704cad6230d017f3c5a5211e49c2976f93a5a126b02bac36a89c1813c01347d,14), (0x96bb6a57861af21ad086e6af1b4f86e45c3c416867b5ec7731d8a607801302c00010000012000000,15), (0x80001c000700000300702000001860a57ced477920803d4a82409328d04ac812a2978b544a4d6a,16), (0xd81f7b0361e3976d3540d3eba11e70c27477c0b22f87d37717814dd1000024400003600000000220,17), (0x70c007000b000600704006380c10007236d7ea8f160ef092a88a4f8126edeabb324d3e9f9f47aa20,18), (0xde80022e2060009b81e704c1a1000a018245d400480100344003004882da040802582a075b204200,19), (0xb45ef000800080001940f03c0a0007937a43ae328fba0a3f5d42f7a84e6fb04c58221b3d9b12bd60,20), (0x7819001a0a801a02400e000ad7280030090748002c1d00360b0000070041a7cbdbd800000088017,21), (0xe6c481a0002e00039d063402018a036e06841a05520,22)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v188 : ℕ := Short.expand stream stride rawCell1443
def rawCell1444 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 740)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1255 : ℕ := Short.expand stream stride rawCell1444
def rawCell1445 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 610)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1256 : ℕ := Short.expand stream stride rawCell1445
def rawCell1446 : ℕ := by
  run_tac
    let w := short (thin 10 0xf5018fe6ae2c6d72945acc9b20d1bdc1a86082b47306a8de00a708a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1257 : ℕ := Short.expand stream stride rawCell1446
def rawCell1447 : ℕ := by
  run_tac
    let w := short (thin 10 0x1a58a1ccfa0e2b2d7258dace22dad1d2c1a37b82b41106a8e600d1bc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1258 : ℕ := Short.expand stream stride rawCell1447
def rawCell1448 : ℕ := by
  run_tac
    let w := short (thin 10 0x1a14a1ccda0e2bad72565ace12dad1b2c1a3a582b44506a82200d1cc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1259 : ℕ := Short.expand stream stride rawCell1448
def rawCell1449 : ℕ := by
  run_tac
    let w := short (thin 10 0x2a94a18ca6ae47ed72575acc9760d42d41a36582aa4c2ea88a00d04401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1260 : ℕ := Short.expand stream stride rawCell1449
def rawCell1450 : ℕ := by
  run_tac
    let w := short (thin 28 0x1dc290974515434ae5529496852a4881ad5fd5050eceaf98a430329ab666d0d117ea71d8d4b3c28091fb5b15d6ad2b2d5a46d0609760bc25b4f85a8126cb04ce9609c3841b3878266b505149852d11401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1261 : ℕ := Short.expand stream stride rawCell1450
def rawCell1451 : ℕ := by
  run_tac
    let w := short (thin 40 0x3a52a0974529434ac55295768529493881d103593d1a1d840406fea84834354c40a1287e4311b68345935ccaba021d9d7d31483c6535b4cda1022fd463b1ab67850c23f6a82bad5a565af48da03101c0388668c4bb04a12dabc05409317836669008d96011d2c0b87080270f00cd6a05a930a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1262 : ℕ := Short.expand stream stride rawCell1451
def rawCell1452 : ℕ := by
  run_tac
    let w := short (thin 10 0x153ca1cefa0e9ed432487acca120d485b5a32282a6b5068d9a00c3c401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1263 : ℕ := Short.expand stream stride rawCell1452
def rawCell1453 : ℕ := by
  run_tac
    let w := short (thin 10 0x408a1b2ca0e9e14333da84e315ad48a35a90b6aa70f068d6a009b3401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1264 : ℕ := Short.expand stream stride rawCell1453
def rawCell1454 : ℕ := by
  run_tac
    let w := short (thin 10 0x1434a1cc520e1d8d733c284c8d60d16fc1a9146ab0e1068e1e009ad401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1265 : ℕ := Short.expand stream stride rawCell1454
def rawCell1455 : ℕ := by
  run_tac
    let w := short (thin 28 0x736950232515354ae2869491022a449fad66e5054c820f9be4313148359650d10e6a722fd4b42a8087635b4f0a0d9ed41b014d608d60bc62b4f2df813228d4e42da9c5441b3a68266c30521c2029c3c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1266 : ℕ := Short.expand stream stride rawCell1455
def rawCell1456 : ℕ := by
  run_tac
    let w := short (thin 40 0xa25960232529354ac2869571022954e251c93f5920721d494407372849fd504a892125134311c683636d0cad620299043d37c83e6290b32ca1021cd4645fab68550c0ec6a89e141b3da876029a340a34340268c46b04a315ab92ec0984b6b7116d0a451a1485b4b8a880274d00cd8605c38401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1267 : ℕ := Short.expand stream stride rawCell1456
def rawCell1457 : ℕ := by
  run_tac
    let w := short (thin 10 0x1354a1cdf20e22fd7342a84c8ba0d168c1a8ee6ab151068e9a009b0c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1268 : ℕ := Short.expand stream stride rawCell1457
def rawCell1458 : ℕ := by
  run_tac
    let w := short (thin 28 0x53290952516750ae26a9495642a4701ad4c4f5517a6af2fdd7137c83673d0d275ea721cd4a475a888bf5b50aa0d274d5a4a90608ba0b95740f2d18131dcd4ce1209c7bc1b3dd8271e50522a2029d3401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1269 : ℕ := Short.expand stream stride rawCell1458
def rawCell1459 : ℕ := by
  run_tac
    let w := short (thin 40 0x3932a095252a750ac26a95756429426881ce03593e8a1d077d46627aca6e504cf7a129404302f3ab638d0ccd1a022f4d7c5fbabe6f90b4e7a104ebd46439ab48eb5c117ea8a1541a4e9af49520341734383968c45d048aba0b91ac098c56b650900a3b9a11c240b8f78027bb00e3ca05c54401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1270 : ℕ := Short.expand stream stride rawCell1459
def rawCell1460 : ℕ := by
  run_tac
    let w := short (thin 10 0x2750a197eeae21cd72475ace4ca0d21ac1a40082b1ef068f7600c79401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1271 : ℕ := Short.expand stream stride rawCell1460
def rawCell1461 : ℕ := by
  run_tac
    let w := short (thin 35 0xa6508ffcae2549449d42b69aa559590a689a215380d54fa2828c4f5aca02188e340b346808bd35997eea99be43139e8453af5a10e6a223ad5845fa9a8550593a6ab25480f2650608d60dc62b5328482886b06100208968c0e8ee69670902e3de0e1eec01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1272 : ℕ := Short.expand stream stride rawCell1461
def rawCell1462 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 628)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1273 : ℕ := Short.expand stream stride rawCell1462
def rawCell1463 : ℕ := by
  run_tac
    let w := short (thin 10 0x1528a191aeae99f4323f9ace14dad1bbc1a8e782a74b068dee00c30401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1274 : ℕ := Short.expand stream stride rawCell1463
def rawCell1464 : ℕ := by
  run_tac
    let w := short (thin 10 0x308a1cd9a0e99b43333e84d009ad18241a37782a6cb068e96009bdc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1275 : ℕ := Short.expand stream stride rawCell1464
def rawCell1465 : ℕ := by
  run_tac
    let w := short (thin 10 0x12e8a18eceae194d7333684e051ad412c1a30482b0b5068d96009d2c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1276 : ℕ := Short.expand stream stride rawCell1465
def rawCell1466 : ℕ := by
  run_tac
    let w := short (thin 28 0x7189509da514464ae25d1490c22a42dfad5251050feeaf9904303b3ab66cd0d4df20798a40acb28086535b4cda0d99f41a411062051aba0134f82581260904cdde0996fc1b9146a7216d5216a029b2c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1277 : ℕ := Short.expand stream stride rawCell1466
def rawCell1467 : ℕ := by
  run_tac
    let w := short (thin 40 0xa249609da528464ac25d1570c22954a251c5bf5920521d80640692884a10104a5fa1293e430a268361f90cabca021fdd7d32083c7675b4d9a109be4073148359650c0ca6a899b41b33e8748220313240385168d028d49009ab901c098866b7124d08c12011bbc0b2df803228d0e42da5c2d401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1278 : ℕ := Short.expand stream stride rawCell1467
def rawCell1468 : ℕ := by
  run_tac
    let w := short (thin 10 0x30ca1cd6a0e6594333be84e0e5ad483b5a35782b228d6a42da0991401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1279 : ℕ := Short.expand stream stride rawCell1468
def rawCell1469 : ℕ := by
  run_tac
    let w := short (thin 10 0x464a1cc820e98a432cb284e0b9ad17041a9076aa5bf06a451a0c85b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1280 : ℕ := Short.expand stream stride rawCell1469
def rawCell1470 : ℕ := by
  run_tac
    let w := short (thin 28 0x6a295093c5152a4ae08c9490c32a549a8541df5516ceaf2f4d713208366b50d17eea79be40b39e80a6290b32ca0d9df41a4090620b9abc1cb4f2e081320ed4cd5e09968c1b8ee6a6709050b7e02c8a341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1281 : ℕ := Short.expand stream stride rawCell1470
def rawCell1471 : ℕ := by
  run_tac
    let w := short (thin 40 0x9d896093c5292a4ac08c9570c3294c0251e9350921221d058d460efac925104a5aa1291543128083544d0caeea022d9d7c5e9abe6410b4d6a102fdd4737c83673d0c4c520865941b3be8748120340fb4384568d05cd4a0e5abc0a3494026b70a6d0a41da11abc0b2d18031dcd0ce120596fc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1282 : ℕ := Short.expand stream stride rawCell1471
def rawCell1472 : ℕ := by
  run_tac
    let w := short (thin 10 0x12a4a197a6ae9be43339e84ce6a0d1f841a40582a5a306a3b9a09c2401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1283 : ℕ := Short.expand stream stride rawCell1472
def rawCell1473 : ℕ := by
  run_tac
    let w := short (thin 35 0xd4528aa5a5e24f1444a92b623255830ca6b00955a4d4148488281df5ac8aa1851340abba808b675997a6a999043135a844bf75a4df2029cf41931481996505cefa0b20480e735062051ada013538536a87e10610160897040e9076966af02cb460e477341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1284 : ℕ := Short.expand stream stride rawCell1473
def rawCell1474 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 640)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1285 : ℕ := Short.expand stream stride rawCell1474
def rawCell1475 : ℕ := by
  run_tac
    let w := short (thin 10 0x17b8a19076ae9b343246bace115ad1ac41a89e82a609068dde00c73c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1286 : ℕ := Short.expand stream stride rawCell1475
def rawCell1476 : ℕ := by
  run_tac
    let w := short (thin 10 0x13b4a18feeae1d9d7336684e07dad43a41a35882b04b068c12009bbc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1287 : ℕ := Short.expand stream stride rawCell1476
def rawCell1477 : ℕ := by
  run_tac
    let w := short (thin 28 0x2f291376515278ae2769495ee2a44abad41635526d6af2d9d703fbab483b5d17a6a799040b35a8087675b4d9a0d235d5af2706207dabc22b4f8748126b104e27a0997041b9076a66af05209602982401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1288 : ℕ := Short.expand stream stride rawCell1477
def rawCell1478 : ℕ := by
  run_tac
    let w := short (thin 40 0x3712a1376529278ac2769575ee29550851c95759485a1d336d460b1aca01904c57a12175d7122a8364f90cc7b2024dad7c5b3abc7f75b1076b02f4d473208366b50c0ecea89b341a46baf5e4e0313c40326e80d03ed4a115ab9324098516b6501008d620144f40b2e080320ed0cd5e05c12c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1289 : ℕ := Short.expand stream stride rawCell1478
def rawCell1479 : ℕ := by
  run_tac
    let w := short (thin 10 0x1278a196ceae99043335a84ce220d1eac1a3d682a5c106a41da09abc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1290 : ℕ := Short.expand stream stride rawCell1479
def rawCell1480 : ℕ := by
  run_tac
    let w := short (thin 35 0x5e5090bcae4dd94449e2b69da5597b8a6d42155255d552168281635a8baeb893e40b1ec80936b5996cea91fdd7041dac4bd35a4c82029ad4183b3a9a6cd0591aeab79380e7110609920dc28b532808287ab060f5a08c3a40e35881713d02cb820e483b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1291 : ℕ := Short.expand stream stride rawCell1480
def rawCell1481 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 647)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1292 : ℕ := Short.expand stream stride rawCell1481
def rawCell1482 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 648)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1293 : ℕ := Short.expand stream stride rawCell1482
def rawCell1483 : ℕ := by
  run_tac
    let w := short (thin 10 0x26eca1a6d6ae1fdd7241daccdf60d4cdc1a95382b0e9068d6200c4f401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1294 : ℕ := Short.expand stream stride rawCell1483
def rawCell1484 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 651)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1295 : ℕ := Short.expand stream stride rawCell1484
def rawCell1485 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 652)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1296 : ℕ := Short.expand stream stride rawCell1485
def rawCell1486 : ℕ := by
  run_tac
    let w := short (thin 10 0x218a1abca0e95743334884e235ad44335a8926aa62f068cd20098dc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1297 : ℕ := Short.expand stream stride rawCell1486
def rawCell1487 : ℕ := by
  run_tac
    let w := short (thin 10 0x12cca1c3f20e164d732ae84c7ee0d101c1a8866ab015068c5e0099a401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1298 : ℕ := Short.expand stream stride rawCell1487
def rawCell1488 : ℕ := by
  run_tac
    let w := short (thin 28 0x7069500305140b8ae2599490862a426dad50390549f20f5134310fc8355e50d471a078db40ab588085935b4aba0d9a441a4210607ee0bc46b4f20381310cd4e249a992ec1b84b6a7116d5202a0298bc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1299 : ℕ := Short.expand stream stride rawCell1488
def rawCell1489 : ℕ := by
  run_tac
    let w := short (thin 40 0xa159600305280b8ac25995708629545c51c4db593dba1d40a40681c849e8d04a25a128ca43118c8345bb5ccbba0293e43ca2683e1f90b2bca108e34071b68356b10c0b26a895741b3488748420311b40385568c3f704a235abbea4092bb8365d700a219a144934b25d803096d0e22da5c05401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1300 : ℕ := Short.expand stream stride rawCell1489
def rawCell1490 : ℕ := by
  run_tac
    let w := short (thin 10 0xd0a1aeea0e5ac43325e84c9aa0d20135a8536ab096d6a22da0936401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1301 : ℕ := Short.expand stream stride rawCell1490
def rawCell1491 : ℕ := by
  run_tac
    let w := short (thin 10 0xb8a1a89a0e8db432b5884c87a0d40a35a4026aa4bb06a12da0c45b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1302 : ℕ := Short.expand stream stride rawCell1491
def rawCell1492 : ℕ := by
  run_tac
    let w := short (thin 28 0x68995152d294ffcae0171490342a5136855f450548aa0f940430a268357750d0bcea78e340b34680a36d0b2d620d92f41a40106087a0b93540f814692804d4e14da991ac1b8c56a650905097602c25b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1303 : ℕ := Short.expand stream stride rawCell1492
def rawCell1493 : ℕ := by
  run_tac
    let w := short (thin 40 0x98696152d2a8ffcac017157034294ace51e26d093ec21d424406fa284903904a5da128ff43030fab63190ccc120291543d28083d44d0b2eea10179d471c683668d0c46da085ac41b25e8748020340534387068c43d0489aa0b8fdc0988d6b64f3009009a1429b4b23580318ad0ca120592ec01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1304 : ℕ := Short.expand stream stride rawCell1493
def rawCell1494 : ℕ := by
  run_tac
    let w := short (thin 10 0xffca1ca020e8e343334684de220d41735a8396aa46b06a315a0942401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1305 : ℕ := Short.expand stream stride rawCell1494
def rawCell1495 : ℕ := by
  run_tac
    let w := short (thin 35 0xd132892fcae54b4a43ff2b605c5580d0a6ab395589b414fb0829f450ac7fa188c640b30480a45509ca0209513430bba8445e75a471a029a34191b68196b105c97a0b20080ef110607ee0dc46b5327982905cd620e5a8c0a34e4026970a6d2c8d60e462b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1306 : ℕ := Short.expand stream stride rawCell1495
def rawCell1496 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 665)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1307 : ℕ := Short.expand stream stride rawCell1496
def rawCell1497 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 666)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1308 : ℕ := Short.expand stream stride rawCell1497
def rawCell1498 : ℕ := by
  run_tac
    let w := short (thin 10 0x198a1c7b20e57943320e84e1c1ad428b5a28082b10cd6a249a08ff401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1309 : ℕ := Short.expand stream stride rawCell1498
def rawCell1499 : ℕ := by
  run_tac
    let w := short (thin 10 0x60a1c9f20e87e432af284e029ad13241a8516aa40706a219a0c49341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1310 : ℕ := Short.expand stream stride rawCell1499
def rawCell1500 : ℕ := by
  run_tac
    let w := short (thin 28 0x67495085e516a5a5e00c1490662a53a6855091050baeaf91543127c8363d90d4a020751340abba80a1f90b2bca0d90741ae3f062029abc3834f2648130a2d4ca0209c0a35b4026a70a6d5080e02c43341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1311 : ℕ := Short.expand stream stride rawCell1500
def rawCell1501 : ℕ := by
  run_tac
    let w := short (thin 40 0x9c396085e52aa5a5c00c157066294b4a51e74d093d5a1d90b40684884902904a3aa12154d711fe8363290cca1a02175d7d22a83e4f90b47b210940406a268357750c43f20857941b20e875c7e0310440322f80d014d4a1c1ab91b4098556b63e500a145a114040b814682804d0e14da5901c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1312 : ℕ := Short.expand stream stride rawCell1501
def rawCell1502 : ℕ := by
  run_tac
    let w := short (thin 10 0x2a5a51c8aa0e513432bba84c9520d40fb5a8456ab028d69009a0c29b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1313 : ℕ := Short.expand stream stride rawCell1502
def rawCell1503 : ℕ := by
  run_tac
    let w := short (thin 35 0xce928911cae217944a96976030558198a6ad29559d3414f568290910a8aa6b88ca40b2868085d759c8aa0993e4311ec8465010a289a025dd4190fc8195e505c83a0b71f80e4a90608da0dc2ab531f282903ed62115a893240e85169650102e051ae201341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1314 : ℕ := Short.expand stream stride rawCell1503
def rawCell1504 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 674)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1315 : ℕ := Short.expand stream stride rawCell1504
def rawCell1505 : ℕ := by
  run_tac
    let w := short (thin 10 0x10bca18baeae93e4331ec84c8120d13c41a26e82a4c906a145a0940401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1316 : ℕ := Short.expand stream stride rawCell1505
def rawCell1506 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 676)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1317 : ℕ := Short.expand stream stride rawCell1506
def rawCell1507 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 677)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1318 : ℕ := Short.expand stream stride rawCell1507
def rawCell1508 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 678)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1319 : ℕ := Short.expand stream stride rawCell1508
def rawCell1509 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 679)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1320 : ℕ := Short.expand stream stride rawCell1509
def rawCell1510 : ℕ := by
  run_tac
    let w := short (thin 10 0x14fca1ca1a0e977432323acca2e0d42ab5a1f282a577068bae00c00c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1321 : ℕ := Short.expand stream stride rawCell1510
def rawCell1511 : ℕ := by
  run_tac
    let w := short (thin 10 0x1540a1c6520e16ed732ee84c8320d11b41a8556aafa9068aee00975c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1322 : ℕ := Short.expand stream stride rawCell1511
def rawCell1512 : ℕ := by
  run_tac
    let w := short (thin 28 0x5a29088e5152fcae2a814953f2a42c3ad5f61050aa6af8ff43119483650d0d0c3ea78c640b3048085bb5b4bba0d191d5b1d90608320b945c0f2368130aad4c7ca098fdc1b88d6a64f3051f520295dc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1323 : ℕ := Short.expand stream stride rawCell1512
def rawCell1513 : ℕ := by
  run_tac
    let w := short (thin 40 0x38b2a088e5292fcac2a815753f29549651c587590466bd7ab406fb0849edd04c05a12198d70345ab45df5c8ed6a2154d7d1fe83e3290b4a1a10187d4718c8366090c0b76a897741a323af63b20310840326f80c419048a2e0bbd24092b8836f6700a155a10f940b1fb80311ad0c9e605bea401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1324 : ℕ := Short.expand stream stride rawCell1513
def rawCell1514 : ℕ := by
  run_tac
    let w := short (thin 10 0x12fca1c7fa0e8c643330484df360d40535a8706aa3f706a235a093cc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1325 : ℕ := Short.expand stream stride rawCell1514
def rawCell1515 : ℕ := by
  run_tac
    let w := short (thin 35 0xb450a6f0ae2239444bf2b6aa05594fca6d25955161d54119aa9f610a8cc6b8177d4a3b5a8855359c7fa098ca43128684461f5a4632029824182dda9a5dd058c8eab8ec80ef9b061e920d95c4137b3829014d621c1a891b40e8556963e502c7ee0e446b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1326 : ℕ := Short.expand stream stride rawCell1515
def rawCell1516 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 686)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1327 : ℕ := Short.expand stream stride rawCell1516
def rawCell1517 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 687)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1328 : ℕ := Short.expand stream stride rawCell1517
def rawCell1518 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 688)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1329 : ℕ := Short.expand stream stride rawCell1518
def rawCell1519 : ℕ := by
  run_tac
    let w := short (thin 10 0x111ca18aa6ae8ca43328684c8020d10441a22f82a46d06a155a08f9401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1330 : ℕ := Short.expand stream stride rawCell1519
def rawCell1520 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 696)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1331 : ℕ := Short.expand stream stride rawCell1520
def rawCell1521 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 690)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1332 : ℕ := Short.expand stream stride rawCell1521
def rawCell1522 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 691)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1333 : ℕ := Short.expand stream stride rawCell1522
def rawCell1523 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 692)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1334 : ℕ := Short.expand stream stride rawCell1523
def rawCell1524 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 693)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1335 : ℕ := Short.expand stream stride rawCell1524
def rawCell1525 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 694)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1336 : ℕ := Short.expand stream stride rawCell1525
def rawCell1526 : ℕ := by
  run_tac
    let w := short (thin 10 0x26f0a18cc6ae177d723b5ace5560d10841a26f82af49068ae200bd9c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1337 : ℕ := Short.expand stream stride rawCell1526
def rawCell1527 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 701)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1338 : ℕ := Short.expand stream stride rawCell1527
def rawCell1528 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 703)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1339 : ℕ := Short.expand stream stride rawCell1528
def rawCell1529 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 705)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1340 : ℕ := Short.expand stream stride rawCell1529
def rawCell1530 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 707)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1341 : ℕ := Short.expand stream stride rawCell1530
def rawCell1531 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 718)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1342 : ℕ := Short.expand stream stride rawCell1531
def rawCell1532 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 722)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1343 : ℕ := Short.expand stream stride rawCell1532
def rawCell1533 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 740)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1344 : ℕ := Short.expand stream stride rawCell1533
def rawCell1534 : ℕ := by
  run_tac
    let w := short (thin 10 0x117e51b3294e69f2b20d084e9135d3e2ebaa8fd6b529aea9df50947341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1345 : ℕ := Short.expand stream stride rawCell1534
def rawCell1535 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x2cdafec847365f7e5455966d15a40000000000000000000000000000000000000000000000000000,7), (0x34000000000000000000029794ca3cd1e2b8201a235e8a1edcdc9dce5ece6661d233bd3de7c1085,8), (0xa5e01ec2b91ee612e371a9858e9c8772b476f6847cd78bcc12ed4030000000000000000000000000,13), (0xbc05df00621a282f1efc91886aef2e116445500f265e0c0fc6084c68c9e9d8b7a31911334a626d15,14), (0x8c47d39d6386c263524ed80aa925a43f818c38f6303c1d1f2c6bd20d00140540004000000c000000,15), (0x6af501af406745a036c38383372620b4bea9261a03d3536fcf303d03576429f2ecd5bb2d6901a0e,16), (0x9656551388abe030d95445693be501db1e459daaf4e4af0c59078000000071c08e02eb209d928085,17), (0x4000388e00000001861d966e8c8bd6e724f2d856f7740b0ad93b6e1600e8025,18), (0x6b454a57b744e0b637787884a09e5e152aa000000000000000000000000000000000000000000000,22), (0x4afe74332b9af690cacb724842a13772e295b1181179a42a860b2b648749771b08dcc1926b2b373,23)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v189 : ℕ := Short.expand stream stride rawCell1535
def rawCell1536 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 718)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1346 : ℕ := Short.expand stream stride rawCell1536
def rawCell1537 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1347 : ℕ := Short.expand stream stride rawCell1537
def rawCell1538 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 603)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1348 : ℕ := Short.expand stream stride rawCell1538
def rawCell1539 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 606)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1349 : ℕ := Short.expand stream stride rawCell1539
def rawCell1540 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 722)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1350 : ℕ := Short.expand stream stride rawCell1540
def rawCell1541 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 650)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1351 : ℕ := Short.expand stream stride rawCell1541
def rawCell1542 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 653)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1352 : ℕ := Short.expand stream stride rawCell1542
def rawCell1543 : ℕ := by
  run_tac
    let w := short (thin 10 0x1308a1c83a0e9a44322cbacc9e60d44935a1fe82a669068c6e00c04c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1353 : ℕ := Short.expand stream stride rawCell1543
def rawCell1544 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 673)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1354 : ℕ := Short.expand stream stride rawCell1544
def rawCell1545 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 710)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1355 : ℕ := Short.expand stream stride rawCell1545
def rawCell1546 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x165d6b8958e4c5211b36e102619c0000000000000000000000000000000000000000000000000000,7), (0xd8139a6e174f9d999802b1326d744b2e6b4823d4a6771d8ca95fa82e9cfe76c5e284c0eb09e15c7,8), (0x20d06b82cd6a466648e0dc2fd20a68440d7262cf80088b20182381b0000000000000000000000000,13), (0x9c1e1901a60fac966a30eb114562bdae906cba2710a96dc8459a37ba9379bfa69ab4adda2394bcb3,14), (0xc3e728cad72d3d413a6058712ea04885d0fd935b257be704a2047807000d0600003000001a000000,15), (0x28c50493601982c803dc00434c0ac235770892bf26175a0a6afbdd8f1b169cd3ca85979b0c359ef,16), (0xf74d7956925c587bd967da939af999de9c4cafac9e5151f66b3a400001bd8280b781e5e2605880cf,17), (0x2c000178800000001b40241d433b1800885c1d96e87864469ee0629f97c5311e,18), (0xe41816eeef36d2d2213b51f6abf2d503c02000000000000000000000000000000000000000000000,22), (0x2598832b34539c03c5cc4e25a4f16dca084d6db88a001e3223d474079277dec837624d216b32bce2,23), (0x1035093493ba2,24)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v190 : ℕ := Short.expand stream stride rawCell1546
def rawCell1547 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 710)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1356 : ℕ := Short.expand stream stride rawCell1547
def rawCell1548 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 599)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1357 : ℕ := Short.expand stream stride rawCell1548
def rawCell1549 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x83b156e807e098cb5f2d938c42500000000000000000000000000000000000000000000000000000,7), (0xddc1e3e0b1c71c1af4bd902d953a291d90744cb7239de8dc4f6457120a9e61435ec2810a33eed827,8), (0xca371295ddc89efe5b2bbf821c78315c3c7b9d59a290f2ec040c81e0000000000000000000000000,13), (0xc0c96c02a7f6084c6059a2747b596e03904d2e2a1c6232cb6c374e9c6a631c200f369e2f3b770239,14), (0x990d26e461429f90e13ddb1671f64c1cbdc5f958ef51cee8e9e3a606800505c00020000018000000,15), (0x41e902b9604b47283d700352e5afbba2f07d16b297c35a80fb370cb3e7360e975f0e182e310cb02,16), (0xba19baa0ba8c310010698ab4ae1f358cd4ef4b54a839d35042140000350e641de8368a92f8982ad,17), (0x8000741600000000c83f3bd84c3d2cccf46c818831cbafd2f31e8c338b538f5,18), (0x1c9a3ed1584dca740e84a32110f6694e005000000000000000000000000000000000000000000000,22), (0xbb69dee4e6522a60bd463ee0bcdf2754a1d1832158cf692118c8f314fae3ca190f52bb3cc544a391,23), (0xd916ab813b701c18,24)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v191 : ℕ := Short.expand stream stride rawCell1549
def rawCell1550 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 707)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1358 : ℕ := Short.expand stream stride rawCell1550
def rawCell1551 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 588)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1359 : ℕ := Short.expand stream stride rawCell1551
def rawCell1552 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 597)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1360 : ℕ := Short.expand stream stride rawCell1552
def rawCell1553 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x594473bf863648a0faad90dbc3540000000000000000000000000000000000000000000000000000,7), (0xc840051667bf5867453d58402a880702cce7499ca3cdd7ba56d60376806c092113a18e064b94819e,8), (0x4c00281207812000000000010006004d200001e,9), (0x2b28bd831c42afecab1231271d38f1d1bc9745c4d2b6d1180ff64020000000000000000000000000,13), (0x25fd01027dc5d38e0068e504be1f6bbc0cda078bc909d598a54193b4180a968b9ed780831725f0f4,14), (0x3fbb952a93e1bd3d0c8d5b4ee158728ea0e3afb559f11093bbdb600a00110240000000002e000000,15), (0x3ac03a3904a43603d59010d13026dc8ec9256824359005c221074151c29aee94e2d26776638c57,16), (0xf6b93a6743af4f19ae1854d477e14943f778bad0382520a97a150000026865402182bdf40960822e,17), (0x4400069a80000000018e512dbdfc95634ae1281d0c2278544028137f3c025b7a,18), (0x443811dde469a88c99ea770786ecc256c1d000000000000000000000000000000000000000000000,22), (0x6a0d175674274dca18525ddc7aca942b0782d06da907580a35b838e74eab24f3d758e930a2cdfbd,23), (0x664d20106e7652e012809,24)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v192 : ℕ := Short.expand stream stride rawCell1553
def rawCell1554 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1553)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1361 : ℕ := Short.expand stream stride rawCell1554
def rawCell1555 : ℕ := by
  run_tac
    let w := short (thin 10 0x1df7519b94ae3b597278f2cc96e5d1524ba2b396ac1b2e8c9e50affca1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1362 : ℕ := Short.expand stream stride rawCell1555
def rawCell1556 : ℕ := by
  run_tac
    let w := short (thin 10 0xcb25192a4ae28697252f2cd39a5d2ae4ba59196b2a12e96a650c8d4a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1363 : ℕ := Short.expand stream stride rawCell1556
def rawCell1557 : ℕ := by
  run_tac
    let w := short (thin 10 0xa1a51aae4ae950972b532ce5bcad1d2a1aa042aaf6c869085009fd201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1364 : ℕ := Short.expand stream stride rawCell1557
def rawCell1558 : ℕ := by
  run_tac
    let w := short (thin 10 0x16a651d0214e4214327f484c101ad1fc35a4226ab0c2d6a0fda0c36b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1365 : ℕ := Short.expand stream stride rawCell1558
def rawCell1559 : ℕ := by
  run_tac
    let w := short (thin 10 0x2542519d2a0e7b643284284cdc1ad40135a3f86aa43b06a185a0c1fb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1366 : ℕ := Short.expand stream stride rawCell1559
def rawCell1560 : ℕ := by
  run_tac
    let w := short (thin 28 0x480a90dafa95b7f5e388ea9740d652932d5052554124af48c97099b2b54665d41f4a74f794aa4528a63e5b328cad9f395ad592e0f1a5ba1ccaf76a9528db2cdeaa59bce4bb473966f9f2d07c0a2c72ca1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1367 : ℕ := Short.expand stream stride rawCell1560
def rawCell1561 : ℕ := by
  run_tac
    let w := short (thin 28 0x77dd506e5294d925e1daca93c7964be32d49fe552aacaf2859705492b4ace5d2caca72b894a5cd2898365b193cad5ff95b0e72e14de5ba9a4af997952c512ce75a59cb34bb6409673c12d0e04a2d0fca1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1368 : ℕ := Short.expand stream stride rawCell1561
def rawCell1562 : ℕ := by
  run_tac
    let w := short (thin 28 0x32c9504a92949fe5e1434a92979654d92d4434a545a4af541970ab92b56465d45b4a754394aadf28a5425b2d4cad91a95a5a28625bcabce214f3a541340854cfd1099efa1baac2a67a8851ed902a10a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1369 : ℕ := Short.expand stream stride rawCell1562
def rawCell1563 : ℕ := by
  run_tac
    let w := short (thin 28 0x286950ab929550e5e4a84a95a99651b2855a41051f020fa772b074a836810ad220a073df40b558509ed90b210a0d3fa41a680d60dc1ab82034f8026927f0d4d089a9c0ab5b4346a684ed5087602c30b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1370 : ℕ := Short.expand stream stride rawCell1563
def rawCell1564 : ℕ := by
  run_tac
    let w := short (thin 40 0x741d60dafaa9b7f5c388eb7740d5434b29e52659211cbd3f79468292c911e54a3e4b246f9709df2b537e5ca6aca282497c9192bd3365b28ccb083e9469ef2b548a5c4c7ca865195b3e72f5ab2531ca4a33f394c78d2c90e65bbc34a9467976e5d2891b6513d54ab79c9428e728df3e558f8141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1371 : ℕ := Short.expand stream stride rawCell1564
def rawCell1565 : ℕ := by
  run_tac
    let w := short (thin 40 0x32c9606e52a8d925c1dacb73c795419129d7c6591204bd2549464ff2c8a1a5494bcb224e9704b72b4a2a5c94a4a255597c50b2bca925b159cb05959465712b4b9a5c306ca832795abff2f61ce532984a358694ca6f2c94d25bcad4a955b97721f2898a2514eb4ab966942c8128e782559c0941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1372 : ℕ := Short.expand stream stride rawCell1565
def rawCell1566 : ℕ := by
  run_tac
    let w := short (thin 40 0x7819604a92a89fe5c1434b72979542a329e9b25903515d17928621a548270a48f91524c79709cd2b53865ca90ca28b497ca832bd5725b2c8cb08b6946a872b55be5c4a84a85a995b2352f4b45034b61439c828d2de54a710ab99da09a0b2b65f080a810a11fa20b3df40355850cf5105bdb201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1373 : ℕ := Short.expand stream stride rawCell1566
def rawCell1567 : ℕ := by
  run_tac
    let w := short (thin 40 0x9c2a0ab92a950e5c4a84b75a99549ba51e365092e8a1d683406d2084a6f504b64a1296c2b12de534ced0cd059423e043d4ee53ce950b5021504414067be836ab0ac3db20842141a7f4874d01a31c134304668c6e0d48101abbb7b493bf6b6774d08fe1a121134b815682868d0d09da590ec01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1374 : ℕ := Short.expand stream stride rawCell1567
def rawCell1568 : ℕ := by
  run_tac
    let w := short (thin 10 0x9fe51aa0cae543972adf2ccc910d53b95aa532aa7be86aab0a09ea201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1375 : ℕ := Short.expand stream stride rawCell1568
def rawCell1569 : ℕ := by
  run_tac
    let w := short (thin 10 0x15be51d2994eaac2b27a884cf0dad051b5a40b6aa868d6909da0bf3341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1376 : ℕ := Short.expand stream stride rawCell1569
def rawCell1570 : ℕ := by
  run_tac
    let w := short (thin 10 0x150e51d3b94e3df43355854ce29ad1fa35a0a36ab02ad690d1a0a13b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1377 : ℕ := Short.expand stream stride rawCell1570
def rawCell1571 : ℕ := by
  run_tac
    let w := short (thin 28 0x27f950a832962da5e2a1ca956f964f8685425b552e1a0f57f4314ee53694cad48ea0744140a850808f7d0b55614d3d441a6b4d60e29ab9e1b4f3f4692146d4d02da9c2cb5b4616a7076d52055a2a1a341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1378 : ℕ := Short.expand stream stride rawCell1571
def wireM10R3S0 : ℕ × ℕ := by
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
    let x ← collect [837, 834, 826, 825]
    let y ← collect [1416, 1419, 1435, 1441]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM10R3S0 : Bundle.Follows s 32 wireM10R3S0.1 wireM10R3S0.2 :=
  Bundle.follow readyGate3 (by decide +kernel) (by decide +kernel)

def wireM10R0S0 : ℕ × ℕ := by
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
    let x ← collect [837, 834, 826]
    let y ← collect [1422, 1424, 1440]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM10R0S0 : Bundle.Follows s 1 wireM10R0S0.1 wireM10R0S0.2 :=
  Bundle.follow readyGate0 (by decide +kernel) (by decide +kernel)

def wireM10R9S0 : ℕ × ℕ := by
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
    let x ← collect [826, 825, 822, 824]
    let y ← collect [1427, 1433, 1436, 1438]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM10R9S0 : Bundle.Follows s 32768 wireM10R9S0.1 wireM10R9S0.2 :=
  Bundle.follow readyGate9 (by decide +kernel) (by decide +kernel)

def wireM10R24S0 : ℕ × ℕ := by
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
    let x ← collect [596, 489]
    let y ← collect [1428, 1432]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM10R24S0 : Bundle.Follows s 1099511627776 wireM10R24S0.1 wireM10R24S0.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

def wireM10R12S0 : ℕ × ℕ := by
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
    let x ← collect [809, 808]
    let y ← collect [1437, 1442]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM10R12S0 : Bundle.Follows s 1048576 wireM10R12S0.1 wireM10R12S0.2 :=
  Bundle.follow readyGate12 (by decide +kernel) (by decide +kernel)

def wireM10R18S0 : ℕ × ℕ := by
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
    let x ← collect [740, 718, 722, 710, 707]
    let y ← collect [1444, 1536, 1540, 1547, 1550]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM10R18S0 : Bundle.Follows s 1073741824 wireM10R18S0.1 wireM10R18S0.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

def wireM10R21S0 : ℕ × ℕ := by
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
    let x ← collect [610, 628, 640, 647, 648, 651, 652, 665, 666, 674, 676, 677]
    let y ← collect [1445, 1462, 1474, 1481, 1482, 1484, 1485, 1496, 1497, 1504, 1506, 1507]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM10R21S0 : Bundle.Follows s 34359738368 wireM10R21S0.1 wireM10R21S0.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

def wireM10R21S1 : ℕ × ℕ := by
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
    let x ← collect [678, 679, 686, 687, 688, 696, 690, 691, 692, 693, 694, 701]
    let y ← collect [1508, 1509, 1516, 1517, 1518, 1520, 1521, 1522, 1523, 1524, 1525, 1527]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM10R21S1 : Bundle.Follows s 34359738368 wireM10R21S1.1 wireM10R21S1.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

def wireM10R21S2 : ℕ × ℕ := by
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
    let x ← collect [703, 705, 707, 718, 722, 740, 601, 603, 606, 650, 653, 673]
    let y ← collect [1528, 1529, 1530, 1531, 1532, 1533, 1537, 1538, 1539, 1541, 1542, 1544]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM10R21S2 : Bundle.Follows s 34359738368 wireM10R21S2.1 wireM10R21S2.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

def wireM10R21S3 : ℕ × ℕ := by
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
    let x ← collect [710, 599, 588, 597, 1553]
    let y ← collect [1545, 1548, 1551, 1552, 1554]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM10R21S3 : Bundle.Follows s 34359738368 wireM10R21S3.1 wireM10R21S3.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

lemma q1235 : Good s t1235 := Bundle.recover ready fiveMask_ok wiredM10R3S0 0 (by decide) t1235 p112 (by decide +kernel) (by decide +kernel)
lemma q1236 : Good s t1236 := shift hs t1236 1099514773504 0x148200587b00100014fc0057d7000a0015a10057fa00180015d800583a001700164100585e000a002b3e00349f000700202500323f00120030a00031ac001d0022590031a8000300232800319200120023120031cd000900239f0031ba0012002a580031a60018002af80031a5000d0030ac0031db00190030ab0031f90002002771003290001e0023df0031f4000f0023f800320200160024d600320400100027e80032a9000300245f00321e000d0024a9003248001800281300333300080024c90032ea000d0028c80033b6001d00466c0016ab0006003f6e00127c0003003fd20012fc0006003f9c0012d8001200400600130d00170044c5001a5b000900423f0015e2001b004539001a89000200391d0013d10002003d250017f6000b003c850017f400010039200013bb0003003cec001826000b0041d700235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p181 : Good s v181 := Short.verify (d:=stride) hs stream_ok v181 [(0x6f28644601179605b29e541c375b6787d86b6c60f8790141d392ce6f84447b20ba7645300000000,packedGroup1), (0x9001e0,packedGroup2), (0x4c19d03003800f060ae06c1b0833dd8000475397d08a1dc2f284c15440005400000000000000000,packedGroup3), (0xd0c91a52a5883602ad7806760002c00440000000000a003fa00010000006002400480000220de41d,group4), (0x70634b9f49a811d6445ce39b8e38e20da7c5dc1525f453d4030270ec8407e801c203d7aa0cc07b93,group5), (0x3b520b146003000d9000c2000002a3801f21b1497edad819c81b4598e18827a757812575e7e7a99c,group6), (0xc9d74c1b750ce620c8066800b201c03a80b4418db1530bd62,group7), (0xd8140d00000000504c1d01e8df3000000000000000000,group9), (0x8000000000000000000000000000000000000000000000000000000000000000000000,group10), (0xf00691e7309acae15b00882a0001c0065ba0000000000,group11), (0x400060000,group13), (0x200000000000000000000000000000a0000000000000000000000000000000000000000000000000,group18), (0xf540bd0041ea003b81310741e1000803ac624c001801103ae00101b30323049e05994f0580003000,group19), (0x600000002c0005a80e810028000000000000000000000000000000000000000000000000d8000,group20), (0x2c0a00360780070640050000000008180a0548003c06000c08800004c015158c5a6c00000060019,group21)] (Packet.add 21 q1235 (Packet.add 10 q1236 (Packet.add 14 q1234 (Packet.add 20 q1231 (Packet.add 5 p178 (Packet.add 25 p179 (Packet.add 27 p180 (partial_zero s)))))))) (by decide +kernel)
lemma q1237 : Good s t1237 := Bundle.recover ready fiveMask_ok wiredM10R3S0 5 (by decide) t1237 p111 (by decide +kernel) (by decide +kernel)
lemma q1238 : Good s t1238 := shift hs t1238 1099514773504 0x12a80074e500080014fc0057d700050015a10057fa001c0015d800583a000900164100585e001200202500323f0015002328003192000a002771003290000f0023df0031f400180023f8003202000d0024d6003204001a0027e80032a9000700245f00321e00050024a9003248000200281300333300160024c90032ea000d0028c80033b6000d00466c0016ab0018003f9c0012d8001700400600130d000f003c990017b8000900391d0013d10013003d250017f60013003c850017f4001b0039200013bb0013003cec00182600140041d700235e0005003d6d001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p182 : Good s v182 := Short.verify (d:=stride) hs stream_ok v182 [(0x6addc11c0f42c4ba285210051bce1542b674a22165da05873245805390ecf440928e19340000000,packedGroup1), (0x900060,packedGroup2), (0x501db8100bc41402d8e0380bd023130000d461a582a05e4f5090ec7c00005c00000000000000000,packedGroup3), (0x5db4eea71c082e09ead405600003c00440000000002c003160b82e00000e0026007400001c049004,group4), (0x4ea7abbe5e2b95262415b92e38250c11ec2f193190d6ba66e4311aa25c1b0801d9b9511020e0431e,group5), (0x8a5c0730e006000d0000b100000106d0092ba1ba4778d3a426b4c1365b1736713e87b64765df5840,group6), (0x9c1d6c749512321a5340010008380a034007381e39530a01f0,group7), (0xb01e0280000001c034170193329c00000000000000000,group9), (0x7000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x88398d2277d28bec8240a83a00016002d970000000000,group11), (0xc00a0000,group13), (0xd8000000000000000000000000000018000000000000000000000000000000000000000000000000,group18), (0x26c13043d28981b401aa0141af001102e50ca800b001b0540006c052828501a60e0bc30380007400,group19), (0x2c0001e8060140a800000000000000000000000000000000000000000000000098000,group20), (0x7019000801001801800a8000000004c41303bc007409003c0b00000580b564eeeaa400000078001,group21)] (Packet.add 19 q1237 (Packet.add 12 q1238 (Packet.add 24 q1236 (Packet.add 23 q1234 (Packet.add 16 q1231 (Packet.add 24 p178 (Packet.add 5 p179 (Packet.add 29 p180 (Packet.add 2 p181 (partial_zero s)))))))))) (by decide +kernel)
lemma q1239 : Good s t1239 := Bundle.recover ready fiveMask_ok wiredM10R0S0 0 (by decide) t1239 p112 (by decide +kernel) (by decide +kernel)
lemma p183 : Good s v183 := Short.verify (d:=stride) hs stream_ok v183 [(0x605ae6620f76f35374b7f9ae9b7d54edbd666b67c1f076f1c890e851dc7af28e9dded2b86000000,packedGroup1), (0x1800060,packedGroup2), (0x481a5802031817075ec04c0960092500001fac3c4f9b008fd24fccc180003800000000000000000,packedGroup3), (0x1a04b82ab9c83a0d460204a80000e00580000000001e001540002a00001b0006001000001e041c0b,group4), (0x43452c602c5ce8083e76f3561aec62ee427c38c7a6fd211e47dcdddc74197000004906dcd2d00805,group5), (0xc4e80bcdc00540034bc01780000142201a4aea22a5746175c71aaeea405cc752a0656303f4b32580,group6), (0x712d077364c3557076018dc00008030602025c12bddf670fc4,group7), (0x703c0480000000d03c18047604e800000000000000000,group9), (0xe800000000000000000000000000000000000000000000000000000000000000000000,group10), (0x881361a0556700a1b9009028000260028e40000000000,group11), (0xa8000,group13), (0x58000000000000000000000000000061400000000000000000000000000000000000000000000000,group18), (0x4b01bdd3aa128170001801c14b801306c4a1e400c8007043a0030045034402480026710740004c00,group19), (0x74058000000180001600c018008000000000000000000000000000000000000000000000000c0000,group20), (0x600f000000801307800f0000000004cc110556005c0900080e80000040497b484b8e00000040017,group21)] (Packet.add 13 q1239 (Packet.add 18 q1237 (Packet.add 29 q1236 (Packet.add 28 q1234 (Packet.add 27 q1231 (Packet.add 11 p178 (Packet.add 26 p179 (Packet.add 30 p180 (Packet.add 14 p181 (Packet.add 26 p182 (partial_zero s))))))))))) (by decide +kernel)
lemma q1240 : Good s t1240 := Bundle.recover ready fiveMask_ok wiredM10R0S0 5 (by decide) t1240 p111 (by decide +kernel) (by decide +kernel)
lemma q1241 : Good s t1241 := shift hs t1241 1099514773536 0x15d80074e500030023f80057d7000e00281300583a00190024c900585e0013003f9c0031a5001a003c99003202001a00391d00320400150041d7003333001a003d6d0032ea0001003da60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p184 : Good s v184 := Short.verify (d:=stride) hs stream_ok v184 [(0x2f38789a04984131ca6abfcf25b5a7fa4cce89e5b1ac48afcb204f4a8ec36a0fe85a6bae8000000,packedGroup1), (0x1700280,packedGroup2), (0x2c0bf0060f581903bb7048142038b4800045161335d7ee96a1bdeb68c0007800000000000000000,packedGroup3), (0xb6552f4b34c82e02c45e0024000340008000000000020071005016000019002e00400000040a2807,group4), (0x3166185752ece2f34cfc7d22bdceb254934d4c92aae112a8d8a60a0330085000b6d8b11cb18064d1,group5), (0x64a083100060000d84042c0000042982c04df4b2f8e0e5481571651c0a279744ac8719cc458c5fb,group6), (0x9ef28ea047c0120bc7496a8002700004340e9001086de8ac6d,group7), (0x20020600000001000c190690701800000000000000000,group9), (0xe800000000000000000000000000000000000000000000000000000000000000000000,group10), (0x401ddd5d13453de59220b0080003c0032a40000000000,group11), (0x3800b0000,group13), (0xc00000000000000000000000000000a1c00000000000000000000000000000000000000000000000,group18), (0x43005bde15a9c01e02c50180e2800200233310005000200e8005c09e01d902580ec02b0080006400,group19), (0xba5a0000000640003900a83804800000000000000000000000000000000000000000000000028000,group20), (0x6c0c003c09800d0700040000000007c801043200100500060f000004c11c796e2924000000b0011,group21)] (Packet.add 3 q1240 (Packet.add 28 q1241 (Packet.add 13 q1238 (Packet.add 13 q1236 (Packet.add 13 q1234 (Packet.add 8 q1231 (Packet.add 17 p178 (Packet.add 29 p179 (Packet.add 5 p180 (Packet.add 20 p181 (Packet.add 4 p182 (Packet.add 15 p183 (partial_zero s))))))))))))) (by decide +kernel)
lemma q1242 : Good s t1242 := Bundle.recover ready fiveMask_ok wiredM10R9S0 0 (by decide) t1242 p110 (by decide +kernel) (by decide +kernel)
lemma q1243 : Good s t1243 := Bundle.recover ready fiveMask_ok wiredM10R24S0 0 (by decide) t1243 q504 (by decide +kernel) (by decide +kernel)
lemma q1244 : Good s t1244 := shift hs t1244 1099514773505 0x16410074e500030024d60057d7000e0024c900583a00190028c800585e00130040060031a5001a00391d003202001a003d250032040015003d6d003333001a003da60032ea000100428b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p185 : Good s v185 := Short.verify (d:=stride) hs stream_ok v185 [(0x243930160569daddd700c53ce5a368af65648c4a2edd78000000000000000000000000000000000,packedGroup1), (0x1300120,packedGroup2), (0xc1a60120e2012061ab00015a83bb90000449c3965d889ac3e630d5e40006c00000000000000000,packedGroup3), (0xeb70e22477b03009e80d036e000240048000000000240010a020100000030006000800001e0b141e,group4), (0x7e08a9463ea1273ec657ec48e30dae96cefa06e32151e199c211c3dbac07b000263d9ec71be00dd0,group5), (0x81f206ecc00340098000b1800001d7482a675887bb36e010254cd4438ba0783c2c801a0164521f8a,group6), (0x72dad7d1be0f8b9331ab2a400d3c1c064c01e40c61d54f55de,group7), (0xd8340700000001e06c1804721d6800000000000000000,group9), (0x4000000000000000000000000000000000000000000000000000000000000000000000,group10), (0xa830354f6d192e9d70e04834000180063570000000000,group11), (0xd8c34b464cb45a9bd4197d29bf13a11a93bef52e4f2af78402e280b00000000000000003c00d8000,group13), (0xd0c3b901eba530ed99bb5dd4bbf0371427dc7454b24a7bf3121a1968c9e89ccec93c619a486f1f26,group14), (0xe5c1ca4c9127a898e54419d988eba0055c0abd8fca350e35878aaa09801c01c00030000032000000,group15), (0x18000500002c000010050220000072135a81b2ddcc1c575173714561d0817a873b5cdcd979f75f3,group16), (0xedecf79907781f7dac614419352fdeb32091407b389c939f6dc94ea00000d3c00000a00000000040,group17), (0xaf01bc030f000a0aac20e1248db415bc6a144482c597c596a294df8d049ed8afcf25ef8ed7a9451b,group18), (0xc040b7b7bbda00128255020167000f00ef76b000d0004049a004818702d1052c0b6ad20473404dc0,group19), (0x4ca02800c05400802801815e791323a4c73b0bd6878c40b07cf1f9df4637639ae03911bea0,group20), (0x4a41303a800803802800f02ad4e34029813070403940c043c0a0180e50033cdcf33ce00000700100,group21)] (Packet.add 15 q1242 (Packet.add 16 q1243 (Packet.add 26 q1244 (Packet.add 18 q1241 (Packet.add 24 q1238 (Packet.add 25 q1236 (Packet.add 14 q1234 (partial_zero s)))))))) (by decide +kernel)
lemma q1245 : Good s t1245 := Quick.move hs ready readyGate6 t1245 p110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1246 : Good s t1246 := Bundle.recover ready fiveMask_ok wiredM10R24S0 5 (by decide) t1246 q404 (by decide +kernel) (by decide +kernel)
lemma q1247 : Good s t1247 := Bundle.recover ready fiveMask_ok wiredM10R9S0 5 (by decide) t1247 q715 (by decide +kernel) (by decide +kernel)
lemma p186 : Good s v186 := Short.verify (d:=stride) hs stream_ok v186 [(0x5d28563205e66dba5f99b03d4d9ea79395ae2d726f97c042378df69ed2e88d7a000000000000000,packedGroup1), (0x300240,packedGroup2), (0x401b81e00d01900414060005026600000b3585eceee10b679991e9380002400000000000000000,packedGroup3), (0xab30312cfd48000c80eb051a0003c00600000000000e0041202030000008000a005c0000320b381d,group4), (0xa93ac1dfe80f8dce55ec13ddf4eaf40164af43cd70d9ccd2a00000658092800c57737ad6a702254,group5), (0xdaa07a84001c00480006a800001afc00a70d341edc5dae3a0ce893a7b54ce3a0c5a696182180440,group6), (0x94c1d60caa355ed91502ba4004480c066e0428184e90250e8a,group7), (0x28040a00000001000c050774eacc00000000000000000,group9), (0x6800000000000000000000000000000000000000000000000000000000000000000000,group10), (0x8026f191feb1099cd0a0201a000140065d60000000000,group11), (0xd965093a88321cab562c5b3cc8ce99550dad2b012f287d2c034241a00000000000000000c00e8000,group13), (0x9c04bc80249f4d55f0788f0671a262b1cd17f6a00e9d30e63b4c751095db9a0286de3bdec907ba79,group14), (0x7a1dab61fb53d6c72bb6a852ac294042dd76eb7d8593defb92b2640d001a0440004800003c000000,group15), (0x7000060000780000000a82c00000fa4a9961938748c1aee86e5cc76f5b12d1087045d96898812d4,group16), (0x38690335d7c9b45b0c89bd0f0e82355eed4b082e9747a845c019294100001c800001200000000240,group17), (0xb5415b81fd048006d6e0dd1c14c8191aa9d1ac49f76eb689af4f5b3b2bad24dc25223d61ee8be2f5,group18), (0xa30092d96c0e014980a5024191001805f6c50c00800100038003804d80dc07620cd3d20365d04400,group19), (0xd473d068000841507540582807814ebab156bd2086872cd31a44bb0c93cfe52c772bd771d61b9ee0,group20), (0xa441804a20b815d0340b3025c9f0004080b0422096817044a0f00a0ebc037d483ee1a006c0378299,group21)] (Packet.add 26 q1245 (Packet.add 5 q1246 (Packet.add 2 q1247 (Packet.add 5 q1243 (Packet.add 13 q1244 (Packet.add 17 q1241 (Packet.add 3 q1238 (Packet.add 19 q1236 (Packet.add 1 q1234 (Packet.add 10 p185 (partial_zero s))))))))))) (by decide +kernel)
lemma q1248 : Good s t1248 := Bundle.recover ready fiveMask_ok wiredM10R3S0 10 (by decide) t1248 p110 (by decide +kernel) (by decide +kernel)
lemma q1249 : Good s t1249 := Bundle.recover ready fiveMask_ok wiredM10R9S0 10 (by decide) t1249 q712 (by decide +kernel) (by decide +kernel)
lemma q1250 : Good s t1250 := Bundle.recover ready fiveMask_ok wiredM10R12S0 0 (by decide) t1250 q699 (by decide +kernel) (by decide +kernel)
lemma q1251 : Good s t1251 := Bundle.recover ready fiveMask_ok wiredM10R9S0 15 (by decide) t1251 q714 (by decide +kernel) (by decide +kernel)
lemma p187 : Good s v187 := Short.verify (d:=stride) hs stream_ok v187 [(0x72ba62f20dbfa89980724c0893d179b4b3c26eab5254061ae0d8942526f2de4067444cb80000000,packedGroup1), (0x6001c0,packedGroup2), (0x68174010048c0207a790080c5035c50000b900cde4937146058c340a00005000000000000000000,packedGroup3), (0x6ca3e9318a78360a1f0005340001c003000000000006006b8008300000030018007000000608840d,group4), (0x3177576ab05926eaf5065b292c2738ac8cee0b08643b3560e013fd56ec001800410e2ed0f6201380,group5), (0xa64806bb400200053000d6000000733022ee95e70b2b9f4e758f9247aeb22247adb5909950f4592a,group6), (0xe9f3a5f14c3aa5d47140bc40071c1d035809100cd91d550da4,group7), (0x58380880000001501c09059678f800000000000000000,group9), (0x3800000000000000000000000000000000000000000000000000000000000000000000,group10), (0x182e3654ddc201a19d2010180000a002f8d0000000000,group11), (0x3958340bdcb6a1c54ed67aa3849dee8842ce100e5c75d1a415b6c1000000000000000007000c0000,group13), (0x38c7ae819298c2f0b1d76253b9e5fd09855b5bdc3687bd120c8b4bdba9db827b2a6c7df5c40d9724,group14), (0xd2892b50d3ca59da5af332a1c960d3370797792f389427119c46f00080180240005c00001a000000,group15), (0x6c000440001800001c0183c00000e3ef50621710dfcf0056bf340d9ae7e6a6fdabed0e1577b612b,group16), (0x400309011d30d32515605068adc71e735510fabaa8b24991d0f5664d8000bf000001000000000380,group17), (0x7e400180090032001b60038c075c00f01050aac1dba21ede8fe362edb60522c98be1a2c08360af80,group18), (0xe2c1b52692bd4059806e020045800d00c91010005001701ae000802e836f02cc08bf54070ba067c0,group19), (0x40002e005c00026005808050011d14978a79ae0880b05447a50af630197675f3fc88c8bc78520,group20), (0xc0d0014078007044001800b51ac05541e0138000011002c0b00000681626a47139e00000088005,group21)] (Packet.join (Packet.add 14 q1248 (Packet.add 17 q1249 (Packet.add 14 q1250 (Packet.add 20 q1251 (Packet.add 24 q1247 (Packet.add 4 q1243 (Packet.add 21 q1244 (Packet.add 17 q1241 (Packet.add 3 q1238 (Packet.add 15 q1236 (Packet.add 14 q1234 (Packet.add 19 q1231 (Packet.add 30 p178 (Packet.add 24 p180 (Packet.add 21 p181 (Packet.add 23 p182 (partial_zero s))))))))))))))))) (Packet.add 27 p183 (Packet.add 21 p184 (partial_zero s)))) (by decide +kernel)
lemma q1252 : Good s t1252 := Bundle.recover ready fiveMask_ok wiredM10R0S0 10 (by decide) t1252 p110 (by decide +kernel) (by decide +kernel)
lemma q1253 : Good s t1253 := Bundle.recover ready fiveMask_ok wiredM10R3S0 15 (by decide) t1253 q715 (by decide +kernel) (by decide +kernel)
lemma q1254 : Good s t1254 := Bundle.recover ready fiveMask_ok wiredM10R12S0 5 (by decide) t1254 q698 (by decide +kernel) (by decide +kernel)
lemma p188 : Good s v188 := Short.verify (d:=stride) hs stream_ok v188 [(0x10c409c605f8084bc0aed87211220cbb827b63d0d24bd4cfd551cf3262cdf84bbfa0ff458000000,packedGroup1), (0x1a00060,packedGroup2), (0x240730260254040582d0540f500d1d8000007b2e90e2d49c6cd693b980000400000000000000000,packedGroup3), (0xa2b90b44d0381e080bd90378000040068000000000220044a030200000090010001c00001a094816,group4), (0x3aa8cbaee124dc542783001119a5784ef749088acbf99de9c40b538434017000816c408447c0783e,group5), (0xed820ac100060009940015800002ba2038169dc74129b4e187cf91146f88c07d810c162c525cc389,group6), (0xb3e1b2c94b8048e9df0d62c0085016041202480305a179a835,group7), (0xa0160500000000b04c060418f07800000000000000000,group9), (0x1800000000000000000000000000000000000000000000000000000000000000000000,group10), (0x682ced97d09db3984080a00e00002001a8a0000000000,group11), (0x6372edfa11a4af1d1a94468f35b1183bdf98f41851e4172c05a081700000000000000000400f0000,group13), (0x639d208336339e87e704cad6230d017f3c5a5211e49c2976f93a5a126b02bac36a89c1813c01347d,group14), (0x96bb6a57861af21ad086e6af1b4f86e45c3c416867b5ec7731d8a607801302c00010000012000000,group15), (0x80001c000700000300702000001860a57ced477920803d4a82409328d04ac812a2978b544a4d6a,group16), (0xd81f7b0361e3976d3540d3eba11e70c27477c0b22f87d37717814dd1000024400003600000000220,group17), (0x70c007000b000600704006380c10007236d7ea8f160ef092a88a4f8126edeabb324d3e9f9f47aa20,group18), (0xde80022e2060009b81e704c1a1000a018245d400480100344003004882da040802582a075b204200,group19), (0xb45ef000800080001940f03c0a0007937a43ae328fba0a3f5d42f7a84e6fb04c58221b3d9b12bd60,group20), (0x7819001a0a801a02400e000ad7280030090748002c1d00360b0000070041a7cbdbd800000088017,group21)] (Packet.join (Packet.add 12 q1252 (Packet.add 19 q1253 (Packet.add 3 q1254 (Packet.add 13 q1250 (Packet.add 23 q1247 (Packet.add 29 q1243 (Packet.add 28 q1244 (Packet.add 26 q1241 (Packet.add 10 q1238 (Packet.add 23 q1236 (Packet.add 1 q1234 (Packet.add 9 q1231 (Packet.add 21 p178 (Packet.add 26 p179 (Packet.add 13 p180 (Packet.add 13 p181 (partial_zero s))))))))))))))))) (Packet.add 12 p182 (Packet.add 4 p183 (Packet.add 24 p184 (Packet.add 9 p187 (partial_zero s)))))) (by decide +kernel)
lemma q1255 : Good s t1255 := Bundle.recover ready fiveMask_ok wiredM10R18S0 0 (by decide) t1255 p109 (by decide +kernel) (by decide +kernel)
lemma q1256 : Good s t1256 := Bundle.recover ready fiveMask_ok wiredM10R21S0 0 (by decide) t1256 p98 (by decide +kernel) (by decide +kernel)
lemma q1257 : Good s t1257 := shift hs t1257 68719476739 0x209f0074e50003002d2a0057d7000e002df400583a0019002fd000585e00130043300031a5001a00443f003202001a0049240032040015004afd003333001a004afb0032ea00010050700033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1258 : Good s t1258 := shift hs t1258 68719476770 0x1c2d0074e50003002a010057d7000e002de000583a0019002df400585e0013003e840031a5001a004469003202001a00443f0032040015004acc003333001a004afd0032ea0001004afb0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1259 : Good s t1259 := shift hs t1259 68719476801 0x1c1c0074e500030029fd0057d7000e002de800583a0019002de000585e0013003e440031a5001a004429003202001a0044690032040015004ae6003333001a004acc0032ea0001004afd0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1260 : Good s t1260 := shift hs t1260 68719476832 0x203c0074e50003002cc20057d7000e002fac00583a0019002de800585e00130043210031a5001a00491e003202001a00442900320400150050b5003333001a004ae60032ea0001004acc0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1261 : Good s t1261 := shift hs t1261 68719476800 0x17730074e50008001a510057d70005001aa40057fa001c00203c00583a0009001c1c00585e0012002f6e00323f0015002857003192000a002d07003290000f0029ec0031f40018002cc2003202000d0029fd003204001a002d5d0032a90007002d0600321e0005002a430032480002002fac0033330016002de80032ea000d002de00033b6000d0042fa0016ab00180043210012d80017003e4400130d000f00491e0017b800090044290013d100130044690017f600130049340017f4001b00444b0013bb001300441e00182600140050b500235e0005004ae6001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1262 : Good s t1262 := shift hs t1262 68719476800 0x193c00587b0010001a510057d7000a001aa40057fa001800203c00583a0017001c1c00585e000a0024fe00349f0007002f6e00323f00120028050031ac001d0028a20031a800030028570031920012002bfe0031cd00090028e30031ba00120028e00031a6001800293d0031a5000d002c920031db00190029b90031f90002002d07003290001e0029ec0031f4000f002cc200320200160029fd0032040010002d5d0032a90003002d0600321e000d002a430032480018002fac0033330008002de80032ea000d002de00033b6001d0042fa0016ab00060042c700127c0003003e7f0012fc00060043210012d80012003e4400130d00170048ce001a5b00090043db0015e2001b0043f8001a8900020044290013d100020044690017f6000b0049340017f4000100444b0013bb000300441e001826000b0050b500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1263 : Good s t1263 := shift hs t1263 68719477762 0x1ae60074e50003002a410057d7000e002a4f00583a0019002d7100585e00130043480031a5001a003f04003202001a0043e6003204001500441e003333001a00442a0032ea000100493c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1264 : Good s t1264 := shift hs t1264 68719477793 0x16990074e500030026bb0057d7000e002a4300583a0019002a4f00585e0013003ebe0031a5001a003f0d003202001a003f04003204001500444b003333001a00441e0032ea000100442a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1265 : Good s t1265 := shift hs t1265 68719477824 0x1aa40074e500030029ec0057d7000e002d0600583a0019002a4300585e00130042f90031a5001a0043a3003202001a003f0d0032040015004934003333001a00444b0032ea000100441e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1266 : Good s t1266 := shift hs t1266 68719477792 0x12020074e500080016b00057d70005001a6c0057fa001c001aa400583a000900169900585e0012002d7d00323f0015002a1b003192000a0029f2003290000f002a200031f400180029ec003202000d0026bb003204001a002d4a0032a90007002d5d00321e0005002a770032480002002d060033330016002a430032ea000d002a4f0033b6000d003e030016ab00180042f90012d80017003ebe00130d000f0043a30017b80009003f0d0013d10013003f040017f6001300496c0017f4001b00446a0013bb0013004425001826001400493400235e000500444b001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1267 : Good s t1267 := shift hs t1267 68719477792 0x14f100587b00100016b00057d7000a001a6c0057fa0018001aa400583a001700169900585e000a00200800349f0007002d7d00323f00120024700031ac001d0024f60031a80003002a1b00319200120028570031cd00090025740031ba00120025750031a600180029450031a5000d00293d0031db001900260e0031f900020029f2003290001e002a200031f4000f0029ec00320200160026bb0032040010002d4a0032a90003002d5d00321e000d002a770032480018002d060033330008002a430032ea000d002a4f0033b6001d003e030016ab0006003e0d00127c00030039fb0012fc00060042f90012d80012003ebe00130d0017004321001a5b0009003e440015e2001b003e84001a890002003f0d0013d10002003f040017f6000b00496c0017f4000100446a0013bb0003004425001826000b00493400235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1268 : Good s t1268 := shift hs t1268 68719478816 0x1a6c0074e50003002a200057d7000e002d5d00583a0019002a7700585e00130042f20031a5001a004395003202001a003ee7003204001500496c003333001a00446a0032ea00010044250033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1269 : Good s t1269 := shift hs t1269 68719478784 0x15ea0074e50008001a400057d70005001f6b0057fa001c001a6c00583a0009001afb00585e0012002eae00323f0015002e41003192000a002e22003290000f002e2b0031f40018002a20003202000d002a31003204001a0030190032a90007002d4a00321e0005002d680032480002002d5d0033330016002a770032ea000d002da20033b6000d0043180016ab00180042f20012d8001700437200130d000f0043950017b80009003ee70013d100130044480017f600130049bb0017f4001b0044a10013bb00130049b6001826001400496c00235e000500446a001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1270 : Good s t1270 := shift hs t1270 68719478784 0x192a00587b0010001a400057d7000a001f6b0057fa0018001a6c00583a0017001afb00585e000a00219600349f0007002eae00323f00120028330031ac001d002ba50031a80003002e410031920012002a1b0031cd0009002a510031ba00120029a20031a60018002ca70031a5000d0029450031db0019002a050031f90002002e22003290001e002e2b0031f4000f002a200032020016002a3100320400100030190032a90003002d4a00321e000d002d680032480018002d5d0033330008002a770032ea000d002da20033b6001d0043180016ab0006003e2700127c0003003e320012fc00060042f20012d8001200437200130d00170042f9001a5b0009003ebe0015e2001b004348001a890002003ee70013d100020044480017f6000b0049bb0017f400010044a10013bb00030049b6001826000b00496c00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1271 : Good s t1271 := shift hs t1271 68719479808 0x1f6b0074e50003002e2b0057d7000e002d4a00583a0019002d6800585e00130049f60031a5001a0044f9003202001a0044c400320400150049bb003333001a0044a10032ea00010049b60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1272 : Good s t1272 := shift hs t1272 68719478784 0x15ea0074e500020019960057e4001c001a400057d70004001f6b0057fa001b001a6c00583a0016001afb00585e000d00219600349f0015002eae00323f000a0028330031ac000a002e4100319200150029a20031a600180029450031db0005002a050031f90002002e220032900013002e2b0031f40009002a200032020018002a3100320400110030190032a90014002d4a00321e0002002d68003248000c002d5d0033330006002a770032ea000b002da20033b6000b0043180016ab00070049f60016fc00180042f9001a5b001b003ebe0015e20013004348001a8900140044f900139a00180044c400139700110043950017b8000e003ee70013d1000b0044480017f6000b0049bb0017f4001c0044a10013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1273 : Good s t1273 := Bundle.recover ready fiveMask_ok wiredM10R21S0 5 (by decide) t1273 q529 (by decide +kernel) (by decide +kernel)
lemma q1274 : Good s t1274 := shift hs t1274 68719509506 0x1ae10074e50003002d630057d7000e002a0100583a0019002d2a00585e0013003e4c0031a5001a00443b003202001a0049ab0032040015004469003333001a00443f0032ea00010049240033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1275 : Good s t1275 := shift hs t1275 68719509537 0x16590074e50003002a150057d7000e0029fd00583a0019002a0100585e00130039fb0031a5001a0043c8003202001a00443b0032040015004429003333001a0044690032ea000100443f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1276 : Good s t1276 := shift hs t1276 68719509568 0x1a510074e50003002d070057d7000e002cc200583a00190029fd00585e0013003e0d0031a5001a0048e9003202001a0043c8003204001500491e003333001a0044290032ea00010044690033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1277 : Good s t1277 := shift hs t1277 68719509536 0x11e40074e50008001a840057d700050016b00057fa001c001a5100583a000900165900585e0012002c9d00323f00150024f6003192000a002d2b003290000f0029f20031f40018002d07003202000d002a15003204001a002a200032a900070029ec00321e00050026bb0032480002002cc200333300160029fd0032ea000d002a010033b6000d0042cc0016ab0018003e0d0012d800170039fb00130d000f0048e90017b800090043c80013d1001300443b0017f600130043a30017f4001b003f0d0013bb0013003f04001826001400491e00235e0005004429001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1278 : Good s t1278 := shift hs t1278 68719509536 0x14f000587b0010001a840057d7000a0016b00057fa0018001a5100583a001700165900585e000a001fe800349f0007002c9d00323f001200246c0031ac001d0028680031a800030024f600319200120028a20031cd00090025210031ba00120029a00031a600180025750031a5000d0028e00031db00190025db0031f90002002d2b003290001e0029f20031f4000f002d070032020016002a150032040010002a200032a900030029ec00321e000d0026bb0032480018002cc200333300080029fd0032ea000d002a010033b6001d0042cc0016ab000600432800127c0003003e4a0012fc0006003e0d0012d800120039fb00130d00170042c7001a5b0009003e7f0015e2001b003e8b001a8900020043c80013d1000200443b0017f6000b0043a30017f40001003f0d0013bb0003003f04001826000b00491e00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1279 : Good s t1279 := shift hs t1279 68719510529 0x165a0074e50003002a0f0057d7000e0026bb00583a0019002a4100585e0013003e320031a5001a003f00003202001a00441b0032040015003f0d003333001a003f040032ea00010043e60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1280 : Good s t1280 := shift hs t1280 68719510560 0x16b00074e500030029f20057d7000e0029ec00583a00190026bb00585e0013003e270031a5001a0043a4003202001a003f0000320400150043a3003333001a003f0d0032ea0001003f040033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1281 : Good s t1281 := shift hs t1281 68719510528 0x116e0074e50008001a350057d70005001a400057fa001c0016b000583a000900165a00585e0012002aaf00323f0015002ba5003192000a002e07003290000f002e220031f400180029f2003202000d002a0f003204001a002e2b0032a90007002a2000321e0005002a3100324800020029ec00333300160026bb0032ea000d002a410033b6000d0042c80016ab0018003e270012d80017003e3200130d000f0043a40017b80009003f000013d1001300441b0017f600130043950017f4001b003ee70013bb001300444800182600140043a300235e0005003f0d001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1282 : Good s t1282 := shift hs t1282 68719510528 0x14a400587b0010001a350057d7000a001a400057fa00180016b000583a001700165a00585e000a001b9800349f0007002aaf00323f00120024860031ac001d002b860031a80003002ba500319200120024f60031cd00090025170031ba00120029770031a600180029a20031a5000d0025750031db001900263f0031f90002002e07003290001e002e220031f4000f0029f20032020016002a0f0032040010002e2b0032a90003002a2000321e000d002a3100324800180029ec00333300080026bb0032ea000d002a410033b6001d0042c80016ab0006003e1800127c0003003e3e0012fc0006003e270012d80012003e3200130d0017003e0d001a5b00090039fb0015e2001b003e4c001a890002003f000013d1000200441b0017f6000b0043950017f40001003ee70013bb0003004448001826000b0043a300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cells22 : List ℕ := [rawCell1408, rawCell1409, rawCell1410, rawCell1411, rawCell1412, rawCell1413, rawCell1414, rawCell1415, rawCell1416, rawCell1417, rawCell1418, rawCell1419, rawCell1420, rawCell1421, rawCell1422, rawCell1423, rawCell1424, rawCell1425, rawCell1426, rawCell1427, rawCell1428, rawCell1429, rawCell1430, rawCell1431, rawCell1432, rawCell1433, rawCell1434, rawCell1435, rawCell1436, rawCell1437, rawCell1438, rawCell1439, rawCell1440, rawCell1441, rawCell1442, rawCell1443, rawCell1444, rawCell1445, rawCell1446, rawCell1447, rawCell1448, rawCell1449, rawCell1450, rawCell1451, rawCell1452, rawCell1453, rawCell1454, rawCell1455, rawCell1456, rawCell1457, rawCell1458, rawCell1459, rawCell1460, rawCell1461, rawCell1462, rawCell1463, rawCell1464, rawCell1465, rawCell1466, rawCell1467, rawCell1468, rawCell1469, rawCell1470, rawCell1471]
def group22 : Short.Bucket s stream stride := ⟨cells22,by decide +kernel,directPush (x:=rawCell1408) (by decide +kernel) q1230 (directPush (x:=rawCell1409) (by decide +kernel) q1231 (directPush (x:=rawCell1410) (by decide +kernel) p178 (directPush (x:=rawCell1411) (by decide +kernel) q1232 (directPush (x:=rawCell1412) (by decide +kernel) p179 (directPush (x:=rawCell1413) (by decide +kernel) q1233 (directPush (x:=rawCell1414) (by decide +kernel) q1234 (directPush (x:=rawCell1415) (by decide +kernel) p180 (directPush (x:=rawCell1416) (by decide +kernel) q1235 (directPush (x:=rawCell1417) (by decide +kernel) q1236 (directPush (x:=rawCell1418) (by decide +kernel) p181 (directPush (x:=rawCell1419) (by decide +kernel) q1237 (directPush (x:=rawCell1420) (by decide +kernel) q1238 (directPush (x:=rawCell1421) (by decide +kernel) p182 (directPush (x:=rawCell1422) (by decide +kernel) q1239 (directPush (x:=rawCell1423) (by decide +kernel) p183 (directPush (x:=rawCell1424) (by decide +kernel) q1240 (directPush (x:=rawCell1425) (by decide +kernel) q1241 (directPush (x:=rawCell1426) (by decide +kernel) p184 (directPush (x:=rawCell1427) (by decide +kernel) q1242 (directPush (x:=rawCell1428) (by decide +kernel) q1243 (directPush (x:=rawCell1429) (by decide +kernel) q1244 (directPush (x:=rawCell1430) (by decide +kernel) p185 (directPush (x:=rawCell1431) (by decide +kernel) q1245 (directPush (x:=rawCell1432) (by decide +kernel) q1246 (directPush (x:=rawCell1433) (by decide +kernel) q1247 (directPush (x:=rawCell1434) (by decide +kernel) p186 (directPush (x:=rawCell1435) (by decide +kernel) q1248 (directPush (x:=rawCell1436) (by decide +kernel) q1249 (directPush (x:=rawCell1437) (by decide +kernel) q1250 (directPush (x:=rawCell1438) (by decide +kernel) q1251 (directPush (x:=rawCell1439) (by decide +kernel) p187 (directPush (x:=rawCell1440) (by decide +kernel) q1252 (directPush (x:=rawCell1441) (by decide +kernel) q1253 (directPush (x:=rawCell1442) (by decide +kernel) q1254 (directPush (x:=rawCell1443) (by decide +kernel) p188 (directPush (x:=rawCell1444) (by decide +kernel) q1255 (directPush (x:=rawCell1445) (by decide +kernel) q1256 (directPush (x:=rawCell1446) (by decide +kernel) q1257 (directPush (x:=rawCell1447) (by decide +kernel) q1258 (directPush (x:=rawCell1448) (by decide +kernel) q1259 (directPush (x:=rawCell1449) (by decide +kernel) q1260 (directPush (x:=rawCell1450) (by decide +kernel) q1261 (directPush (x:=rawCell1451) (by decide +kernel) q1262 (directPush (x:=rawCell1452) (by decide +kernel) q1263 (directPush (x:=rawCell1453) (by decide +kernel) q1264 (directPush (x:=rawCell1454) (by decide +kernel) q1265 (directPush (x:=rawCell1455) (by decide +kernel) q1266 (directPush (x:=rawCell1456) (by decide +kernel) q1267 (directPush (x:=rawCell1457) (by decide +kernel) q1268 (directPush (x:=rawCell1458) (by decide +kernel) q1269 (directPush (x:=rawCell1459) (by decide +kernel) q1270 (directPush (x:=rawCell1460) (by decide +kernel) q1271 (directPush (x:=rawCell1461) (by decide +kernel) q1272 (directPush (x:=rawCell1462) (by decide +kernel) q1273 (directPush (x:=rawCell1463) (by decide +kernel) q1274 (directPush (x:=rawCell1464) (by decide +kernel) q1275 (directPush (x:=rawCell1465) (by decide +kernel) q1276 (directPush (x:=rawCell1466) (by decide +kernel) q1277 (directPush (x:=rawCell1467) (by decide +kernel) q1278 (directPush (x:=rawCell1468) (by decide +kernel) q1279 (directPush (x:=rawCell1469) (by decide +kernel) q1280 (directPush (x:=rawCell1470) (by decide +kernel) q1281 (directPush (x:=rawCell1471) (by decide +kernel) q1282 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q1283 : Good s t1283 := shift hs t1283 68719511552 0x1a400074e50003002e220057d7000e002a2000583a0019002a3100585e001300445e0031a5001a0044b4003202001a0044c90032040015004395003333001a003ee70032ea00010044480033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1284 : Good s t1284 := shift hs t1284 68719510528 0x116e0074e500020015620057e4001c001a350057d70004001a400057fa001b0016b000583a001600165a00585e000d001b9800349f0015002aaf00323f000a0024860031ac000a002ba500319200150029770031a600180025750031db000500263f0031f90002002e070032900013002e220031f400090029f20032020018002a0f0032040011002e2b0032a90014002a2000321e0002002a31003248000c0029ec00333300060026bb0032ea000b002a410033b6000b0042c80016ab000700445e0016fc0018003e0d001a5b001b0039fb0015e20013003e4c001a8900140044b400139a00180044c900139700110043a40017b8000e003f000013d1000b00441b0017f6000b0043950017f4001c003ee70013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1285 : Good s t1285 := Bundle.recover ready fiveMask_ok wiredM10R21S0 10 (by decide) t1285 q541 (by decide +kernel) (by decide +kernel)
lemma q1286 : Good s t1286 := shift hs t1286 68719542273 0x1b850074e50003002d3c0057d7000e002a1500583a0019002d6300585e0013003e3e0031a5001a00441c003202001a00496200320400150043c8003333001a00443b0032ea00010049ab0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1287 : Good s t1287 := shift hs t1287 68719542304 0x1a840074e50003002d2b0057d7000e002d0700583a0019002a1500585e0013003e180031a5001a004938003202001a00441c00320400150048e9003333001a0043c80032ea000100443b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1288 : Good s t1288 := shift hs t1288 68719542272 0x15c60074e50008001f520057d70005001a350057fa001c001a8400583a0009001b8500585e0012002d8300323f0015002b86003192000a003008003290000f002e070031f40018002d2b003202000d002d3c003204001a002e220032a900070029f200321e0005002a0f0032480002002d070033330016002a150032ea000d002d630033b6000d0048570016ab0018003e180012d80017003e3e00130d000f0049380017b8000900441c0013d100130049620017f600130043a40017f4001b003f000013bb001300441b00182600140048e900235e00050043c8001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1289 : Good s t1289 := shift hs t1289 68719542272 0x190800587b0010001f520057d7000a001a350057fa0018001a8400583a0017001b8500585e000a00201b00349f0007002d8300323f001200296d0031ac001d002e640031a80003002b8600319200120028680031cd00090029110031ba0012002ca30031a600180029770031a5000d0029a00031db00190029580031f90002003008003290001e002e070031f4000f002d2b0032020016002d3c0032040010002e220032a900030029f200321e000d002a0f0032480018002d070033330008002a150032ea000d002d630033b6001d0048570016ab000600433c00127c00030043320012fc0006003e180012d80012003e3e00130d0017004328001a5b0009003e4a0015e2001b004344001a89000200441c0013d100020049620017f6000b0043a40017f40001003f000013bb000300441b001826000b0048e900235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1290 : Good s t1290 := shift hs t1290 68719543296 0x1a350074e50003002e070057d7000e0029f200583a0019002a0f00585e001300444c0031a5001a004499003202001a00449a00320400150043a4003333001a003f000032ea000100441b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1291 : Good s t1291 := shift hs t1291 68719542272 0x15c60074e500020019c60057e4001c001f520057d70004001a350057fa001b001a8400583a0016001b8500585e000d00201b00349f0015002d8300323f000a00296d0031ac000a002b860031920015002ca30031a600180029a00031db00050029580031f900020030080032900013002e070031f40009002d2b0032020018002d3c0032040011002e220032a900140029f200321e0002002a0f003248000c002d070033330006002a150032ea000b002d630033b6000b0048570016ab000700444c0016fc0018004328001a5b001b003e4a0015e20013004344001a89001400449900139a001800449a00139700110049380017b8000e00441c0013d1000b0049620017f6000b0043a40017f4001c003f000013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1292 : Good s t1292 := Bundle.recover ready fiveMask_ok wiredM10R21S0 15 (by decide) t1292 q548 (by decide +kernel) (by decide +kernel)
lemma q1293 : Good s t1293 := Bundle.recover ready fiveMask_ok wiredM10R21S0 20 (by decide) t1293 q549 (by decide +kernel) (by decide +kernel)
lemma q1294 : Good s t1294 := shift hs t1294 68719575040 0x1f520074e500030030080057d7000e002d2b00583a0019002d3c00585e00130044410031a5001a004a5f003202001a004a170032040015004938003333001a00441c0032ea00010049620033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1295 : Good s t1295 := Bundle.recover ready fiveMask_ok wiredM10R21S0 25 (by decide) t1295 q552 (by decide +kernel) (by decide +kernel)
lemma q1296 : Good s t1296 := Bundle.recover ready fiveMask_ok wiredM10R21S0 30 (by decide) t1296 q553 (by decide +kernel) (by decide +kernel)
lemma q1297 : Good s t1297 := shift hs t1297 68720525345 0x161d0074e500030025db0057d7000e0029b900583a0019002a0600585e0013003e860031a5001a003e7f003202001a003e8b00320400150043db003333001a0043f80032ea00010043df0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1298 : Good s t1298 := shift hs t1298 68720525376 0x1a4a0074e500030028e00057d7000e002c9200583a00190029b900585e00130042bf0031a5001a0042c7003202001a003e7f00320400150048ce003333001a0043db0032ea00010043f80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1299 : Good s t1299 := shift hs t1299 68720525344 0x11d20074e500080015af0057d700050015c50057fa001c001a4a00583a000900161d00585e0012002c6400323f0015002470003192000a0029a0003290000f0025750031f400180028e0003202000d0025db003204001a0029450032a9000700293d00321e000500260e0032480002002c9200333300160029b90032ea000d002a060033b6000d0042d40016ab00180042bf0012d80017003e8600130d000f0042c70017b80009003e7f0013d10013003e8b0017f600130043210017f4001b003e440013bb0013003e8400182600140048ce00235e00050043db001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1300 : Good s t1300 := shift hs t1300 68720525344 0x14e100587b00100015af0057d7000a0015c50057fa0018001a4a00583a001700161d00585e000a001fc500349f0007002c6400323f00120028190031ac001d00246c0031a8000300247000319200120028050031cd00090024ad0031ba001200292c0031a600180029280031a5000d002c9c0031db00190029d90031f900020029a0003290001e0025750031f4000f0028e000320200160025db00320400100029450032a9000300293d00321e000d00260e0032480018002c9200333300080029b90032ea000d002a060033b6001d0042d40016ab00060042fa00127c0003003e4e0012fc00060042bf0012d80012003e8600130d0017004898001a5b000900437f0015e2001b0043af001a890002003e7f0013d10002003e8b0017f6000b0043210017f40001003e440013bb0003003e84001826000b0048ce00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1301 : Good s t1301 := shift hs t1301 68720526337 0x15cb0074e5000300263f0057d7000e00260e00583a001900299100585e001300432e0031a5001a0039fb003202001a003e4c0032040015003e44003333001a003e840032ea00010043300033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1302 : Good s t1302 := shift hs t1302 68720526368 0x15c50074e500030025750057d7000e00293d00583a001900260e00585e00130042e20031a5001a003e0d003202001a0039fb0032040015004321003333001a003e440032ea0001003e840033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1303 : Good s t1303 := shift hs t1303 68720526336 0x11550074e500080015620057d700050019960057fa001c0015c500583a00090015cb00585e00120028fd00323f0015002833003192000a002977003290000f0029a20031f40018002575003202000d00263f003204001a002ca70032a9000700294500321e0005002a05003248000200293d003333001600260e0032ea000d0029910033b6000d0042c40016ab00180042e20012d8001700432e00130d000f003e0d0017b800090039fb0013d10013003e4c0017f600130042f90017f4001b003ebe0013bb0013004348001826001400432100235e0005003e44001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1304 : Good s t1304 := shift hs t1304 68720526336 0x145200587b00100015620057d7000a0019960057fa00180015c500583a00170015cb00585e000a001afe00349f00070028fd00323f001200283a0031ac001d0024860031a8000300283300319200120024700031cd000900251d0031ba00120029610031a60018002cb50031a5000d0029280031db00190029e40031f90002002977003290001e0029a20031f4000f002575003202001600263f0032040010002ca70032a9000300294500321e000d002a05003248001800293d003333000800260e0032ea000d0029910033b6001d0042c40016ab0006003e0300127c0003003e690012fc00060042e20012d8001200432e00130d00170042bf001a5b0009003e860015e2001b00433d001a8900020039fb0013d10002003e4c0017f6000b0042f90017f40001003ebe0013bb0003004348001826000b00432100235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1305 : Good s t1305 := shift hs t1305 68720527360 0x19960074e500030029a20057d7000e00294500583a0019002a0500585e001300484c0031a5001a003e27003202001a003e3200320400150042f9003333001a003ebe0032ea00010043480033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1306 : Good s t1306 := shift hs t1306 68720526336 0x11550074e50002001a560057e4001c0015620057d700040019960057fa001b0015c500583a00160015cb00585e000d001afe00349f00150028fd00323f000a00283a0031ac000a00283300319200150029610031a600180029280031db00050029e40031f9000200297700329000130029a20031f40009002575003202001800263f0032040011002ca70032a9001400294500321e0002002a05003248000c00293d003333000600260e0032ea000b0029910033b6000b0042c40016ab000700484c0016fc00180042bf001a5b001b003e860015e2001300433d001a890014003e2700139a0018003e320013970011003e0d0017b8000e0039fb0013d1000b003e4c0017f6000b0042f90017f4001c003ebe0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1307 : Good s t1307 := Bundle.recover ready fiveMask_ok wiredM10R21S0 35 (by decide) t1307 q566 (by decide +kernel) (by decide +kernel)
lemma q1308 : Good s t1308 := Bundle.recover ready fiveMask_ok wiredM10R21S0 40 (by decide) t1308 q567 (by decide +kernel) (by decide +kernel)
lemma q1309 : Good s t1309 := shift hs t1309 68720558081 0x15fd0074e500030029580057d7000e0025db00583a001900296900585e0013003e690031a5001a003e4a003202001a0043440032040015003e7f003333001a003e8b0032ea00010042c20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1310 : Good s t1310 := shift hs t1310 68720558112 0x15af0074e500030029a00057d7000e0028e000583a00190025db00585e0013003e030031a5001a004328003202001a003e4a00320400150042c7003333001a003e7f0032ea0001003e8b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1311 : Good s t1311 := shift hs t1311 68720558080 0x11400074e500080019c60057d700050015620057fa001c0015af00583a00090015fd00585e0012002a3500323f0015002486003192000a002ca3003290000f0029770031f400180029a0003202000d002958003204001a0029a20032a9000700257500321e000500263f00324800020028e000333300160025db0032ea000d0029690033b6000d0047e30016ab0018003e030012d80017003e6900130d000f0043280017b80009003e4a0013d100130043440017f60013003e0d0017f4001b0039fb0013bb0013003e4c00182600140042c700235e0005003e7f001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1312 : Good s t1312 := shift hs t1312 68720558080 0x148f00587b00100019c60057d7000a0015620057fa00180015af00583a00170015fd00585e000a001b3c00349f0007002a3500323f001200280d0031ac001d00296d0031a80003002486003192001200246c0031cd00090024d70031ba0012002c820031a600180029610031a5000d00292c0031db00190029a50031f90002002ca3003290001e0029770031f4000f0029a0003202001600295800320400100029a20032a9000300257500321e000d00263f00324800180028e000333300080025db0032ea000d0029690033b6001d0047e30016ab00060042cc00127c00030042f30012fc0006003e030012d80012003e6900130d00170042fa001a5b0009003e4e0015e2001b0042b6001a890002003e4a0013d100020043440017f6000b003e0d0017f400010039fb0013bb0003003e4c001826000b0042c700235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1313 : Good s t1313 := shift hs t1313 68720559104 0x15620074e500030029770057d7000e00257500583a001900263f00585e00130043180031a5001a003e18003202001a003e3e0032040015003e0d003333001a0039fb0032ea0001003e4c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1314 : Good s t1314 := shift hs t1314 68720558080 0x11400074e500020019de0057e4001c0019c60057d700040015620057fa001b0015af00583a00160015fd00585e000d001b3c00349f0015002a3500323f000a00280d0031ac000a0024860031920015002c820031a6001800292c0031db00050029a50031f90002002ca300329000130029770031f400090029a0003202001800295800320400110029a20032a9001400257500321e000200263f003248000c0028e000333300060025db0032ea000b0029690033b6000b0047e30016ab00070043180016fc00180042fa001a5b001b003e4e0015e200130042b6001a890014003e1800139a0018003e3e00139700110043280017b8000e003e4a0013d1000b0043440017f6000b003e0d0017f4001c0039fb0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1315 : Good s t1315 := Bundle.recover ready fiveMask_ok wiredM10R21S0 45 (by decide) t1315 q575 (by decide +kernel) (by decide +kernel)
lemma q1316 : Good s t1316 := shift hs t1316 68720590848 0x19c60074e50003002ca30057d7000e0029a000583a001900295800585e00130042c80031a5001a00433c003202001a0043320032040015004328003333001a003e4a0032ea00010043440033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1317 : Good s t1317 := Bundle.recover ready fiveMask_ok wiredM10R21S0 50 (by decide) t1317 q577 (by decide +kernel) (by decide +kernel)
lemma q1318 : Good s t1318 := Bundle.recover ready fiveMask_ok wiredM10R21S0 55 (by decide) t1318 q578 (by decide +kernel) (by decide +kernel)
lemma q1319 : Good s t1319 := Bundle.recover ready fiveMask_ok wiredM10R21S1 0 (by decide) t1319 q579 (by decide +kernel) (by decide +kernel)
lemma q1320 : Good s t1320 := Bundle.recover ready fiveMask_ok wiredM10R21S1 5 (by decide) t1320 q580 (by decide +kernel) (by decide +kernel)
lemma q1321 : Good s t1321 := shift hs t1321 68721573889 0x1ad60074e500030029a50057d7000e0029d900583a0019002cbf00585e001300434f0031a5001a003e4e003202001a0042b6003204001500437f003333001a0043af0032ea00010048c50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1322 : Good s t1322 := shift hs t1322 68721573920 0x1ae70074e5000300292c0057d7000e002c9c00583a00190029d900585e00130042d00031a5001a0042fa003202001a003e4e0032040015004898003333001a00437f0032ea00010043af0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1323 : Good s t1323 := shift hs t1323 68721573888 0x15f10074e500080019de0057d70005001a560057fa001c001ae700583a0009001ad600585e0012002c8f00323f001500283a003192000a002c82003290000f0029610031f4001800292c003202000d0029a5003204001a002cb50032a9000700292800321e00050029e40032480002002c9c00333300160029d90032ea000d002cbf0033b6000d0049b00016ab00180042d00012d8001700434f00130d000f0042fa0017b80009003e4e0013d100130042b60017f600130042bf0017f4001b003e860013bb001300433d001826001400489800235e000500437f001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1324 : Good s t1324 := shift hs t1324 68721573888 0x192200587b00100019de0057d7000a001a560057fa0018001ae700583a0017001ad600585e000a001fe200349f0007002c8f00323f0012002bba0031ac001d00280d0031a8000300283a00319200120028190031cd000900286d0031ba0012002cc60031a60018002cd00031a5000d002ca50031db0019002d080031f90002002c82003290001e0029610031f4000f00292c00320200160029a50032040010002cb50032a9000300292800321e000d0029e40032480018002c9c00333300080029d90032ea000d002cbf0033b6001d0049b00016ab00060042d400127c00030043330012fc00060042d00012d8001200434f00130d0017004868001a5b000900437c0015e2001b004877001a890002003e4e0013d100020042b60017f6000b0042bf0017f40001003e860013bb000300433d001826000b00489800235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1325 : Good s t1325 := shift hs t1325 68721574912 0x1a560074e500030029610057d7000e00292800583a00190029e400585e00130048910031a5001a003e03003202001a003e6900320400150042bf003333001a003e860032ea000100433d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1326 : Good s t1326 := shift hs t1326 68721573888 0x15f10074e50002001f530057e4001c0019de0057d70004001a560057fa001b001ae700583a0016001ad600585e000d001fe200349f0015002c8f00323f000a002bba0031ac000a00283a0031920015002cc60031a60018002ca50031db0005002d080031f90002002c8200329000130029610031f4000900292c00320200180029a50032040011002cb50032a9001400292800321e00020029e4003248000c002c9c00333300060029d90032ea000b002cbf0033b6000b0049b00016ab00070048910016fc0018004868001a5b001b00437c0015e20013004877001a890014003e0300139a0018003e6900139700110042fa0017b8000e003e4e0013d1000b0042b60017f6000b0042bf0017f4001c003e860013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1327 : Good s t1327 := Bundle.recover ready fiveMask_ok wiredM10R21S1 10 (by decide) t1327 q587 (by decide +kernel) (by decide +kernel)
lemma q1328 : Good s t1328 := Bundle.recover ready fiveMask_ok wiredM10R21S1 15 (by decide) t1328 q588 (by decide +kernel) (by decide +kernel)
lemma q1329 : Good s t1329 := Bundle.recover ready fiveMask_ok wiredM10R21S1 20 (by decide) t1329 q589 (by decide +kernel) (by decide +kernel)
lemma q1330 : Good s t1330 := shift hs t1330 68721606656 0x19de0074e50003002c820057d7000e00292c00583a00190029a500585e00130042c40031a5001a0042cc003202001a0042f300320400150042fa003333001a003e4e0032ea00010042b60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1331 : Good s t1331 := Bundle.recover ready fiveMask_ok wiredM10R21S1 25 (by decide) t1331 q596 (by decide +kernel) (by decide +kernel)
lemma q1332 : Good s t1332 := Bundle.recover ready fiveMask_ok wiredM10R21S1 30 (by decide) t1332 q591 (by decide +kernel) (by decide +kernel)
lemma q1333 : Good s t1333 := Bundle.recover ready fiveMask_ok wiredM10R21S1 35 (by decide) t1333 q592 (by decide +kernel) (by decide +kernel)
lemma q1334 : Good s t1334 := Bundle.recover ready fiveMask_ok wiredM10R21S1 40 (by decide) t1334 q593 (by decide +kernel) (by decide +kernel)
lemma q1335 : Good s t1335 := Bundle.recover ready fiveMask_ok wiredM10R21S1 45 (by decide) t1335 q594 (by decide +kernel) (by decide +kernel)
lemma q1336 : Good s t1336 := Bundle.recover ready fiveMask_ok wiredM10R21S1 50 (by decide) t1336 p99 (by decide +kernel) (by decide +kernel)
lemma q1337 : Good s t1337 := shift hs t1337 68722622464 0x1f530074e50003002cc60057d7000e002ca500583a0019002d0800585e0013004a190031a5001a0042d4003202001a0043330032040015004868003333001a00437c0032ea00010048770033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1338 : Good s t1338 := Bundle.recover ready fiveMask_ok wiredM10R21S1 55 (by decide) t1338 p100 (by decide +kernel) (by decide +kernel)
lemma q1339 : Good s t1339 := Bundle.recover ready fiveMask_ok wiredM10R21S2 0 (by decide) t1339 p101 (by decide +kernel) (by decide +kernel)
lemma q1340 : Good s t1340 := Bundle.recover ready fiveMask_ok wiredM10R21S2 5 (by decide) t1340 p102 (by decide +kernel) (by decide +kernel)
lemma q1341 : Good s t1341 := Bundle.recover ready fiveMask_ok wiredM10R21S2 10 (by decide) t1341 p103 (by decide +kernel) (by decide +kernel)
lemma q1342 : Good s t1342 := Bundle.recover ready fiveMask_ok wiredM10R21S2 15 (by decide) t1342 p106 (by decide +kernel) (by decide +kernel)
lemma q1343 : Good s t1343 := Bundle.recover ready fiveMask_ok wiredM10R21S2 20 (by decide) t1343 p107 (by decide +kernel) (by decide +kernel)
lemma q1344 : Good s t1344 := Bundle.recover ready fiveMask_ok wiredM10R21S2 25 (by decide) t1344 p109 (by decide +kernel) (by decide +kernel)
lemma q1345 : Good s t1345 := shift hs t1345 1133871368193 0xf2b0074e50003001bfc0057d7000e001c3600583a00190020ca00585e00130035720031a5001a0032f3003202001a0035bd00320400150035c2003333001a0035a50032ea00010038870033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p189 : Good s v189 := Short.verify (d:=stride) hs stream_ok v189 [(0x2cdafec847365f7e5455966d15a40000000000000000000000000000000000000000000000000000,group7), (0x34000000000000000000029794ca3cd1e2b8201a235e8a1edcdc9dce5ece6661d233bd3de7c1085,group8), (0xa5e01ec2b91ee612e371a9858e9c8772b476f6847cd78bcc12ed4030000000000000000000000000,group13), (0xbc05df00621a282f1efc91886aef2e116445500f265e0c0fc6084c68c9e9d8b7a31911334a626d15,group14), (0x8c47d39d6386c263524ed80aa925a43f818c38f6303c1d1f2c6bd20d00140540004000000c000000,group15), (0x6af501af406745a036c38383372620b4bea9261a03d3536fcf303d03576429f2ecd5bb2d6901a0e,group16), (0x9656551388abe030d95445693be501db1e459daaf4e4af0c59078000000071c08e02eb209d928085,group17), (0x4000388e00000001861d966e8c8bd6e724f2d856f7740b0ad93b6e1600e8025,group18), (0x6b454a57b744e0b637787884a09e5e152aa000000000000000000000000000000000000000000000,group22)] (Packet.join (Packet.join (Packet.add 19 q1283 (Packet.add 27 q1284 (Packet.add 12 q1285 (Packet.add 5 q1286 (Packet.add 11 q1287 (Packet.add 19 q1288 (Packet.add 4 q1289 (Packet.add 3 q1290 (Packet.add 12 q1291 (Packet.add 14 q1292 (Packet.add 3 q1293 (Packet.add 1 q1294 (Packet.add 27 q1295 (Packet.add 24 q1296 (Packet.add 29 q1297 (Packet.add 18 q1298 (partial_zero s))))))))))))))))) (Packet.add 20 q1299 (Packet.add 3 q1300 (Packet.add 18 q1301 (Packet.add 12 q1302 (Packet.add 11 q1303 (Packet.add 25 q1304 (Packet.add 2 q1305 (Packet.add 12 q1306 (Packet.add 8 q1307 (Packet.add 21 q1308 (Packet.add 16 q1309 (Packet.add 20 q1310 (Packet.add 25 q1311 (Packet.add 11 q1312 (Packet.add 4 q1313 (Packet.add 16 q1314 (partial_zero s)))))))))))))))))) (Packet.join (Packet.add 17 q1315 (Packet.add 24 q1316 (Packet.add 22 q1317 (Packet.add 18 q1318 (Packet.add 2 q1319 (Packet.add 23 q1320 (Packet.add 28 q1321 (Packet.add 14 q1322 (Packet.add 19 q1323 (Packet.add 16 q1324 (Packet.add 10 q1325 (Packet.add 8 q1326 (Packet.add 8 q1327 (Packet.add 18 q1328 (Packet.add 28 q1329 (Packet.add 22 q1330 (partial_zero s))))))))))))))))) (Packet.add 12 q1331 (Packet.add 5 q1332 (Packet.add 3 q1333 (Packet.add 18 q1334 (Packet.add 22 q1335 (Packet.add 23 q1336 (Packet.add 6 q1337 (Packet.add 23 q1338 (Packet.add 18 q1339 (Packet.add 25 q1340 (Packet.add 16 q1341 (Packet.add 14 q1342 (Packet.add 30 q1343 (Packet.add 23 q1344 (Packet.add 18 q1345 (partial_zero s)))))))))))))))))) (by decide +kernel)
def cells23 : List ℕ := [rawCell1472, rawCell1473, rawCell1474, rawCell1475, rawCell1476, rawCell1477, rawCell1478, rawCell1479, rawCell1480, rawCell1481, rawCell1482, rawCell1483, rawCell1484, rawCell1485, rawCell1486, rawCell1487, rawCell1488, rawCell1489, rawCell1490, rawCell1491, rawCell1492, rawCell1493, rawCell1494, rawCell1495, rawCell1496, rawCell1497, rawCell1498, rawCell1499, rawCell1500, rawCell1501, rawCell1502, rawCell1503, rawCell1504, rawCell1505, rawCell1506, rawCell1507, rawCell1508, rawCell1509, rawCell1510, rawCell1511, rawCell1512, rawCell1513, rawCell1514, rawCell1515, rawCell1516, rawCell1517, rawCell1518, rawCell1519, rawCell1520, rawCell1521, rawCell1522, rawCell1523, rawCell1524, rawCell1525, rawCell1526, rawCell1527, rawCell1528, rawCell1529, rawCell1530, rawCell1531, rawCell1532, rawCell1533, rawCell1534, rawCell1535]
def group23 : Short.Bucket s stream stride := ⟨cells23,by decide +kernel,directPush (x:=rawCell1472) (by decide +kernel) q1283 (directPush (x:=rawCell1473) (by decide +kernel) q1284 (directPush (x:=rawCell1474) (by decide +kernel) q1285 (directPush (x:=rawCell1475) (by decide +kernel) q1286 (directPush (x:=rawCell1476) (by decide +kernel) q1287 (directPush (x:=rawCell1477) (by decide +kernel) q1288 (directPush (x:=rawCell1478) (by decide +kernel) q1289 (directPush (x:=rawCell1479) (by decide +kernel) q1290 (directPush (x:=rawCell1480) (by decide +kernel) q1291 (directPush (x:=rawCell1481) (by decide +kernel) q1292 (directPush (x:=rawCell1482) (by decide +kernel) q1293 (directPush (x:=rawCell1483) (by decide +kernel) q1294 (directPush (x:=rawCell1484) (by decide +kernel) q1295 (directPush (x:=rawCell1485) (by decide +kernel) q1296 (directPush (x:=rawCell1486) (by decide +kernel) q1297 (directPush (x:=rawCell1487) (by decide +kernel) q1298 (directPush (x:=rawCell1488) (by decide +kernel) q1299 (directPush (x:=rawCell1489) (by decide +kernel) q1300 (directPush (x:=rawCell1490) (by decide +kernel) q1301 (directPush (x:=rawCell1491) (by decide +kernel) q1302 (directPush (x:=rawCell1492) (by decide +kernel) q1303 (directPush (x:=rawCell1493) (by decide +kernel) q1304 (directPush (x:=rawCell1494) (by decide +kernel) q1305 (directPush (x:=rawCell1495) (by decide +kernel) q1306 (directPush (x:=rawCell1496) (by decide +kernel) q1307 (directPush (x:=rawCell1497) (by decide +kernel) q1308 (directPush (x:=rawCell1498) (by decide +kernel) q1309 (directPush (x:=rawCell1499) (by decide +kernel) q1310 (directPush (x:=rawCell1500) (by decide +kernel) q1311 (directPush (x:=rawCell1501) (by decide +kernel) q1312 (directPush (x:=rawCell1502) (by decide +kernel) q1313 (directPush (x:=rawCell1503) (by decide +kernel) q1314 (directPush (x:=rawCell1504) (by decide +kernel) q1315 (directPush (x:=rawCell1505) (by decide +kernel) q1316 (directPush (x:=rawCell1506) (by decide +kernel) q1317 (directPush (x:=rawCell1507) (by decide +kernel) q1318 (directPush (x:=rawCell1508) (by decide +kernel) q1319 (directPush (x:=rawCell1509) (by decide +kernel) q1320 (directPush (x:=rawCell1510) (by decide +kernel) q1321 (directPush (x:=rawCell1511) (by decide +kernel) q1322 (directPush (x:=rawCell1512) (by decide +kernel) q1323 (directPush (x:=rawCell1513) (by decide +kernel) q1324 (directPush (x:=rawCell1514) (by decide +kernel) q1325 (directPush (x:=rawCell1515) (by decide +kernel) q1326 (directPush (x:=rawCell1516) (by decide +kernel) q1327 (directPush (x:=rawCell1517) (by decide +kernel) q1328 (directPush (x:=rawCell1518) (by decide +kernel) q1329 (directPush (x:=rawCell1519) (by decide +kernel) q1330 (directPush (x:=rawCell1520) (by decide +kernel) q1331 (directPush (x:=rawCell1521) (by decide +kernel) q1332 (directPush (x:=rawCell1522) (by decide +kernel) q1333 (directPush (x:=rawCell1523) (by decide +kernel) q1334 (directPush (x:=rawCell1524) (by decide +kernel) q1335 (directPush (x:=rawCell1525) (by decide +kernel) q1336 (directPush (x:=rawCell1526) (by decide +kernel) q1337 (directPush (x:=rawCell1527) (by decide +kernel) q1338 (directPush (x:=rawCell1528) (by decide +kernel) q1339 (directPush (x:=rawCell1529) (by decide +kernel) q1340 (directPush (x:=rawCell1530) (by decide +kernel) q1341 (directPush (x:=rawCell1531) (by decide +kernel) q1342 (directPush (x:=rawCell1532) (by decide +kernel) q1343 (directPush (x:=rawCell1533) (by decide +kernel) q1344 (directPush (x:=rawCell1534) (by decide +kernel) q1345 (directPush (x:=rawCell1535) (by decide +kernel) p189 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q1346 : Good s t1346 := Bundle.recover ready fiveMask_ok wiredM10R18S0 5 (by decide) t1346 p106 (by decide +kernel) (by decide +kernel)
lemma q1347 : Good s t1347 := Bundle.recover ready fiveMask_ok wiredM10R21S2 30 (by decide) t1347 p94 (by decide +kernel) (by decide +kernel)
lemma q1348 : Good s t1348 := Bundle.recover ready fiveMask_ok wiredM10R21S2 35 (by decide) t1348 p95 (by decide +kernel) (by decide +kernel)
lemma q1349 : Good s t1349 := Bundle.recover ready fiveMask_ok wiredM10R21S2 40 (by decide) t1349 p96 (by decide +kernel) (by decide +kernel)
lemma q1350 : Good s t1350 := Bundle.recover ready fiveMask_ok wiredM10R18S0 10 (by decide) t1350 p107 (by decide +kernel) (by decide +kernel)
lemma q1351 : Good s t1351 := Bundle.recover ready fiveMask_ok wiredM10R21S2 45 (by decide) t1351 q551 (by decide +kernel) (by decide +kernel)
lemma q1352 : Good s t1352 := Bundle.recover ready fiveMask_ok wiredM10R21S2 50 (by decide) t1352 q554 (by decide +kernel) (by decide +kernel)
lemma q1353 : Good s t1353 := shift hs t1353 68720525314 0x1a590074e500030029690057d7000e002a0600583a0019002c9300585e001300433d0031a5001a003e8b003202001a0042c200320400150043f8003333001a0043df0032ea00010048cd0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1354 : Good s t1354 := Bundle.recover ready fiveMask_ok wiredM10R21S2 55 (by decide) t1354 q574 (by decide +kernel) (by decide +kernel)
lemma q1355 : Good s t1355 := Bundle.recover ready fiveMask_ok wiredM10R21S3 0 (by decide) t1355 p104 (by decide +kernel) (by decide +kernel)
lemma p190 : Good s v190 := Short.verify (d:=stride) hs stream_ok v190 [(0x165d6b8958e4c5211b36e102619c0000000000000000000000000000000000000000000000000000,group7), (0xd8139a6e174f9d999802b1326d744b2e6b4823d4a6771d8ca95fa82e9cfe76c5e284c0eb09e15c7,group8), (0x20d06b82cd6a466648e0dc2fd20a68440d7262cf80088b20182381b0000000000000000000000000,group13), (0x9c1e1901a60fac966a30eb114562bdae906cba2710a96dc8459a37ba9379bfa69ab4adda2394bcb3,group14), (0xc3e728cad72d3d413a6058712ea04885d0fd935b257be704a2047807000d0600003000001a000000,group15), (0x28c50493601982c803dc00434c0ac235770892bf26175a0a6afbdd8f1b169cd3ca85979b0c359ef,group16), (0xf74d7956925c587bd967da939af999de9c4cafac9e5151f66b3a400001bd8280b781e5e2605880cf,group17), (0x2c000178800000001b40241d433b1800885c1d96e87864469ee0629f97c5311e,group18), (0xe41816eeef36d2d2213b51f6abf2d503c02000000000000000000000000000000000000000000000,group22), (0x2598832b34539c03c5cc4e25a4f16dca084d6db88a001e3223d474079277dec837624d216b32bce2,group23)] (Packet.add 2 q1346 (Packet.add 29 q1347 (Packet.add 14 q1348 (Packet.add 18 q1349 (Packet.add 20 q1350 (Packet.add 9 q1351 (Packet.add 2 q1352 (Packet.add 10 q1353 (Packet.add 3 q1354 (Packet.add 8 q1355 (partial_zero s))))))))))) (by decide +kernel)
lemma q1356 : Good s t1356 := Bundle.recover ready fiveMask_ok wiredM10R18S0 15 (by decide) t1356 p104 (by decide +kernel) (by decide +kernel)
lemma q1357 : Good s t1357 := Bundle.recover ready fiveMask_ok wiredM10R21S3 5 (by decide) t1357 p93 (by decide +kernel) (by decide +kernel)
lemma p191 : Good s v191 := Short.verify (d:=stride) hs stream_ok v191 [(0x83b156e807e098cb5f2d938c42500000000000000000000000000000000000000000000000000000,group7), (0xddc1e3e0b1c71c1af4bd902d953a291d90744cb7239de8dc4f6457120a9e61435ec2810a33eed827,group8), (0xca371295ddc89efe5b2bbf821c78315c3c7b9d59a290f2ec040c81e0000000000000000000000000,group13), (0xc0c96c02a7f6084c6059a2747b596e03904d2e2a1c6232cb6c374e9c6a631c200f369e2f3b770239,group14), (0x990d26e461429f90e13ddb1671f64c1cbdc5f958ef51cee8e9e3a606800505c00020000018000000,group15), (0x41e902b9604b47283d700352e5afbba2f07d16b297c35a80fb370cb3e7360e975f0e182e310cb02,group16), (0xba19baa0ba8c310010698ab4ae1f358cd4ef4b54a839d35042140000350e641de8368a92f8982ad,group17), (0x8000741600000000c83f3bd84c3d2cccf46c818831cbafd2f31e8c338b538f5,group18), (0x1c9a3ed1584dca740e84a32110f6694e005000000000000000000000000000000000000000000000,group22), (0xbb69dee4e6522a60bd463ee0bcdf2754a1d1832158cf692118c8f314fae3ca190f52bb3cc544a391,group23)] (Packet.add 18 q1356 (Packet.add 13 q1357 (Packet.add 24 q1346 (Packet.add 7 q1348 (Packet.add 23 q1350 (Packet.add 29 q1351 (Packet.add 4 q1352 (Packet.add 16 q1353 (Packet.add 11 q1354 (Packet.add 21 q1355 (Packet.add 5 p190 (partial_zero s)))))))))))) (by decide +kernel)
lemma q1358 : Good s t1358 := Bundle.recover ready fiveMask_ok wiredM10R18S0 20 (by decide) t1358 p103 (by decide +kernel) (by decide +kernel)
lemma q1359 : Good s t1359 := Bundle.recover ready fiveMask_ok wiredM10R21S3 10 (by decide) t1359 p89 (by decide +kernel) (by decide +kernel)
lemma q1360 : Good s t1360 := Bundle.recover ready fiveMask_ok wiredM10R21S3 15 (by decide) t1360 p92 (by decide +kernel) (by decide +kernel)
lemma p192 : Good s v192 := Short.verify (d:=stride) hs stream_ok v192 [(0x594473bf863648a0faad90dbc3540000000000000000000000000000000000000000000000000000,group7), (0xc840051667bf5867453d58402a880702cce7499ca3cdd7ba56d60376806c092113a18e064b94819e,group8), (0x4c00281207812000000000010006004d200001e,group9), (0x2b28bd831c42afecab1231271d38f1d1bc9745c4d2b6d1180ff64020000000000000000000000000,group13), (0x25fd01027dc5d38e0068e504be1f6bbc0cda078bc909d598a54193b4180a968b9ed780831725f0f4,group14), (0x3fbb952a93e1bd3d0c8d5b4ee158728ea0e3afb559f11093bbdb600a00110240000000002e000000,group15), (0x3ac03a3904a43603d59010d13026dc8ec9256824359005c221074151c29aee94e2d26776638c57,group16), (0xf6b93a6743af4f19ae1854d477e14943f778bad0382520a97a150000026865402182bdf40960822e,group17), (0x4400069a80000000018e512dbdfc95634ae1281d0c2278544028137f3c025b7a,group18), (0x443811dde469a88c99ea770786ecc256c1d000000000000000000000000000000000000000000000,group22), (0x6a0d175674274dca18525ddc7aca942b0782d06da907580a35b838e74eab24f3d758e930a2cdfbd,group23)] (Packet.add 19 q1358 (Packet.add 12 q1359 (Packet.add 6 q1360 (Packet.add 2 q1356 (Packet.add 9 q1346 (Packet.add 10 q1348 (Packet.add 2 q1349 (Packet.add 23 q1351 (Packet.add 20 q1352 (Packet.add 12 q1353 (Packet.add 7 q1354 (Packet.add 23 q1355 (Packet.add 1 p190 (Packet.add 9 p191 (partial_zero s))))))))))))))) (by decide +kernel)
lemma q1361 : Good s t1361 := Bundle.recover ready fiveMask_ok wiredM10R21S3 20 (by decide) t1361 p192 (by decide +kernel) (by decide +kernel)
lemma q1362 : Good s t1362 := shift hs t1362 35433480192 0x32ab0074e50003000e3e0057d7000e000e8100583a0019000e9300585e0013000d270031a5001a000d70003202001a000d7f00320400150010d9003333001a000df30032ea00010010cb0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1363 : Good s t1363 := shift hs t1363 35467034624 0xdf80074e50003000d200057d7000e000d5200583a0019000d6300585e0013000fb20031a5001a001028003202001a00105d003204001500141c003333001a0010750032ea00010013e60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1364 : Good s t1364 := shift hs t1364 35467034656 0xd520074e500030010280057d7000e00141c00583a001900107500585e0013001f060031a5001a002407003202001a001f9b0032040015002818003333001a0024830032ea000100245c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1365 : Good s t1365 := shift hs t1365 35467034657 0x10750074e50003001f9b0057d7000e00248300583a001900245c00585e00130036390031a5001a0039f1003202001a003a1b0032040015003e5a003333001a003e380032ea0001003e660033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1366 : Good s t1366 := shift hs t1366 35467034688 0x141c0074e500030024070057d7000e00281800583a001900248300585e00130039690031a5001a003dfb003202001a0039f100320400150042e1003333001a003e5a0032ea0001003e380033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1367 : Good s t1367 := shift hs t1367 34359738368 0x5adb0074e500080032050057d7000500320d0057fa001c00323f00583a000900326e00585e001200141500323f0015000ee0003192000a0012f0003290000f000f580031f40018000f99003202000d000fe5003204001a00130a0032a90007000fc300321e0005000fee003248000200145b003333001600111d0032ea000d0014bf0033b6000d0011780016ab0018000e920012d80017000f0500130d000f0012360017b80009000f390013d100130012760017f600130012680017f4001b000f3f0013bb001300129b001826001400178700235e00050013b1001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1368 : Good s t1368 := shift hs t1368 35433480192 0x32ab0074e50008000e3e0057d70005000e300057fa001c000e8100583a0009000e9300585e00120010bd00323f0015000d4b003192000a001021003290000f000d510031f40018000d70003202000d000d7f003204001a0010610032a90007000d8400321e0005000db200324800020010d90033330016000df30032ea000d0010cb0033b6000d00133f0016ab00180010030012d8001700100000130d000f0014630017b800090010f40013d100130014a20017f600130014320017f4001b00110c0013bb00130014ac001826001400191800235e00050014eb001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1369 : Good s t1369 := shift hs t1369 35467034624 0xdf80074e50008000d200057d70005000d4b0057fa001c000d5200583a0009000d6300585e001200153800323f00150016a4003192000a001380003290000f00100d0031f40018001028003202000d00105d003204001a0013820032a9000700100f00321e000500103b003248000200141c00333300160010750032ea000d0013e60033b6000d0023330016ab0018001f060012d80017001f5b00130d000f0024070017b80009001f9b0013d100130024560017f600130024410017f4001b0020430013bb0013002436001826001400281800235e0005002483001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1370 : Good s t1370 := shift hs t1370 35467034656 0xd520074e500080010280057d7000500100f0057fa001c00141c00583a000900107500585e001200293b00323f00150026f2003192000a002442003290000f00200e0031f40018002407003202000d001f9b003204001a0024a30032a9000700244100321e0005002043003248000200281800333300160024830032ea000d00245c0033b6000d0039390016ab00180039690012d8001700363900130d000f003dfb0017b800090039f10013d10013003a1b0017f60013003e0e0017f4001b003a2d0013bb0013003a2000182600140042e100235e0005003e5a001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1371 : Good s t1371 := shift hs t1371 34359738368 0x326f00587b00100032050057d7000a00320d0057fa001800323f00583a001700326e00585e000a000c7100349f000700141500323f0012000eef0031ac001d000ec30031a80003000ee00031920012000f130031cd0009000f480031ba0012000f3b0031a60018000fbb0031a5000d000fab0031db0019000fa10031f900020012f0003290001e000f580031f4000f000f990032020016000fe5003204001000130a0032a90003000fc300321e000d000fee003248001800145b003333000800111d0032ea000d0014bf0033b6001d0011780016ab0006000e6000127c0003000ebf0012fc0006000e920012d80012000f0500130d0017001252001a5b0009000f330015e2001b0011fa001a890002000f390013d100020012760017f6000b0012680017f40001000f3f0013bb000300129b001826000b00178700235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1372 : Good s t1372 := shift hs t1372 35433480192 0xdf800587b0010000e3e0057d7000a000e300057fa0018000e8100583a0017000e9300585e000a000b9400349f00070010bd00323f0012000d0c0031ac001d000d200031a80003000d4b0031920012000d520031cd0009000d630031ba0012000d1a0031a60018000d270031a5000d000d560031db0019000d600031f90002001021003290001e000d510031f4000f000d700032020016000d7f00320400100010610032a90003000d8400321e000d000db200324800180010d90033330008000df30032ea000d0010cb0033b6001d00133f0016ab0006000ffc00127c00030010520012fc00060010030012d8001200100000130d0017001426001a5b00090010270015e2001b0013db001a8900020010f40013d100020014a20017f6000b0014320017f4000100110c0013bb00030014ac001826000b00191800235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1373 : Good s t1373 := shift hs t1373 35467034624 0x124d00587b0010000d200057d7000a000d4b0057fa0018000d5200583a0017000d6300585e000a000c1d00349f000700153800323f00120016010031ac001d0017100031a800030016a400319200120016330031cd00090017890031ba0012000f930031a60018000fb20031a5000d000fad0031db0019000fed0031f90002001380003290001e00100d0031f4000f001028003202001600105d00320400100013820032a9000300100f00321e000d00103b003248001800141c00333300080010750032ea000d0013e60033b6001d0023330016ab0006001f0300127c0003001f5f0012fc0006001f060012d80012001f5b00130d001700239d001a5b0009001fa20015e2001b00235a001a890002001f9b0013d100020024560017f6000b0024410017f400010020430013bb0003002436001826000b00281800235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1374 : Good s t1374 := shift hs t1374 35467034656 0x163300587b00100010280057d7000a00100f0057fa001800141c00583a001700107500585e000a001a7400349f000700293b00323f00120026330031ac001d0026e50031a800030026f20031920012002a1f0031cd000900272b0031ba0012001f030031a60018001f060031a5000d00239d0031db0019001fa20031f90002002442003290001e00200e0031f4000f0024070032020016001f9b00320400100024a30032a9000300244100321e000d002043003248001800281800333300080024830032ea000d00245c0033b6001d0039390016ab000600397b00127c000300363f0012fc00060039690012d8001200363900130d0017003d68001a5b00090039b80015e2001b0039b3001a8900020039f10013d10002003a1b0017f6000b003e0e0017f40001003a2d0013bb0003003a20001826000b0042e100235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1375 : Good s t1375 := shift hs t1375 35467035648 0xd4b0074e5000300100d0057d7000e00100f00583a001900103b00585e00130023860031a5001a00200e003202001a001fea0032040015002441003333001a0020430032ea00010024360033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1376 : Good s t1376 := shift hs t1376 35467035649 0x103b0074e50003001fea0057d7000e00204300583a001900243600585e00130039bc0031a5001a00369c003202001a003a040032040015003a2d003333001a003a200032ea0001003ddf0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1377 : Good s t1377 := shift hs t1377 35467035680 0x100f0074e5000300200e0057d7000e00244100583a001900204300585e00130039830031a5001a0039ed003202001a00369c0032040015003e0e003333001a003a2d0032ea0001003a200033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1378 : Good s t1378 := shift hs t1378 35467035648 0xd4b0074e5000800100d0057d700050013820057fa001c00100f00583a000900103b00585e001200282500323f0015002bc4003192000a002625003290000f0025e10031f4001800200e003202000d001fea003204001a00297f0032a900070024a300321e000500248a003248000200244100333300160020430032ea000d0024360033b6000d0039530016ab00180039830012d800170039bc00130d000f0039ed0017b8000900369c0013d10013003a040017f60013003e520017f4001b003a5a0013bb0013003e340018260014003e0e00235e0005003a2d001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
