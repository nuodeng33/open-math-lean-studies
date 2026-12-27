module
public import FirstSliceBulk019M00010
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
def rawCell1572 : ℕ := by
  run_tac
    let w := short (thin 40 0x10d2a0a832aa2da5c2a1cb756f9541de51df0d0931821d8a540612dac9a4104bb6a12a322b06488365bcacce21425c343cafe83e9dcab52995091d4068828350a10c1efa08aac29a7a8874d69a3017b4303168c714d48f0dab9b83490406b66b2d0828da1205b4b8596828c2d0e0eda5c0ab41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1379 : ℕ := Short.expand stream stride rawCell1572
def rawCell1573 : ℕ := by
  run_tac
    let w := short (thin 10 0x22da51abfa0e44143285084e1e5ad24435a4e46ab0b2d69185a0c1db41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1380 : ℕ := Short.expand stream stride rawCell1573
def rawCell1574 : ℕ := by
  run_tac
    let w := short (thin 35 0x901509b635e36bea46dfd76e23ad9d03568d2cb59499548472a90525aa37cb84df94a9ab28a09259a464a94cd970a332c60fa5a27bca252295931f29994655cf9cab6ac94ed5f2e1e1a5da33cb372e9687a32e102e58bb54ae46d956f552ade725e239ca1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1381 : ℕ := Short.expand stream stride rawCell1574
def rawCell1575 : ℕ := by
  run_tac
    let w := short (thin 35 0xefba88c0a5e1b94a436497676b2d8f1e568644b55f19544812a89fe5a9274b828a94a52928955659942ca92a49705672c56565a15c4a22e6958c1b298c9e55affcab87394f2c12e256a5daadcb390f968b9f2e16c658ccbcae6289573ad2ae59a5e3204a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1382 : ℕ := Short.expand stream stride rawCell1575
def rawCell1576 : ℕ := by
  run_tac
    let w := short (thin 35 0x6592889025e12a4a427f97650d2d8a5e568a8cb5a6c9540d4528434aaa63cb84e194aa4328a2d259aa0ca955c970b232c62da5a2a1ca256f9592a12996a655c8d4ab2d140e648860ced0dd059532f84294ee56294ca89d2a0ea042967e882cf7d0e556141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1383 : ℕ := Short.expand stream stride rawCell1576
def rawCell1577 : ℕ := by
  run_tac
    let w := short (thin 35 0x4ff28939a5e2a0ca48b6976a872d95be568779557c3414c6082825b5ad1915896f28b38850970d09abfa09a772b14a65464750a220a024284187be81aab0a59ea20b35a68f0f2d60dc1ad8203533596a8910d61391a89fa34e0a3696816d2e165ae230b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1384 : ℕ := Short.expand stream stride rawCell1577
def rawCell1578 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 29)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1385 : ℕ := Short.expand stream stride rawCell1578
def rawCell1579 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1578)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1386 : ℕ := Short.expand stream stride rawCell1579
def rawCell1580 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 1579)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1387 : ℕ := Short.expand stream stride rawCell1580
def rawCell1581 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x4000000000000000000000000000000000000000000000,22), (0x12000600026153260d0000400007b0000600000000000000000700000,24)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v193 : ℕ := Short.expand stream stride rawCell1581
def rawCell1582 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 705)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1388 : ℕ := Short.expand stream stride rawCell1582
def rawCell1583 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 585)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1389 : ℕ := Short.expand stream stride rawCell1583
def rawCell1584 : ℕ := by
  run_tac
    let w := short (thin 10 0x189b51a6a4ae51f972a4d2ccfaa5d23a4ba4f596afed2e92e250c0dca1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1390 : ℕ := Short.expand stream stride rawCell1584
def rawCell1585 : ℕ := by
  run_tac
    let w := short (thin 10 0x149a51a7acae4b89730372cde8a5d4564ba1b82aa550568870a0b49941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1391 : ℕ := Short.expand stream stride rawCell1585
def rawCell1586 : ℕ := by
  run_tac
    let w := short (thin 10 0x206e518dc14e21c2b2d2654dd050d3e721a070d6a177ae830b509a4ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1392 : ℕ := Short.expand stream stride rawCell1586
def rawCell1587 : ℕ := by
  run_tac
    let w := short (thin 10 0x12e251c564ae2a82b243854ce610d3d821a7ce42a197ae82ef508616a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1393 : ℕ := Short.expand stream stride rawCell1587
def rawCell1588 : ℕ := by
  run_tac
    let w := short (thin 10 0x147e51a3a4ae7f69729712cddda5d0e595a8ac96ad74568aa0a090e141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1394 : ℕ := Short.expand stream stride rawCell1588
def rawCell1589 : ℕ := by
  run_tac
    let w := short (thin 10 0x1fda518e594e6ba2b255054dd890d04feba7b042a74dae832f5085dea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1395 : ℕ := Short.expand stream stride rawCell1589
def rawCell1590 : ℕ := by
  run_tac
    let w := short (thin 40 0xa539609a92a95c25c28fcb752695425329ca1a59442cbd9359472432ca57654caacb23c89707d52b51e25ca524a274297c8252bd1d25b27acb079a9468e12b50ce5c3fb4a84b895b0372f431ca33e24a378d94ceed2c9e8a5b8c614983797625050a2b2510dc14b1b228314728c81ca5b5d141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1396 : ℕ := Short.expand stream stride rawCell1590
def rawCell1591 : ℕ := by
  run_tac
    let w := short (thin 40 0x95d9608e92a91c25c3fb4b74b8954a2529e5425913495d30528656c549b64a49849527c4970eed2b4630acc1bca213c2bcfdd2bc72cab4564b01c428636453628e5c35d1482a829a438575d1d033bba0337c40cec4848e610b8316a97c5436f28809ec1013e720b080d42fe080dfc9059d36a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1397 : ℕ := Short.expand stream stride rawCell1591
def rawCell1592 : ℕ := by
  run_tac
    let w := short (thin 10 0x10ce51c17cae8a397240e54dd8d0d1e6a1a75642afe0869fc900831ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1398 : ℕ := Short.expand stream stride rawCell1592
def rawCell1593 : ℕ := by
  run_tac
    let w := short (thin 10 0x11c251bf74ae1b22b31472cdc950d3b921a3cd42a101ae9fc100bf9201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1399 : ℕ := Short.expand stream stride rawCell1593
def rawCell1594 : ℕ := by
  run_tac
    let w := short (thin 28 0x626d509a92955c25e28fca952696450d2d6486553a14af4129708e92b53d65d3cd4a747094a867289fda5b25c4ad81b95a18e561dda5bbd14af1cb2931592cc6e0a98d915b8a396640e551ae8a2954141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1400 : ℕ := Short.expand stream stride rawCell1594
def rawCell1595 : ℕ := by
  run_tac
    let w := short (thin 28 0x570950825295e6a5e2384a9433964a872d59d0a50b594f1632b0fdd2b60be5d3201471c428a4925086c8ab451cad20729adc4861c950bbb1a0f77241279a84dd590983a6bb8314260cfad020352bf8201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1401 : ℕ := Short.expand stream stride rawCell1595
def rawCell1596 : ℕ := by
  run_tac
    let w := short (thin 10 0x15c251a094ae4709728672cc1ecad3f74ba82f96a36456a28e50903941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1402 : ℕ := Short.expand stream stride rawCell1596
def rawCell1597 : ℕ := by
  run_tac
    let w := short (thin 10 0x1e6a518b194e1c42b249254ea9d0d3d721a7c742a0e9aea0c500833ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1403 : ℕ := Short.expand stream stride rawCell1597
def rawCell1598 : ℕ := by
  run_tac
    let w := short (thin 35 0xc4da892365e26a4a4570976a3f2d949a56894cb528695510b2aa4865a9e44b847894a949289d0a59a094a94749709eb2c5e6a5a2384a2433958fed2992e255c0dcab0c728e0f6560630adc1bcb31282a8fdd2e20be588e594e8ac95637052c6c8ae451ca1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1404 : ℕ := Short.expand stream stride rawCell1598
def rawCell1599 : ℕ := by
  run_tac
    let w := short (thin 35 0xae1288faa5e2094a479a9768e12d90ce56925cb55439544545299d0aab9fcb877694af452885aca98b19497ee97105f2c5900aa0e214224929836451a28e5590394b6e240f54e861d890d9cc213741428f5c861f1d08bb920e3cd416eac82c1d35e418a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1405 : ℕ := Short.expand stream stride rawCell1599
def rawCell1600 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1263)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1406 : ℕ := Short.expand stream stride rawCell1600
def rawCell1601 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x66687a3e585044940484c86d3bac0000000000000000000000000000000000000000000000000000,7), (0x2bc161c10d5cdb4f12a944397ecda6a820fede2871c5d9e62655dd714d811c1d38703eba7a9b67dd,8), (0x4400050007004000040000000001b00000062e000018,9), (0x36f131eae829190b8f0fda88a7d441974bbd63bae21d0c2c140f8040000000000000000000000000,13), (0x68c890068a99ea6b23db0ecccd6d09651964068d1b11044edaecd610a07b9960e89b31665dd6122,14), (0xdecac220d45b9de9dc4d2e7da3d5f82919a68450106aaedaae13f00380000380003000001e000000,15), (0x72a400e0500434b829dc031a1c43aa29fe98e0ae348a4845d6e8726d1edbcfdd5a336d5972cac8f,16), (0xca4c8881b6354ea702873f8883e565640139f79aaeeed02e8f89000000dd568002812835215401d9,17), (0x14000647000000000c77a704c8e74796bd3080088dea15b7a71b7e351d3de5ec,18), (0xc2465be9013322b9d2f979328589126d01a000000000000000000000000000000000000000000000,22), (0xe6625581914994d9a62be05bccf5a9a24432d9371aa89b4ef9e9f917a0c5b6e9ebc8dda1ac52bdc4,23), (0xe81603813078200b6000d900000000000000000000000000000000000085077c03352e1788de400b,24), (0x14,25)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v194 : ℕ := Short.expand stream stride rawCell1601
def rawCell1602 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1407 : ℕ := Short.expand stream stride rawCell1602
def rawCell1603 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x1000000000000000000000000000000000000000000000000000000000,24), (0x5c00,25)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v195 : ℕ := Short.expand stream stride rawCell1603
def rawCell1604 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 703)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1408 : ℕ := Short.expand stream stride rawCell1604
def rawCell1605 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 582)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1409 : ℕ := Short.expand stream stride rawCell1605
def rawCell1606 : ℕ := by
  run_tac
    let w := short (thin 28 0x51f9508e92951c25e3fb4a94b89652a12d4ad8a509e14f7ee9703965362b25d0e21471b228b147289ae8ab15414d21c29ae8e861d890b9cc20f09fd52f6084df39098406bb7f0426fe4850e9b52865ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1410 : ℕ := Short.expand stream stride rawCell1606
def rawCell1607 : ℕ := by
  run_tac
    let w := short (thin 40 0x9219608252a9e6a5c2384b743395449729d50e5911515d298286ce8548ad8a496b15273f9700f6535dda5cbd14a216b2bc2c653dfba5b417cb0640286388534924ac0d91488a395a40e575b8903177a032f240ce4a849d8d0bbb1209398436e82808f35013ab20b074d4306280c19f558406a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1411 : ℕ := Short.expand stream stride rawCell1607
def rawCell1608 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xade516f14b88eaba9b5be16c3a440000000000000000000000000000000000000000000000000000,7), (0xf08135cc236abdb100b790961a854b3394028e0fa34de04b30489feb02b584816576ef72d1df717b,8), (0x580090360d8260000000001a00340046800000b,9), (0xedd8e3468ff3e7259289622daa958e61fb95df494ea0a3c418de8040000000000000000000000000,13), (0xaa98fd82dc1d706a96f721a8399718299c1a2a074db3e31aa126f3bced3354970f3b4dcb9c84abcb,14), (0xdbef9c366d348af99f842e0f7554eaab6aad582f1af85b150e34ce01001a06c0007000000a000000,15), (0x130594c0616a40332483270be08a1d71813d21e21a6d82296f740cc236985608a41ef70c7b26e,16), (0x9f6d5c784a7695e369384af23c9c51568b56db3acec196316164800001b594c14d81ba94abb783d3,17), (0x34000318e00000002095935c1935b1cc4f1ee12869373058cf4eaebf3975f686,18), (0xb037880b10b33519f6ee1df6daea89a800c000000000000000000000000000000000000000000000,22), (0x42f57a2ad8617b381a6cae1847ceb56d825ea0aca692e85ab50962b480d3268f26124e871935ebbd,23), (0xb8040d0146c82c0e7000018000000000000000000000000000000000031a044007e03b7bfc4a6814,24), (0x9755500236,25)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v196 : ℕ := Short.expand stream stride rawCell1608
def rawCell1609 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1608)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1412 : ℕ := Short.expand stream stride rawCell1609
def rawCell1610 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x3800000018000,25)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v197 : ℕ := Short.expand stream stride rawCell1610
def rawCell1611 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 701)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1413 : ℕ := Short.expand stream stride rawCell1611
def rawCell1612 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 576)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1414 : ℕ := Short.expand stream stride rawCell1612
def rawCell1613 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x13bd93e0ce7ef2d99465b391ad800000000000000000000000000000000000000000000000000000,7), (0x1200a54500c62efd160c19c72018514e179dd562a0087be373cdcf94527238aac9af5e087a214e2b,8), (0xc0001400d8060480e0000000000500280040a000008,9), (0xeadd2a31ba5a2ce44411cd5545ae0e4ec903794259af71580e2ac080000000000000000000000000,13), (0x5a878283d456cac0ec462699857b923d65e005099b722eb1c1de76ee5fca5378554f88b30894e3c7,14), (0xa2e90ca275a6903c29b9a97ab3b776cb5c6de44f9b175f6747553a0b800f06400068000024000000,15), (0x587501a4d018c328302a0223873a60ad44ca38d91a48ef87de5a479a508d693db707d82f65d7467,16), (0x30c21108895ec08171714d1e774968254fbb32f05285c4534e08c00000dd8980e3806c4888ba827e,17), (0x280002577000000008b683d12066c98e69024ac61e9679824af571a20a7c63b7,18), (0x1de950971adfa0f0a00114faa3c24825817000000000000000000000000000000000000000000000,22), (0xbb072f01076ce766fa0d84c64471a3ae97aef6b898dc83c73279c8f6485e0a47039eb93e8fd01a5b,23), (0xc00c07813e200a0d080000000000000000000000000000000000000000c3027606c3de9267399409,24), (0x3e0010dd40900345,25)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v198 : ℕ := Short.expand stream stride rawCell1613
def rawCell1614 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1613)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1415 : ℕ := Short.expand stream stride rawCell1614
def rawCell1615 : ℕ := by
  run_tac
    let w := short (thin 10 0x95251c5a4ae55c972b232ce8c8ad1f021a3e742a74a86a810a09fa201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1416 : ℕ := Short.expand stream stride rawCell1615
def rawCell1616 : ℕ := by
  run_tac
    let w := short (thin 10 0x1646519f3a0ea042b27e884c0c5ad216b5a8386aa7f0d69089a0c09341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1417 : ℕ := Short.expand stream stride rawCell1616
def rawCell1617 : ℕ := by
  run_tac
    let w := short (thin 10 0x1572519f020e3a543340854c0bdad40635a42d6ab004d68fe1a0a11341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1418 : ℕ := Short.expand stream stride rawCell1617
def rawCell1618 : ℕ := by
  run_tac
    let w := short (thin 28 0x2549511692955065e2ae4a9591964f3285629505492a0f5c34307c0834f9d0d2bfa07a7728b4a6508e950b50214d3f441ae6ad600bdab818b4f80c69285ad4e0e1a99fa35b0a36a6816d52009a29fc341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1419 : ℕ := Short.expand stream stride rawCell1618
def rawCell1619 : ℕ := by
  run_tac
    let w := short (thin 40 0x1792a11692a95065c2ae4b759195421c51de6509316a1d0e2d4714a849a0d04b61a123854314645365b0acce414292543cb8683cf810b1f3a1057f4074ee53694cac1d2a08a0429a7e8875cd5a31db34338368c05ed480c5ab9c13490466b66e2d090b5a141c34b3f4682146d0d02da5c01341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1420 : ℕ := Short.expand stream stride rawCell1619
def rawCell1620 : ℕ := by
  run_tac
    let w := short (thin 10 0x150651ae1a0ea772b34a654d0c1ad23eb5a4ed6aa7e8d6828da0a05b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1421 : ℕ := Short.expand stream stride rawCell1620
def rawCell1621 : ℕ := by
  run_tac
    let w := short (thin 35 0x4a928931e5e45a4a4541976ab92d964656887155799414c5a82a2950a9c2a1896c28b39050a49509ae1a093e04307ce8455fd0a53b942a5329874a81a810a59fa20b73568e860d60e09ad8233533716a88fad613b5a8c0634e42d697070d2cfd1ae051b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1422 : ℕ := Short.expand stream stride rawCell1621
def rawCell1622 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 142)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1423 : ℕ := Short.expand stream stride rawCell1622
def rawCell1623 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1622)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1424 : ℕ := Short.expand stream stride rawCell1623
def rawCell1624 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 1623)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1425 : ℕ := Short.expand stream stride rawCell1624
def rawCell1625 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x1c00257bb9dc07800004000000000000,25)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v199 : ℕ := Short.expand stream stride rawCell1625
def rawCell1626 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 694)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1426 : ℕ := Short.expand stream stride rawCell1626
def rawCell1627 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 572)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1427 : ℕ := Short.expand stream stride rawCell1627
def rawCell1628 : ℕ := by
  run_tac
    let w := short (thin 10 0x13d6518ab94e8ac97237054cbc90d3cea1a059d6af60869f39008386a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1428 : ℕ := Short.expand stream stride rawCell1628
def rawCell1629 : ℕ := by
  run_tac
    let w := short (thin 10 0x11d25189e14e1cb2b31592ccbbd0d0276ba79d42a13fae9ec100be7201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1429 : ℕ := Short.expand stream stride rawCell1629
def rawCell1630 : ℕ := by
  run_tac
    let w := short (thin 28 0x4d4950e8529504a5e23a4a94f5964ab92d4a60a530514f16b2b027853455cad0b19477ee94b05f28872cab4564ad1b829b51c860bbd0b97920f04ed52f3a84c16759bb921b3cd426eac85027f52bd8201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1430 : ℕ := Short.expand stream stride rawCell1630
def rawCell1631 : ℕ := by
  run_tac
    let w := short (thin 40 0x935960e852a904a5c23a4b74f59543ff29d5725912215d77e286530548c14a49269520962b0e7f2b5f125cbc6ca260a2bc2d653c4f0ab0ab950163286fdd2b60be5c0e59488ac95a370576a39033a1a0371f40c5de848bc90bbbba0937c436e06809e750102ceab77240279a80dd590584fea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1431 : ℕ := Short.expand stream stride rawCell1631
def rawCell1632 : ℕ := by
  run_tac
    let w := short (thin 10 0x104a518b594e7ee97305f2cdd2d0d3d521a7cf42aee4868f3500bab201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1432 : ℕ := Short.expand stream stride rawCell1632
def rawCell1633 : ℕ := by
  run_tac
    let w := short (thin 35 0x9a9288f225e3a14a44129768e92d93d6568ffcb555c954488528a60aa84b1587c494af1b289828a98b594913c2b02ae54458caa3f74a282f95839651a2b2558dc14ba8e40ee96861ddd0d9be213703428f54861f3d088276ae79d4160b3aaddc90e1e6a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1433 : ℕ := Short.expand stream stride rawCell1633
def rawCell1634 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1277)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1434 : ℕ := Short.expand stream stride rawCell1634
def rawCell1635 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x3635b16b458b4196724688b434c00000000000000000000000000000000000000000000000000000,7), (0x7e01e2e28539966c253a05b549ec1b698805e4d7755c31a94fef440b598bc1a64971775762971d54,8), (0x1800028003826090080000000001c003c001ca000012,9), (0xafb5e442466e91b7a65e78386667be3e8e1bcd576799701802d0c160000000000000000000000000,13), (0x6874d602587988d1ac0dc781a9db5689413cb55bc42b2b2ee3a9f3a4ebb4d3b9ec6b125b07da30f4,14), (0xbcba865c49c58d6a52e8186eacd39b85b8fd7ac908aa5c8149b3ce0e000a0580006c00000e000000,15), (0x60a604d18078c948172d012651b905a0ae5154a3d0e3c769b2a0201db3ab5788d33cbddd8e8d60e,16), (0x94c69c1301af331070cbf3a157e4a594ced4489373b492e626a0c000019c6c0057818ac618e6815b,17), (0x40006676000000013bb3e235894cec547a4bc12a30e4e8a89463b0ab27d3d27,18), (0xea389925b1b5c70404e85e77eb111e89415000000000000000000000000000000000000000000000,22), (0xa985b11cb830fb726a7c7de7812e7886d48518b9e17a48e0d405bd7106381701787b990142e22cf6,23), (0xc0040e00ae780e021c0002c00000000000000000000000000000000003bc06a40a3549e568d9c810,24), (0x9b7bc195744000000000000000e0e0019ad01e00289,25)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v200 : ℕ := Short.expand stream stride rawCell1635
def rawCell1636 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1635)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1435 : ℕ := Short.expand stream stride rawCell1636
def rawCell1637 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x180000000000000e0000000000000000000000000000000,25)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v201 : ℕ := Short.expand stream stride rawCell1637
def rawCell1638 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1081)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1436 : ℕ := Short.expand stream stride rawCell1638
def rawCell1639 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 978)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1437 : ℕ := Short.expand stream stride rawCell1639
def rawCell1640 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 653)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1438 : ℕ := Short.expand stream stride rawCell1640
def rawCell1641 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1084)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1439 : ℕ := Short.expand stream stride rawCell1641
def rawCell1642 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1085)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1440 : ℕ := Short.expand stream stride rawCell1642
def rawCell1643 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1088)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1441 : ℕ := Short.expand stream stride rawCell1643
def rawCell1644 : ℕ := by
  run_tac
    let w := short (thin 10 0x243e519e320e42d432fb884e2bdad25435a89d6ab20ad6a4d9a09a5401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1442 : ℕ := Short.expand stream stride rawCell1644
def rawCell1645 : ℕ := by
  run_tac
    let w := short (thin 10 0x156e51d3494e44643285a84d301ad25c35a4a86ab27ad6a415a0c9b341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1443 : ℕ := Short.expand stream stride rawCell1645
def rawCell1646 : ℕ := by
  run_tac
    let w := short (thin 10 0x256a51a1c20e84243288c84e2b1ad478b5a4b86aa62706a4f5a0c82b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1444 : ℕ := Short.expand stream stride rawCell1646
def rawCell1647 : ℕ := by
  run_tac
    let w := short (thin 28 0x28a950a612954de5e4ad4a955b964ea68565bca523720fa172b08708369a4ad213a0741340b55050a1090b22320d42d41b106d622b1aba6034f8f1692970d4d2a1a9c6d35b4dd6a6954d50c4e02c9eb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1445 : ℕ := Short.expand stream stride rawCell1647
def rawCell1648 : ℕ := by
  run_tac
    let w := short (thin 10 0x14d251d3a94eaa82b27e684e4a1ad07db5a4666aa9bad692a9a0c54b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1446 : ℕ := Short.expand stream stride rawCell1648
def rawCell1649 : ℕ := by
  run_tac
    let w := short (thin 10 0x14de51d0b94e41343355054e2c1ad22435a0fb6ab1b4d69375a0a55341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1447 : ℕ := Short.expand stream stride rawCell1649
def rawCell1650 : ℕ := by
  run_tac
    let w := short (thin 28 0x25b950a032965825e29bca95349646c2854c910521d20f42343142e5369d4ad400a0742740a90680904d0b55414d3f341b04ed622c1abc9434f4486921f6d4d199a9c5535b4d36a71d8d52369a2a6eb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1448 : ℕ := Short.expand stream stride rawCell1650
def rawCell1651 : ℕ := by
  run_tac
    let w := short (thin 40 0x4e6960a032aa5825c29bcb753495534929cd8509164a1da3228664884a5bca4ce21523b2430f64834f650c9f7a0243a43c84683e85cab53a95080140684e83520d0c209a08aa829a7e687609da320bb4348d68d160d4a4a1abc563494c06b715ed083eda123334b8aa6829a6d0e3b1a5c6d341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1449 : ℕ := Short.expand stream stride rawCell1651
def rawCell1652 : ℕ := by
  run_tac
    let w := short (thin 10 0x258251a11a0e42743290684cc220d22935a4d86ab154d6934da0c76341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1450 : ℕ := Short.expand stream stride rawCell1652
def rawCell1653 : ℕ := by
  run_tac
    let w := short (thin 35 0x4b728a26a5e280ca4960976a6f2d94d256cd24b5361414592828c910a9d92183d940a7de8090e909a11a09a172b14ea5460050a213a0248341882681aaa0a59f9a0b82768e6110622b1ada603538af6a88a4d61361a8a2434e0fb6968ccd2e2a9ae269b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1451 : ℕ := Short.expand stream stride rawCell1653
def rawCell1654 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 1579)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1452 : ℕ := Short.expand stream stride rawCell1654
def rawCell1655 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 666)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1453 : ℕ := Short.expand stream stride rawCell1655
def rawCell1656 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1091)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1454 : ℕ := Short.expand stream stride rawCell1656
def rawCell1657 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1092)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1455 : ℕ := Short.expand stream stride rawCell1657
def rawCell1658 : ℕ := by
  run_tac
    let w := short (thin 10 0x161a51a2b20ea692b278c84d235ad22c35a8e46aa970d692a1a0c4eb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1456 : ℕ := Short.expand stream stride rawCell1658
def rawCell1659 : ℕ := by
  run_tac
    let w := short (thin 10 0x14c251a3720e4384334d254d05dad476b5a4586ab1e2d692e1a0a54341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1457 : ℕ := Short.expand stream stride rawCell1659
def rawCell1660 : ℕ := by
  run_tac
    let w := short (thin 28 0x24e9511892954065e2984a958696475c8568c8a53f8a0f43a4308dc8351590d211a07a1728b4ea5090e10b53494d3c641a59b06105daba46b4f8ed6928b0d4e391a9a2435b0fb6a68ccd523c5a2a5c341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1458 : ℕ := Short.expand stream stride rawCell1660
def rawCell1661 : ℕ := by
  run_tac
    let w := short (thin 40 0x4c79611892a94065c2984b758695541129ceb909168a1d38540746454a5b0a4ce41527b5430764834f910ca01a027f143c87483d1b90b22b21042340742e5369d4ac21c208a6929a78c874b360345b3438c368c82ed49235abc653494f76b7150d09161a147234b4486821f6d0d199a5c78b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1459 : ℕ := Short.expand stream stride rawCell1661
def rawCell1662 : ℕ := by
  run_tac
    let w := short (thin 10 0x140651a1d20ea172b34ea54e195ad25bb5a4736aa890d683eda0a33341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1460 : ℕ := Short.expand stream stride rawCell1662
def rawCell1663 : ℕ := by
  run_tac
    let w := short (thin 35 0x49d28a1ce5e4624a4501976a612d961a56d044b53ae4145a282a8c8aabdaa183e440a806809fc509a1d20946e4308ac84508d0a50b942a7529887081a9a4a59e320b2cd80f0cad62329ada7bb538a86a896ed611cda8c76b4e4586971c8d2d121ae07db41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1461 : ℕ := Short.expand stream stride rawCell1663
def rawCell1664 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 1623)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1462 : ℕ := Short.expand stream stride rawCell1664
def rawCell1665 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 674)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1463 : ℕ := Short.expand stream stride rawCell1665
def rawCell1666 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1093)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1464 : ℕ := Short.expand stream stride rawCell1666
def rawCell1667 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1094)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1465 : ℕ := Short.expand stream stride rawCell1667
def rawCell1668 : ℕ := by
  run_tac
    let w := short (thin 10 0x231251bf8a0e46e4328ac84e299ad49335a90a6ab1dad69161a0c72341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1466 : ℕ := Short.expand stream stride rawCell1668
def rawCell1669 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 676)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1467 : ℕ := Short.expand stream stride rawCell1669
def rawCell1670 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 678)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1468 : ℕ := Short.expand stream stride rawCell1670
def rawCell1671 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1095)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1469 : ℕ := Short.expand stream stride rawCell1671
def rawCell1672 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1096)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1470 : ℕ := Short.expand stream stride rawCell1672
def rawCell1673 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 679)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1471 : ℕ := Short.expand stream stride rawCell1673
def rawCell1674 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1099)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1472 : ℕ := Short.expand stream stride rawCell1674
def rawCell1675 : ℕ := by
  run_tac
    let w := short (thin 10 0x241e51a01a0e48e432fac84e3d5ad27bb5a8a86ab264d6a47da09af401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1473 : ℕ := Short.expand stream stride rawCell1675
def rawCell1676 : ℕ := by
  run_tac
    let w := short (thin 10 0x256e519f220e7df43291c84e1e1ad46535a4f76aa67106a4c9a0c8fb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1474 : ℕ := Short.expand stream stride rawCell1676
def rawCell1677 : ℕ := by
  run_tac
    let w := short (thin 28 0x5469510e729626a5e4adca9907964e9e854b25053daa0f3b24307c883500d0d3d92073d940a7de809f7d0b24720d7d641a7750621e1abc7ab4f8ca6929eed4e2a1a9c5635b4c06a715ed50ce202c99341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1475 : ℕ := Short.expand stream stride rawCell1677
def rawCell1678 : ℕ := by
  run_tac
    let w := short (thin 40 0x85e9610e72aa26a5c4adcb790795492051dd3d093e921d2d1406592848c7d049bc212769430f168360790cc102027b543c76483cf910b201a107b24067b2834fbd0c3efa0848e41afac874eea03441b4390168d0f0d4a3d5ab98a4099376b65bb0093dda145434b8ac682980d0e2bda599c401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1476 : ℕ := Short.expand stream stride rawCell1678
def rawCell1679 : ℕ := by
  run_tac
    let w := short (thin 10 0x226a519d920e3d94327de84cbaa0d20bb5a48d6ab158d69301a0c57b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1477 : ℕ := Short.expand stream stride rawCell1679
def rawCell1680 : ℕ := by
  run_tac
    let w := short (thin 35 0xa8d288bb0ae439ca489a9772b72da41e56a4815574f414fa4828b250abb4a1881e40b040809ed5099d92093e4430806845ec90a1eca023ef418fbe81923905beb20b3ba80e5d5060c520dc9bb532dd82882ed61235a8c6534e4f7697150d2e2b1ae260341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1478 : ℕ := Short.expand stream stride rawCell1680
def rawCell1681 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 686)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1479 : ℕ := Short.expand stream stride rawCell1681
def rawCell1682 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 687)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1480 : ℕ := Short.expand stream stride rawCell1682
def rawCell1683 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 688)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1481 : ℕ := Short.expand stream stride rawCell1683
def rawCell1684 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1104)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1482 : ℕ := Short.expand stream stride rawCell1684
def rawCell1685 : ℕ := by
  run_tac
    let w := short (thin 10 0x21ce51bdaa0e3e443280684e09dad45b35a8c36ab194d693dda0c54341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1483 : ℕ := Short.expand stream stride rawCell1685
def rawCell1686 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 696)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1484 : ℕ := Short.expand stream stride rawCell1686
def rawCell1687 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 690)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1485 : ℕ := Short.expand stream stride rawCell1687
def rawCell1688 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 691)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1486 : ℕ := Short.expand stream stride rawCell1688
def rawCell1689 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 692)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1487 : ℕ := Short.expand stream stride rawCell1689
def rawCell1690 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1105)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1488 : ℕ := Short.expand stream stride rawCell1690
def rawCell1691 : ℕ := by
  run_tac
    let w := short (thin 10 0x1590a1ce7a0ea154324e9accaba0d47735a38482a74d068d8600c81c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1489 : ℕ := Short.expand stream stride rawCell1691
def rawCell1692 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 962)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1490 : ℕ := Short.expand stream stride rawCell1692
def rawCell1693 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 963)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1491 : ℕ := Short.expand stream stride rawCell1693
def rawCell1694 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 964)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1492 : ℕ := Short.expand stream stride rawCell1694
def rawCell1695 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 967)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1493 : ℕ := Short.expand stream stride rawCell1695
def rawCell1696 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 968)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1494 : ℕ := Short.expand stream stride rawCell1696
def rawCell1697 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 969)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1495 : ℕ := Short.expand stream stride rawCell1697
def rawCell1698 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 972)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1496 : ℕ := Short.expand stream stride rawCell1698
def rawCell1699 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 977)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1497 : ℕ := Short.expand stream stride rawCell1699
def rawCell1700 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 978)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1498 : ℕ := Short.expand stream stride rawCell1700
def rawCell1701 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 283)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1499 : ℕ := Short.expand stream stride rawCell1701
def rawCell1702 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1701)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1500 : ℕ := Short.expand stream stride rawCell1702
def rawCell1703 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xbe9141b852d3aaf8cd7b23f0dc74261d800000000000000000000000000000000000000000000000,22), (0x1dece41b21f43349e8,23), (0x4f2000000,24), (0x14356f78eb248af4dec11d5aa8339936400000000000000000000000000000000000000000000000,25), (0x341d299170bb35759928bf2f275fd4c6730dda938e1d2f197,26)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v202 : ℕ := Short.expand stream stride rawCell1703
def rawCell1704 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1077)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1501 : ℕ := Short.expand stream stride rawCell1704
def rawCell1705 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 973)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1502 : ℕ := Short.expand stream stride rawCell1705
def rawCell1706 : ℕ := by
  run_tac
    let w := short (thin 10 0xd44a188f6ae87443313484e381ad217c1a3f482a7b906a585a09edc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1503 : ℕ := Short.expand stream stride rawCell1706
def rawCell1707 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 650)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1504 : ℕ := Short.expand stream stride rawCell1707
def rawCell1708 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 651)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1505 : ℕ := Short.expand stream stride rawCell1708
def rawCell1709 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 652)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1506 : ℕ := Short.expand stream stride rawCell1709
def rawCell1710 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 977)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1507 : ℕ := Short.expand stream stride rawCell1710
def rawCell1711 : ℕ := by
  run_tac
    let w := short (thin 40 0x4e1960a612a94de5c4ad4b755b9547c651dd4d0918fa1d96c2872de548ced04d059523e44307b2835f7d0ca4720246e43d42e53d0e10b534950427406826836aa0ac42120844641a85a87620da34653434f768d158d49301ab99c4099326b723ed092e1a125434b8da6829bad0d2a9a5989c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1508 : ℕ := Short.expand stream stride rawCell1711
def rawCell1712 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 677)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1509 : ℕ := Short.expand stream stride rawCell1712
def rawCell1713 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1100)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1510 : ℕ := Short.expand stream stride rawCell1713
def rawCell1714 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 973)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1511 : ℕ := Short.expand stream stride rawCell1714
def rawCell1715 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xc422776ead8274b4e461bb6e9a5e6d0a800000000000000000000000000000000000000000000000,22), (0x138704cc5684f5e31d,23), (0x1ce000000,24), (0x6ed3d6e2cfb109622a6bec6a213dac58000000000000000000000000000000000000000000000000,25), (0x4435309047ac953409aa5bab4a4177ac2d328ce45910e9293c99e2ee2ad6f76,26)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v203 : ℕ := Short.expand stream stride rawCell1715
def rawCell1716 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 740)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1512 : ℕ := Short.expand stream stride rawCell1716
def rawCell1717 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 470)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1513 : ℕ := Short.expand stream stride rawCell1717
def rawCell1718 : ℕ := by
  run_tac
    let w := short (thin 10 0xd7ca1c1320e8834321e1ace2a5ad4e135a3a982a8830690c600ccac01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1514 : ℕ := Short.expand stream stride rawCell1718
def rawCell1719 : ℕ := by
  run_tac
    let w := short (thin 10 0x2b0a51a52a0e86343310684d2a9ad4ce35a9c26aa82506910600a18c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1515 : ℕ := Short.expand stream stride rawCell1719
def rawCell1720 : ℕ := by
  run_tac
    let w := short (thin 10 0x287e51a7720e8b14330c684d375ad4c635a99c6aa8a106904a00a20c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1516 : ℕ := Short.expand stream stride rawCell1720
def rawCell1721 : ℕ := by
  run_tac
    let w := short (thin 10 0xe04a1c39a0e139d7316284e369ad1ecc1a98c6ab35106914200a09401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1517 : ℕ := Short.expand stream stride rawCell1721
def rawCell1722 : ℕ := by
  run_tac
    let w := short (thin 28 0x60d95132f29659a5e1c0949a1f9640a5ad4f7d05416a0f46a4310e68353b90d425a0784840a9888084e75b458a0d86341b194d62369aba6eb4f3d9813318d4e671a99e741b9b96a7356d526a202a28401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1518 : ℕ := Short.expand stream stride rawCell1722
def rawCell1723 : ℕ := by
  run_tac
    let w := short (thin 40 0x95096132f2aa59a5c1c0957a1f95519651c14b5919da1d3a54067be849ed904a10a124384308268361090ca2320282d43c8d483e1cd0b27721084b4070908353110c09cea88b141b0c6876329a3478b434b868d1b4d49375ab989c0993d6b720ad0a631a14ce34b3ce803372d0e6ada5cd4401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1519 : ℕ := Short.expand stream stride rawCell1723
def rawCell1724 : ℕ := by
  run_tac
    let w := short (thin 10 0x278251a3da0e4a3432ff284e3b1ad29735a95f6ab356d6a635a09ba401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1520 : ℕ := Short.expand stream stride rawCell1724
def rawCell1725 : ℕ := by
  run_tac
    let w := short (thin 10 0x259a51a3520e84843298884e2a9ad4b035a5646aa79d06a6e5a0cd5b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1521 : ℕ := Short.expand stream stride rawCell1725
def rawCell1726 : ℕ := by
  run_tac
    let w := short (thin 28 0x2b8950b9f2967725e4b34a9640964f52855105052a020f4cc4308d48342a90d44c20784b40aa3c80a1210b26220d4a341a82ed622a9aba69b4f960692ac8d4d4b9a99d541b9be6a732ad50f3a02cdcb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1522 : ℕ := Short.expand stream stride rawCell1726
def wireM11R21S0 : ℕ × ℕ := by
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
    let x ← collect [29, 585, 1601, 582, 1608, 576, 1613, 142, 572, 1635, 1081, 1084]
    let y ← collect [1578, 1583, 1602, 1605, 1609, 1612, 1614, 1622, 1627, 1636, 1638, 1641]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM11R21S0 : Bundle.Follows s 34359738368 wireM11R21S0.1 wireM11R21S0.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

def wireM11R21S1 : ℕ × ℕ := by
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
    let x ← collect [1085, 1088, 1091, 1092, 1093, 1094, 1095, 1096, 1099, 1104, 1105, 962]
    let y ← collect [1642, 1643, 1656, 1657, 1666, 1667, 1671, 1672, 1674, 1684, 1690, 1692]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM11R21S1 : Bundle.Follows s 34359738368 wireM11R21S1.1 wireM11R21S1.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

def wireM11R21S2 : ℕ × ℕ := by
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
    let x ← collect [963, 964, 967, 968, 969, 972, 977, 978, 283, 1701, 1077, 1100]
    let y ← collect [1693, 1694, 1695, 1696, 1697, 1698, 1699, 1700, 1701, 1702, 1704, 1713]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM11R21S2 : Bundle.Follows s 34359738368 wireM11R21S2.1 wireM11R21S2.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

def wireM11R21S3 : ℕ × ℕ := by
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
    let x ← collect [973, 470]
    let y ← collect [1714, 1717]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM11R21S3 : Bundle.Follows s 34359738368 wireM11R21S3.1 wireM11R21S3.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

def wireM11R18S0 : ℕ × ℕ := by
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
    let x ← collect [1578, 705, 1263, 703, 701, 1622, 694, 1277, 978, 653, 666, 674]
    let y ← collect [1579, 1582, 1600, 1604, 1611, 1623, 1626, 1634, 1639, 1640, 1655, 1665]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM11R18S0 : Bundle.Follows s 1073741824 wireM11R18S0.1 wireM11R18S0.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

def wireM11R18S1 : ℕ × ℕ := by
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
    let x ← collect [676, 678, 679, 686, 687, 688, 696, 690, 691, 692, 973, 650]
    let y ← collect [1669, 1670, 1673, 1681, 1682, 1683, 1686, 1687, 1688, 1689, 1705, 1707]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM11R18S1 : Bundle.Follows s 1073741824 wireM11R18S1.1 wireM11R18S1.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

def wireM11R18S2 : ℕ × ℕ := by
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
    let x ← collect [651, 652, 977, 677]
    let y ← collect [1708, 1709, 1710, 1712]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM11R18S2 : Bundle.Follows s 1073741824 wireM11R18S2.1 wireM11R18S2.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

def wireM11R15S0 : ℕ × ℕ := by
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
    let x ← collect [1579, 1623, 740]
    let y ← collect [1580, 1624, 1716]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM11R15S0 : Bundle.Follows s 33554432 wireM11R15S0.1 wireM11R15S0.2 :=
  Bundle.follow readyGate15 (by decide +kernel) (by decide +kernel)

def wireM11R12S0 : ℕ × ℕ := by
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
    let x ← collect [1579, 1623]
    let y ← collect [1654, 1664]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM11R12S0 : Bundle.Follows s 1048576 wireM11R12S0.1 wireM11R12S0.2 :=
  Bundle.follow readyGate12 (by decide +kernel) (by decide +kernel)

lemma q1379 : Good s t1379 := shift hs t1379 35467035648 0x16a400587b001000100d0057d7000a0013820057fa001800100f00583a001700103b00585e000a00168600349f000700282500323f00120026920031ac001d0029070031a80003002bc400319200120026f20031cd00090027cf0031ba0012001fc90031a600180023860031a5000d001f060031db0019001f5b0031f90002002625003290001e0025e10031f4000f00200e0032020016001fea003204001000297f0032a900030024a300321e000d00248a003248001800244100333300080020430032ea000d0024360033b6001d0039530016ab000600362800127c000300362a0012fc00060039830012d800120039bc00130d0017003969001a5b00090036390015e2001b003952001a89000200369c0013d10002003a040017f6000b003e520017f40001003a5a0013bb0003003e34001826000b003e0e00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1380 : Good s t1380 := shift hs t1380 35467036672 0x13820074e500030025e10057d7000e0024a300583a001900248a00585e0013003e720031a5001a003a81003202001a003add0032040015003e52003333001a003a5a0032ea0001003e340033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1381 : Good s t1381 := shift hs t1381 34359738368 0x5adb0074e500020032060057e4001c0032050057d7000400320d0057fa001b00323f00583a001600326e00585e000d000c7100349f001500141500323f000a000eef0031ac000a000ee00031920015000f3b0031a60018000fab0031db0005000fa10031f900020012f00032900013000f580031f40009000f990032020018000fe5003204001100130a0032a90014000fc300321e0002000fee003248000c00145b003333000600111d0032ea000b0014bf0033b6000b0011780016ab000700117b0016fc0018001252001a5b001b000f330015e200130011fa001a890014000e9d00139a0018000ed700139700110012360017b8000e000f390013d1000b0012760017f6000b0012680017f4001c000f3f0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1382 : Good s t1382 := shift hs t1382 35433480192 0x32ab0074e50002000dce0057e4001c000e3e0057d70004000e300057fa001b000e8100583a0016000e9300585e000d000b9400349f00150010bd00323f000a000d0c0031ac000a000d4b0031920015000d1a0031a60018000d560031db0005000d600031f900020010210032900013000d510031f40009000d700032020018000d7f00320400110010610032a90014000d8400321e0002000db2003248000c0010d90033330006000df30032ea000b0010cb0033b6000b00133f0016ab000700142c0016fc0018001426001a5b001b0010270015e200130013db001a89001400109b00139a001800107d00139700110014630017b8000e0010f40013d1000b0014a20017f6000b0014320017f4001c00110c0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1383 : Good s t1383 := shift hs t1383 35467034624 0xdf80074e50002000d0c0057e4001c000d200057d70004000d4b0057fa001b000d5200583a0016000d6300585e000d000c1d00349f001500153800323f000a0016010031ac000a0016a40031920015000f930031a60018000fad0031db0005000fed0031f90002001380003290001300100d0031f40009001028003202001800105d00320400110013820032a9001400100f00321e000200103b003248000c00141c00333300060010750032ea000b0013e60033b6000b0023330016ab00070023860016fc001800239d001a5b001b001fa20015e2001300235a001a89001400200e00139a0018001fea00139700110024070017b8000e001f9b0013d1000b0024560017f6000b0024410017f4001c0020430013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1384 : Good s t1384 := shift hs t1384 35467035648 0xd4b0074e50002000fb20057e4001c00100d0057d700040013820057fa001b00100f00583a001600103b00585e000d00168600349f001500282500323f000a0026920031ac000a002bc40031920015001fc90031a60018001f060031db0005001f5b0031f9000200262500329000130025e10031f4000900200e0032020018001fea003204001100297f0032a900140024a300321e000200248a003248000c00244100333300060020430032ea000b0024360033b6000b0039530016ab0007003e720016fc0018003969001a5b001b0036390015e20013003952001a890014003a8100139a0018003add00139700110039ed0017b8000e00369c0013d1000b003a040017f6000b003e520017f4001c003a5a0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1385 : Good s t1385 := Bundle.recover ready fiveMask_ok wiredM11R21S0 0 (by decide) t1385 p15 (by decide +kernel) (by decide +kernel)
lemma q1386 : Good s t1386 := Bundle.recover ready fiveMask_ok wiredM11R18S0 0 (by decide) t1386 q1385 (by decide +kernel) (by decide +kernel)
lemma q1387 : Good s t1387 := Bundle.recover ready fiveMask_ok wiredM11R15S0 0 (by decide) t1387 q1386 (by decide +kernel) (by decide +kernel)
lemma p193 : Good s v193 := Short.verify (d:=stride) hs stream_ok v193 [(0x4000000000000000000000000000000000000000000000,group22)] (Packet.add 24 q1361 (Packet.add 7 q1350 (Packet.add 12 q1365 (Packet.add 15 q1366 (Packet.add 8 q1370 (Packet.add 26 q1374 (Packet.add 19 q1376 (Packet.add 12 q1377 (Packet.add 10 q1378 (Packet.add 1 q1379 (Packet.add 19 q1380 (Packet.add 3 q1384 (Packet.add 18 q1387 (partial_zero s)))))))))))))) (by decide +kernel)
lemma q1388 : Good s t1388 := Bundle.recover ready fiveMask_ok wiredM11R18S0 5 (by decide) t1388 p102 (by decide +kernel) (by decide +kernel)
lemma q1389 : Good s t1389 := Bundle.recover ready fiveMask_ok wiredM11R21S0 5 (by decide) t1389 p88 (by decide +kernel) (by decide +kernel)
lemma q1390 : Good s t1390 := shift hs t1390 1107296256 0x31540074e50003000fa00057d7000e000feb00583a0019000ff200585e0013000eb60031a5001a000f40003202001a000fc100320400150012c2003333001a000f840032ea00010012e70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1391 : Good s t1391 := shift hs t1391 1107296257 0xff20074e50003000fc10057d7000e000f8400583a00190012e700585e001300126e0031a5001a001378003202001a00174f003204001500183f003333001a0017b30032ea0001001c2a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1392 : Good s t1392 := shift hs t1392 1107296258 0x12e70074e5000300174f0057d7000e0017b300583a0019001c2a00585e00130027a30031a5001a002830003202001a002b9e0032040015002be9003333001a002bf00032ea0001002e770033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1393 : Good s t1393 := shift hs t1393 1107296289 0xf840074e500030013780057d7000e00183f00583a00190017b300585e00130023fa0031a5001a002812003202001a0028300032040015002bf9003333001a002be90032ea0001002bf00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1394 : Good s t1394 := shift hs t1394 1107296288 0xfeb0074e50003000f400057d7000e0012c200583a0019000f8400585e00130012420031a5001a001762003202001a0013780032040015001c51003333001a00183f0032ea00010017b30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1395 : Good s t1395 := shift hs t1395 1107296320 0x12c20074e500030017620057d7000e001c5100583a001900183f00585e00130027c40031a5001a002bcd003202001a0028120032040015002ed4003333001a002bf90032ea0001002be90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1396 : Good s t1396 := shift hs t1396 1107296256 0x151f00587b0010000fa00057d7000a00103c0057fa0018000feb00583a0017000ff200585e000a000bf500349f0007000d5200323f00120013510031ac001d0014010031a800030013ed00319200120014290031cd00090014210031ba0012000e940031a60018000eb60031a5000d000f440031db0019000f700031f9000200120e003290001e000ede0031f4000f000f400032020016000fc100320400100012660032a90003000f3c00321e000d000eff00324800180012c20033330008000f840032ea000d0012e70033b6001d00165e0016ab000600129000127c00030012590012fc00060012420012d8001200126e00130d0017001723001a5b00090013030015e2001b0016bf001a8900020013780013d1000200174f0017f6000b0017490017f4000100136f0013bb000300179e001826000b001c5100235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1397 : Good s t1397 := shift hs t1397 1107296288 0x142900587b0010000f400057d7000a000f3c0057fa00180012c200583a0017000f8400585e000a000fde00349f000700141c00323f00120018000031ac001d00189c0031a8000300184d0031920012001c700031cd00090018a00031ba00120012900031a600180012420031a5000d0017230031db00190013030031f900020016d3003290001e0012ba0031f4000f0017620032020016001378003204001000175b0032a9000300174900321e000d00136f0032480018001c51003333000800183f0032ea000d0017b30033b6001d0027a90016ab00060027d900127c00030023de0012fc00060027c40012d800120023fa00130d0017002b90001a5b00090028270015e2001b0027f6001a8900020028120013d100020028300017f6000b002bae0017f400010028520013bb0003002854001826000b002ed400235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1398 : Good s t1398 := shift hs t1398 1107297281 0xeff0074e500030012fb0057d7000e00136f00583a001900179e00585e00130027c50031a5001a00242f003202001a0027b80032040015002852003333001a0028540032ea0001002b910033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1399 : Good s t1399 := shift hs t1399 1107297312 0xf3c0074e500030012ba0057d7000e00174900583a001900136f00585e00130027870031a5001a0027d4003202001a00242f0032040015002bae003333001a0028520032ea00010028540033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1400 : Good s t1400 := shift hs t1400 1107296256 0x31540074e50008000fa00057d7000500103c0057fa001c000feb00583a0009000ff200585e0012000d5200323f00150013ed003192000a00120e003290000f000ede0031f40018000f40003202000d000fc1003204001a0012660032a90007000f3c00321e0005000eff00324800020012c20033330016000f840032ea000d0012e70033b6000d00165e0016ab00180012420012d8001700126e00130d000f0017620017b800090013780013d1001300174f0017f600130017490017f4001b00136f0013bb001300179e0018260014001c5100235e000500183f001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1401 : Good s t1401 := shift hs t1401 1107297280 0x103c0074e50008000ede0057d700050012660057fa001c000f3c00583a0009000eff00585e001200100f00323f0015001c0b003192000a001702003290000f0016fa0031f400180012ba003202000d0012fb003204001a001bd70032a9000700175b00321e00050017e00032480002001749003333001600136f0032ea000d00179e0033b6000d0027440016ab00180027870012d800170027c500130d000f0027d40017b8000900242f0013d100130027b80017f60013002ba20017f4001b0028930013bb0013002b950018260014002bae00235e0005002852001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1402 : Good s t1402 := shift hs t1402 1107297280 0x103c0074e50003000ede0057d7000e000f3c00583a0019000eff00585e00130016120031a5001a0012ba003202001a0012fb0032040015001749003333001a00136f0032ea000100179e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1403 : Good s t1403 := shift hs t1403 1107298304 0x12660074e500030016fa0057d7000e00175b00583a00190017e000585e0013002b090031a5001a002810003202001a0028290032040015002ba2003333001a0028930032ea0001002b950033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1404 : Good s t1404 := shift hs t1404 1107296256 0x31540074e50002000f590057e4001c000fa00057d7000400103c0057fa001b000feb00583a0016000ff200585e000d000bf500349f0015000d5200323f000a0013510031ac000a0013ed0031920015000e940031a60018000f440031db0005000f700031f9000200120e0032900013000ede0031f40009000f400032020018000fc100320400110012660032a90014000f3c00321e0002000eff003248000c0012c20033330006000f840032ea000b0012e70033b6000b00165e0016ab00070016120016fc0018001723001a5b001b0013030015e200130016bf001a8900140012ba00139a00180012fb00139700110017620017b8000e0013780013d1000b00174f0017f6000b0017490017f4001c00136f0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1405 : Good s t1405 := shift hs t1405 1107297280 0x103c0074e50002000eb60057e4001c000ede0057d700040012660057fa001b000f3c00583a0016000eff00585e000d000d1700349f001500100f00323f000a0017c10031ac000a001c0b003192001500120b0031a600180012420031db000500126e0031f9000200170200329000130016fa0031f400090012ba00320200180012fb0032040011001bd70032a9001400175b00321e00020017e0003248000c001749003333000600136f0032ea000b00179e0033b6000b0027440016ab0007002b090016fc00180027c4001a5b001b0023fa0015e200130027a3001a89001400281000139a001800282900139700110027d40017b8000e00242f0013d1000b0027b80017f6000b002ba20017f4001c0028930013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cells24 : List ℕ := [rawCell1536, rawCell1537, rawCell1538, rawCell1539, rawCell1540, rawCell1541, rawCell1542, rawCell1543, rawCell1544, rawCell1545, rawCell1546, rawCell1547, rawCell1548, rawCell1549, rawCell1550, rawCell1551, rawCell1552, rawCell1553, rawCell1554, rawCell1555, rawCell1556, rawCell1557, rawCell1558, rawCell1559, rawCell1560, rawCell1561, rawCell1562, rawCell1563, rawCell1564, rawCell1565, rawCell1566, rawCell1567, rawCell1568, rawCell1569, rawCell1570, rawCell1571, rawCell1572, rawCell1573, rawCell1574, rawCell1575, rawCell1576, rawCell1577, rawCell1578, rawCell1579, rawCell1580, rawCell1581, rawCell1582, rawCell1583, rawCell1584, rawCell1585, rawCell1586, rawCell1587, rawCell1588, rawCell1589, rawCell1590, rawCell1591, rawCell1592, rawCell1593, rawCell1594, rawCell1595, rawCell1596, rawCell1597, rawCell1598, rawCell1599]
def group24 : Short.Bucket s stream stride := ⟨cells24,by decide +kernel,directPush (x:=rawCell1536) (by decide +kernel) q1346 (directPush (x:=rawCell1537) (by decide +kernel) q1347 (directPush (x:=rawCell1538) (by decide +kernel) q1348 (directPush (x:=rawCell1539) (by decide +kernel) q1349 (directPush (x:=rawCell1540) (by decide +kernel) q1350 (directPush (x:=rawCell1541) (by decide +kernel) q1351 (directPush (x:=rawCell1542) (by decide +kernel) q1352 (directPush (x:=rawCell1543) (by decide +kernel) q1353 (directPush (x:=rawCell1544) (by decide +kernel) q1354 (directPush (x:=rawCell1545) (by decide +kernel) q1355 (directPush (x:=rawCell1546) (by decide +kernel) p190 (directPush (x:=rawCell1547) (by decide +kernel) q1356 (directPush (x:=rawCell1548) (by decide +kernel) q1357 (directPush (x:=rawCell1549) (by decide +kernel) p191 (directPush (x:=rawCell1550) (by decide +kernel) q1358 (directPush (x:=rawCell1551) (by decide +kernel) q1359 (directPush (x:=rawCell1552) (by decide +kernel) q1360 (directPush (x:=rawCell1553) (by decide +kernel) p192 (directPush (x:=rawCell1554) (by decide +kernel) q1361 (directPush (x:=rawCell1555) (by decide +kernel) q1362 (directPush (x:=rawCell1556) (by decide +kernel) q1363 (directPush (x:=rawCell1557) (by decide +kernel) q1364 (directPush (x:=rawCell1558) (by decide +kernel) q1365 (directPush (x:=rawCell1559) (by decide +kernel) q1366 (directPush (x:=rawCell1560) (by decide +kernel) q1367 (directPush (x:=rawCell1561) (by decide +kernel) q1368 (directPush (x:=rawCell1562) (by decide +kernel) q1369 (directPush (x:=rawCell1563) (by decide +kernel) q1370 (directPush (x:=rawCell1564) (by decide +kernel) q1371 (directPush (x:=rawCell1565) (by decide +kernel) q1372 (directPush (x:=rawCell1566) (by decide +kernel) q1373 (directPush (x:=rawCell1567) (by decide +kernel) q1374 (directPush (x:=rawCell1568) (by decide +kernel) q1375 (directPush (x:=rawCell1569) (by decide +kernel) q1376 (directPush (x:=rawCell1570) (by decide +kernel) q1377 (directPush (x:=rawCell1571) (by decide +kernel) q1378 (directPush (x:=rawCell1572) (by decide +kernel) q1379 (directPush (x:=rawCell1573) (by decide +kernel) q1380 (directPush (x:=rawCell1574) (by decide +kernel) q1381 (directPush (x:=rawCell1575) (by decide +kernel) q1382 (directPush (x:=rawCell1576) (by decide +kernel) q1383 (directPush (x:=rawCell1577) (by decide +kernel) q1384 (directPush (x:=rawCell1578) (by decide +kernel) q1385 (directPush (x:=rawCell1579) (by decide +kernel) q1386 (directPush (x:=rawCell1580) (by decide +kernel) q1387 (directPush (x:=rawCell1581) (by decide +kernel) p193 (directPush (x:=rawCell1582) (by decide +kernel) q1388 (directPush (x:=rawCell1583) (by decide +kernel) q1389 (directPush (x:=rawCell1584) (by decide +kernel) q1390 (directPush (x:=rawCell1585) (by decide +kernel) q1391 (directPush (x:=rawCell1586) (by decide +kernel) q1392 (directPush (x:=rawCell1587) (by decide +kernel) q1393 (directPush (x:=rawCell1588) (by decide +kernel) q1394 (directPush (x:=rawCell1589) (by decide +kernel) q1395 (directPush (x:=rawCell1590) (by decide +kernel) q1396 (directPush (x:=rawCell1591) (by decide +kernel) q1397 (directPush (x:=rawCell1592) (by decide +kernel) q1398 (directPush (x:=rawCell1593) (by decide +kernel) q1399 (directPush (x:=rawCell1594) (by decide +kernel) q1400 (directPush (x:=rawCell1595) (by decide +kernel) q1401 (directPush (x:=rawCell1596) (by decide +kernel) q1402 (directPush (x:=rawCell1597) (by decide +kernel) q1403 (directPush (x:=rawCell1598) (by decide +kernel) q1404 (directPush (x:=rawCell1599) (by decide +kernel) q1405 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q1406 : Good s t1406 := Bundle.recover ready fiveMask_ok wiredM11R18S0 10 (by decide) t1406 q1114 (by decide +kernel) (by decide +kernel)
lemma p194 : Good s v194 := Short.verify (d:=stride) hs stream_ok v194 [(0x66687a3e585044940484c86d3bac0000000000000000000000000000000000000000000000000000,group7), (0x2bc161c10d5cdb4f12a944397ecda6a820fede2871c5d9e62655dd714d811c1d38703eba7a9b67dd,group8), (0x4400050007004000040000000001b00000062e000018,group9), (0x36f131eae829190b8f0fda88a7d441974bbd63bae21d0c2c140f8040000000000000000000000000,group13), (0x68c890068a99ea6b23db0ecccd6d09651964068d1b11044edaecd610a07b9960e89b31665dd6122,group14), (0xdecac220d45b9de9dc4d2e7da3d5f82919a68450106aaedaae13f00380000380003000001e000000,group15), (0x72a400e0500434b829dc031a1c43aa29fe98e0ae348a4845d6e8726d1edbcfdd5a336d5972cac8f,group16), (0xca4c8881b6354ea702873f8883e565640139f79aaeeed02e8f89000000dd568002812835215401d9,group17), (0x14000647000000000c77a704c8e74796bd3080088dea15b7a71b7e351d3de5ec,group18), (0xc2465be9013322b9d2f979328589126d01a000000000000000000000000000000000000000000000,group22), (0xe6625581914994d9a62be05bccf5a9a24432d9371aa89b4ef9e9f917a0c5b6e9ebc8dda1ac52bdc4,group23), (0xe81603813078200b6000d900000000000000000000000000000000000085077c03352e1788de400b,group24)] (Packet.add 20 q1406 (partial_zero s)) (by decide +kernel)
lemma q1407 : Good s t1407 := Bundle.recover ready fiveMask_ok wiredM11R21S0 10 (by decide) t1407 p194 (by decide +kernel) (by decide +kernel)
lemma p195 : Good s v195 := Short.verify (d:=stride) hs stream_ok v195 [(0x1000000000000000000000000000000000000000000000000000000000,group24)] (Packet.add 23 q1407 (partial_zero s)) (by decide +kernel)
lemma q1408 : Good s t1408 := Bundle.recover ready fiveMask_ok wiredM11R18S0 15 (by decide) t1408 p101 (by decide +kernel) (by decide +kernel)
lemma q1409 : Good s t1409 := Bundle.recover ready fiveMask_ok wiredM11R21S0 15 (by decide) t1409 p87 (by decide +kernel) (by decide +kernel)
lemma q1410 : Good s t1410 := shift hs t1410 1107296288 0xfeb0074e50008000f400057d70005000f3c0057fa001c0012c200583a0009000f8400585e001200141c00323f001500184d003192000a0016d3003290000f0012ba0031f40018001762003202000d001378003204001a00175b0032a9000700174900321e000500136f0032480002001c51003333001600183f0032ea000d0017b30033b6000d0027a90016ab00180027c40012d800170023fa00130d000f002bcd0017b800090028120013d100130028300017f60013002bae0017f4001b0028520013bb00130028540018260014002ed400235e0005002bf9001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1411 : Good s t1411 := shift hs t1411 1107297280 0x13ed00587b0010000ede0057d7000a0012660057fa0018000f3c00583a0017000eff00585e000a000d1700349f000700100f00323f00120017c10031ac001d00182f0031a80003001c0b003192001200184d0031cd000900186d0031ba001200120b0031a600180016120031a5000d0012420031db001900126e0031f90002001702003290001e0016fa0031f4000f0012ba00320200160012fb0032040010001bd70032a9000300175b00321e000d0017e00032480018001749003333000800136f0032ea000d00179e0033b6001d0027440016ab000600235100127c00030023540012fc00060027870012d800120027c500130d00170027c4001a5b00090023fa0015e2001b0027a3001a89000200242f0013d100020027b80017f6000b002ba20017f400010028930013bb0003002b95001826000b002bae00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p196 : Good s v196 := Short.verify (d:=stride) hs stream_ok v196 [(0xade516f14b88eaba9b5be16c3a440000000000000000000000000000000000000000000000000000,group7), (0xf08135cc236abdb100b790961a854b3394028e0fa34de04b30489feb02b584816576ef72d1df717b,group8), (0x580090360d8260000000001a00340046800000b,group9), (0xedd8e3468ff3e7259289622daa958e61fb95df494ea0a3c418de8040000000000000000000000000,group13), (0xaa98fd82dc1d706a96f721a8399718299c1a2a074db3e31aa126f3bced3354970f3b4dcb9c84abcb,group14), (0xdbef9c366d348af99f842e0f7554eaab6aad582f1af85b150e34ce01001a06c0007000000a000000,group15), (0x130594c0616a40332483270be08a1d71813d21e21a6d82296f740cc236985608a41ef70c7b26e,group16), (0x9f6d5c784a7695e369384af23c9c51568b56db3acec196316164800001b594c14d81ba94abb783d3,group17), (0x34000318e00000002095935c1935b1cc4f1ee12869373058cf4eaebf3975f686,group18), (0xb037880b10b33519f6ee1df6daea89a800c000000000000000000000000000000000000000000000,group22), (0x42f57a2ad8617b381a6cae1847ceb56d825ea0aca692e85ab50962b480d3268f26124e871935ebbd,group23), (0xb8040d0146c82c0e7000018000000000000000000000000000000000031a044007e03b7bfc4a6814,group24)] (Packet.add 21 q1408 (Packet.add 10 q1409 (Packet.add 29 q1410 (Packet.add 18 q1411 (Packet.add 22 q1406 (Packet.add 17 p194 (partial_zero s))))))) (by decide +kernel)
lemma q1412 : Good s t1412 := Bundle.recover ready fiveMask_ok wiredM11R21S0 20 (by decide) t1412 p196 (by decide +kernel) (by decide +kernel)
lemma p197 : Good s v197 := Short.verify (d:=stride) hs stream_ok v197 [] (Packet.add 28 q1412 (Packet.add 3 p195 (partial_zero s))) (by decide +kernel)
lemma q1413 : Good s t1413 := Bundle.recover ready fiveMask_ok wiredM11R18S0 20 (by decide) t1413 p100 (by decide +kernel) (by decide +kernel)
lemma q1414 : Good s t1414 := Bundle.recover ready fiveMask_ok wiredM11R21S0 25 (by decide) t1414 p86 (by decide +kernel) (by decide +kernel)
lemma p198 : Good s v198 := Short.verify (d:=stride) hs stream_ok v198 [(0x13bd93e0ce7ef2d99465b391ad800000000000000000000000000000000000000000000000000000,group7), (0x1200a54500c62efd160c19c72018514e179dd562a0087be373cdcf94527238aac9af5e087a214e2b,group8), (0xc0001400d8060480e0000000000500280040a000008,group9), (0xeadd2a31ba5a2ce44411cd5545ae0e4ec903794259af71580e2ac080000000000000000000000000,group13), (0x5a878283d456cac0ec462699857b923d65e005099b722eb1c1de76ee5fca5378554f88b30894e3c7,group14), (0xa2e90ca275a6903c29b9a97ab3b776cb5c6de44f9b175f6747553a0b800f06400068000024000000,group15), (0x587501a4d018c328302a0223873a60ad44ca38d91a48ef87de5a479a508d693db707d82f65d7467,group16), (0x30c21108895ec08171714d1e774968254fbb32f05285c4534e08c00000dd8980e3806c4888ba827e,group17), (0x280002577000000008b683d12066c98e69024ac61e9679824af571a20a7c63b7,group18), (0x1de950971adfa0f0a00114faa3c24825817000000000000000000000000000000000000000000000,group22), (0xbb072f01076ce766fa0d84c64471a3ae97aef6b898dc83c73279c8f6485e0a47039eb93e8fd01a5b,group23), (0xc00c07813e200a0d080000000000000000000000000000000000000000c3027606c3de9267399409,group24)] (Packet.add 28 q1413 (Packet.add 3 q1414 (Packet.add 9 q1408 (Packet.add 21 q1410 (Packet.add 27 q1411 (Packet.add 5 q1406 (Packet.add 26 p194 (Packet.add 16 p196 (partial_zero s))))))))) (by decide +kernel)
lemma q1415 : Good s t1415 := Bundle.recover ready fiveMask_ok wiredM11R21S0 30 (by decide) t1415 p198 (by decide +kernel) (by decide +kernel)
lemma q1416 : Good s t1416 := shift hs t1416 35467067392 0xd200074e500030013800057d7000e00102800583a001900105d00585e0013001fc90031a5001a002442003202001a0024490032040015002407003333001a001f9b0032ea00010024560033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1417 : Good s t1417 := shift hs t1417 35467067393 0x105d0074e500030024490057d7000e001f9b00583a001900245600585e001300362a0031a5001a003a26003202001a003e3100320400150039f1003333001a003a1b0032ea0001003e0b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1418 : Good s t1418 := shift hs t1418 35467067424 0x10280074e500030024420057d7000e00240700583a0019001f9b00585e00130036280031a5001a003e05003202001a003a260032040015003dfb003333001a0039f10032ea0001003a1b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1419 : Good s t1419 := shift hs t1419 35467067392 0xd200074e500080013800057d7000500100d0057fa001c00102800583a000900105d00585e00120027fb00323f0015002907003192000a002987003290000f0026250031f40018002442003202000d002449003204001a0025e10032a9000700200e00321e0005001fea00324800020024070033330016001f9b0032ea000d0024560033b6000d003d2e0016ab00180036280012d8001700362a00130d000f003e050017b80009003a260013d10013003e310017f600130039ed0017f4001b00369c0013bb0013003a040018260014003dfb00235e00050039f1001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1420 : Good s t1420 := shift hs t1420 35467067392 0x171000587b00100013800057d7000a00100d0057fa001800102800583a001700105d00585e000a0016a500349f00070027fb00323f001200268f0031ac001d002c100031a8000300290700319200120026e50031cd00090027250031ba00120023e70031a60018001fc90031a5000d001f030031db0019001f5f0031f90002002987003290001e0026250031f4000f002442003202001600244900320400100025e10032a9000300200e00321e000d001fea00324800180024070033330008001f9b0032ea000d0024560033b6001d003d2e0016ab00060039af00127c000300397c0012fc00060036280012d8001200362a00130d001700397b001a5b000900363f0015e2001b00396a001a890002003a260013d10002003e310017f6000b0039ed0017f4000100369c0013bb0003003a04001826000b003dfb00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1421 : Good s t1421 := shift hs t1421 35467068416 0x100d0074e500030026250057d7000e00200e00583a0019001fea00585e0013003a290031a5001a003a76003202001a003ae600320400150039ed003333001a00369c0032ea0001003a040033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1422 : Good s t1422 := shift hs t1422 35467067392 0xd200074e50002000f930057e4001c0013800057d7000400100d0057fa001b00102800583a001600105d00585e000d0016a500349f00150027fb00323f000a00268f0031ac000a00290700319200150023e70031a60018001f030031db0005001f5f0031f9000200298700329000130026250031f40009002442003202001800244900320400110025e10032a9001400200e00321e0002001fea003248000c0024070033330006001f9b0032ea000b0024560033b6000b003d2e0016ab0007003a290016fc001800397b001a5b001b00363f0015e2001300396a001a890014003a7600139a0018003ae60013970011003e050017b8000e003a260013d1000b003e310017f6000b0039ed0017f4001c00369c0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1423 : Good s t1423 := Bundle.recover ready fiveMask_ok wiredM11R21S0 35 (by decide) t1423 p22 (by decide +kernel) (by decide +kernel)
lemma q1424 : Good s t1424 := Bundle.recover ready fiveMask_ok wiredM11R18S0 25 (by decide) t1424 q1423 (by decide +kernel) (by decide +kernel)
lemma q1425 : Good s t1425 := Bundle.recover ready fiveMask_ok wiredM11R15S0 5 (by decide) t1425 q1424 (by decide +kernel) (by decide +kernel)
lemma p199 : Good s v199 := Short.verify (d:=stride) hs stream_ok v199 [] (Packet.add 30 q1415 (Packet.add 1 p197 (Packet.add 28 q1417 (Packet.add 14 q1418 (Packet.add 14 q1419 (Packet.add 23 q1420 (Packet.add 23 q1421 (Packet.add 18 q1422 (Packet.add 28 q1425 (partial_zero s)))))))))) (by decide +kernel)
lemma q1426 : Good s t1426 := Bundle.recover ready fiveMask_ok wiredM11R18S0 30 (by decide) t1426 p99 (by decide +kernel) (by decide +kernel)
lemma q1427 : Good s t1427 := Bundle.recover ready fiveMask_ok wiredM11R21S0 40 (by decide) t1427 p85 (by decide +kernel) (by decide +kernel)
lemma q1428 : Good s t1428 := shift hs t1428 1107329025 0xfc10074e500030016ee0057d7000e00137800583a001900174f00585e00130023540031a5001a0027ff003202001a002b870032040015002812003333001a0028300032ea0001002b9e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1429 : Good s t1429 := shift hs t1429 1107329056 0xf400074e500030016d30057d7000e00176200583a001900137800585e00130023510031a5001a002b7c003202001a0027ff0032040015002bcd003333001a0028120032ea00010028300033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1430 : Good s t1430 := shift hs t1430 1107329024 0xfa00074e5000800120e0057d70005000ede0057fa001c000f4000583a0009000fc100585e001200102800323f001500182f003192000a001ba1003290000f0017020031f400180016d3003202000d0016ee003204001a0016fa0032a900070012ba00321e00050012fb003248000200176200333300160013780032ea000d00174f0033b6000d002af00016ab00180023510012d8001700235400130d000f002b7c0017b800090027ff0013d10013002b870017f600130027d40017f4001b00242f0013bb00130027b80018260014002bcd00235e0005002812001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1431 : Good s t1431 := shift hs t1431 1107329024 0x140100587b001000120e0057d7000a000ede0057fa0018000f4000583a0017000fc100585e000a000ccb00349f000700102800323f00120017db0031ac001d001d150031a8000300182f003192001200189c0031cd00090017e40031ba001200162d0031a6001800120b0031a5000d0012900031db00190012590031f90002001ba1003290001e0017020031f4000f0016d300320200160016ee00320400100016fa0032a900030012ba00321e000d0012fb003248001800176200333300080013780032ea000d00174f0033b6001d002af00016ab00060027a500127c00030027810012fc00060023510012d8001200235400130d00170027d9001a5b00090023de0015e2001b002765001a8900020027ff0013d10002002b870017f6000b0027d40017f4000100242f0013bb00030027b8001826000b002bcd00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1432 : Good s t1432 := shift hs t1432 1107330048 0xede0074e500030017020057d7000e0012ba00583a00190012fb00585e00130027ad0031a5001a00280c003202001a00283100320400150027d4003333001a00242f0032ea00010027b80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1433 : Good s t1433 := shift hs t1433 1107329024 0xfa00074e50002000e940057e4001c00120e0057d70004000ede0057fa001b000f4000583a0016000fc100585e000d000ccb00349f001500102800323f000a0017db0031ac000a00182f003192001500162d0031a600180012900031db00050012590031f90002001ba100329000130017020031f400090016d300320200180016ee00320400110016fa0032a900140012ba00321e00020012fb003248000c00176200333300060013780032ea000b00174f0033b6000b002af00016ab00070027ad0016fc00180027d9001a5b001b0023de0015e20013002765001a89001400280c00139a00180028310013970011002b7c0017b8000e0027ff0013d1000b002b870017f6000b0027d40017f4001c00242f0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1434 : Good s t1434 := Bundle.recover ready fiveMask_ok wiredM11R18S0 35 (by decide) t1434 q1126 (by decide +kernel) (by decide +kernel)
lemma p200 : Good s v200 := Short.verify (d:=stride) hs stream_ok v200 [(0x3635b16b458b4196724688b434c00000000000000000000000000000000000000000000000000000,group7), (0x7e01e2e28539966c253a05b549ec1b698805e4d7755c31a94fef440b598bc1a64971775762971d54,group8), (0x1800028003826090080000000001c003c001ca000012,group9), (0xafb5e442466e91b7a65e78386667be3e8e1bcd576799701802d0c160000000000000000000000000,group13), (0x6874d602587988d1ac0dc781a9db5689413cb55bc42b2b2ee3a9f3a4ebb4d3b9ec6b125b07da30f4,group14), (0xbcba865c49c58d6a52e8186eacd39b85b8fd7ac908aa5c8149b3ce0e000a0580006c00000e000000,group15), (0x60a604d18078c948172d012651b905a0ae5154a3d0e3c769b2a0201db3ab5788d33cbddd8e8d60e,group16), (0x94c69c1301af331070cbf3a157e4a594ced4489373b492e626a0c000019c6c0057818ac618e6815b,group17), (0x40006676000000013bb3e235894cec547a4bc12a30e4e8a89463b0ab27d3d27,group18), (0xea389925b1b5c70404e85e77eb111e89415000000000000000000000000000000000000000000000,group22), (0xa985b11cb830fb726a7c7de7812e7886d48518b9e17a48e0d405bd7106381701787b990142e22cf6,group23), (0xc0040e00ae780e021c0002c00000000000000000000000000000000003bc06a40a3549e568d9c810,group24)] (Packet.join (Packet.add 17 q1426 (Packet.add 14 q1427 (Packet.add 28 q1413 (Packet.add 30 q1408 (Packet.add 20 q1410 (Packet.add 21 q1411 (Packet.add 9 q1406 (Packet.add 20 p194 (Packet.add 25 p196 (Packet.add 7 p198 (Packet.add 21 q1428 (Packet.add 12 q1429 (Packet.add 16 q1430 (Packet.add 23 q1431 (Packet.add 23 q1432 (Packet.add 13 q1433 (partial_zero s))))))))))))))))) (Packet.add 2 q1434 (partial_zero s))) (by decide +kernel)
lemma q1435 : Good s t1435 := Bundle.recover ready fiveMask_ok wiredM11R21S0 45 (by decide) t1435 p200 (by decide +kernel) (by decide +kernel)
lemma p201 : Good s v201 := Short.verify (d:=stride) hs stream_ok v201 [] (Packet.add 24 q1435 (Packet.add 7 p199 (partial_zero s))) (by decide +kernel)
lemma q1436 : Good s t1436 := Bundle.recover ready fiveMask_ok wiredM11R21S0 50 (by decide) t1436 p129 (by decide +kernel) (by decide +kernel)
lemma q1437 : Good s t1437 := Bundle.recover ready fiveMask_ok wiredM11R18S0 40 (by decide) t1437 p125 (by decide +kernel) (by decide +kernel)
lemma q1438 : Good s t1438 := Bundle.recover ready fiveMask_ok wiredM11R18S0 45 (by decide) t1438 q554 (by decide +kernel) (by decide +kernel)
lemma q1439 : Good s t1439 := Bundle.recover ready fiveMask_ok wiredM11R21S0 55 (by decide) t1439 q954 (by decide +kernel) (by decide +kernel)
lemma q1440 : Good s t1440 := Bundle.recover ready fiveMask_ok wiredM11R21S1 0 (by decide) t1440 p130 (by decide +kernel) (by decide +kernel)
lemma q1441 : Good s t1441 := Bundle.recover ready fiveMask_ok wiredM11R21S1 5 (by decide) t1441 p131 (by decide +kernel) (by decide +kernel)
lemma q1442 : Good s t1442 := shift hs t1442 35434528770 0x13db0074e500030024280057d7000e00248f00583a001900283e00585e0013003ea80031a5001a003aa1003202001a003e960032040015003efe003333001a003f2f0032ea000100440e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1443 : Good s t1443 := shift hs t1443 35434528801 0x10270074e500030020000057d7000e0024a800583a001900248f00585e0013003ab90031a5001a003ab1003202001a003aa10032040015003f36003333001a003efe0032ea0001003f2f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1444 : Good s t1444 := shift hs t1444 35434528832 0x14260074e5000300249a0057d7000e0028a400583a00190024a800585e0013003ea50031a5001a003eea003202001a003ab100320400150043d7003333001a003f360032ea0001003efe0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1445 : Good s t1445 := shift hs t1445 35434528800 0xd560074e50008000ffc0057d700050010030057fa001c00142600583a000900102700585e00120027b500323f0015001f06003192000a0024d0003290000f001fae0031f4001800249a003202000d002000003204001a0024890032a9000700247500321e000500203f00324800020028a400333300160024a80032ea000d00248f0033b6000d003e7c0016ab0018003ea50012d80017003ab900130d000f003eea0017b80009003ab10013d10013003aa10017f60013003ed30017f4001b003ad60013bb0013003aa300182600140043d700235e0005003f36001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1446 : Good s t1446 := shift hs t1446 35434529793 0x10000074e5000300200c0057d7000e00203f00583a001900245500585e0013003f210031a5001a0036f4003202001a003a5f0032040015003ad6003333001a003aa30032ea0001003ea20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1447 : Good s t1447 := shift hs t1447 35434529824 0x10030074e50003001fae0057d7000e00247500583a001900203f00585e0013003ea90031a5001a003a41003202001a0036f40032040015003ed3003333001a003ad60032ea0001003aa30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1448 : Good s t1448 := shift hs t1448 35434529792 0xd270074e50008000fcd0057d7000500142c0057fa001c00100300583a000900100000585e00120023c300323f0015002386003192000a00249c003290000f0024850031f40018001fae003202000d00200c003204001a0028630032a9000700248900321e00050024e50032480002002475003333001600203f0032ea000d0024550033b6000d003e200016ab0018003ea90012d80017003f2100130d000f003a410017b800090036f40013d10013003a5f0017f60013003ea30017f4001b003acc0013bb0013003ee50018260014003ed300235e0005003ad6001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1449 : Good s t1449 := shift hs t1449 35434529792 0xfb200587b0010000fcd0057d7000a00142c0057fa001800100300583a001700100000585e000a00147000349f00070023c300323f001200232b0031ac001d001fc90031a800030023860031920012001f060031cd0009001f5b0031ba00120024140031a600180028140031a5000d00243b0031db00190024510031f9000200249c003290001e0024850031f4000f001fae003202001600200c00320400100028630032a9000300248900321e000d0024e50032480018002475003333000800203f0032ea000d0024550033b6001d003e200016ab0006003a1000127c0003003a860012fc0006003ea90012d80012003f2100130d0017003ea5001a5b0009003ab90015e2001b003ea8001a8900020036f40013d10002003a5f0017f6000b003ea30017f40001003acc0013bb0003003ee5001826000b003ed300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1450 : Good s t1450 := shift hs t1450 35434530816 0x142c0074e500030024850057d7000e00248900583a00190024e500585e00130043cc0031a5001a003a4b003202001a003ad10032040015003ea3003333001a003acc0032ea0001003ee50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1451 : Good s t1451 := shift hs t1451 35434529792 0xd270074e500020013660057e4001c000fcd0057d7000400142c0057fa001b00100300583a001600100000585e000d00147000349f00150023c300323f000a00232b0031ac000a00238600319200150024140031a6001800243b0031db00050024510031f9000200249c00329000130024850031f40009001fae003202001800200c00320400110028630032a9001400248900321e00020024e5003248000c002475003333000600203f0032ea000b0024550033b6000b003e200016ab00070043cc0016fc0018003ea5001a5b001b003ab90015e20013003ea8001a890014003a4b00139a0018003ad10013970011003a410017b8000e0036f40013d1000b003a5f0017f6000b003ea30017f4001c003acc0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1452 : Good s t1452 := Bundle.recover ready fiveMask_ok wiredM11R12S0 0 (by decide) t1452 q1386 (by decide +kernel) (by decide +kernel)
lemma q1453 : Good s t1453 := Bundle.recover ready fiveMask_ok wiredM11R18S0 50 (by decide) t1453 q567 (by decide +kernel) (by decide +kernel)
lemma q1454 : Good s t1454 := Bundle.recover ready fiveMask_ok wiredM11R21S1 10 (by decide) t1454 q959 (by decide +kernel) (by decide +kernel)
lemma q1455 : Good s t1455 := Bundle.recover ready fiveMask_ok wiredM11R21S1 15 (by decide) t1455 q960 (by decide +kernel) (by decide +kernel)
lemma q1456 : Good s t1456 := shift hs t1456 35434561537 0x10520074e500030024b80057d7000e00200000583a001900242800585e0013003a860031a5001a003a51003202001a003edd0032040015003ab1003333001a003aa10032ea0001003e960033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1457 : Good s t1457 := shift hs t1457 35434561568 0xffc0074e500030024d00057d7000e00249a00583a001900200000585e0013003a100031a5001a003ee6003202001a003a510032040015003eea003333001a003ab10032ea0001003aa10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1458 : Good s t1458 := shift hs t1458 35434561536 0xd1a0074e500080013900057d70005000fcd0057fa001c000ffc00583a000900105200585e001200241000323f0015001fc9003192000a002853003290000f00249c0031f400180024d0003202000d0024b8003204001a0024850032a90007001fae00321e000500200c003248000200249a00333300160020000032ea000d0024280033b6000d0043910016ab0018003a100012d80017003a8600130d000f003ee60017b80009003a510013d10013003edd0017f60013003a410017f4001b0036f40013bb0013003a5f0018260014003eea00235e0005003ab1001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1459 : Good s t1459 := shift hs t1459 35434561536 0xf9300587b00100013900057d7000a000fcd0057fa0018000ffc00583a001700105200585e000a0014d400349f000700241000323f00120023330031ac001d0023e70031a80003001fc90031920012001f030031cd0009001f5f0031ba00120028170031a600180024140031a5000d0024460031db00190024650031f90002002853003290001e00249c0031f4000f0024d000320200160024b800320400100024850032a90003001fae00321e000d00200c003248001800249a00333300080020000032ea000d0024280033b6001d0043910016ab0006003eaf00127c0003003ebc0012fc0006003a100012d80012003a8600130d0017003ec3001a5b0009003af00015e2001b003ea1001a890002003a510013d10002003edd0017f6000b003a410017f400010036f40013bb0003003a5f001826000b003eea00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1460 : Good s t1460 := shift hs t1460 35434562560 0xfcd0074e5000300249c0057d7000e001fae00583a001900200c00585e0013003e5e0031a5001a003ab0003202001a003a6c0032040015003a41003333001a0036f40032ea0001003a5f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1461 : Good s t1461 := shift hs t1461 35434561536 0xd1a0074e5000200133f0057e4001c0013900057d70004000fcd0057fa001b000ffc00583a001600105200585e000d0014d400349f001500241000323f000a0023330031ac000a001fc900319200150028170031a600180024460031db00050024650031f90002002853003290001300249c0031f400090024d000320200180024b800320400110024850032a90014001fae00321e000200200c003248000c00249a00333300060020000032ea000b0024280033b6000b0043910016ab0007003e5e0016fc0018003ec3001a5b001b003af00015e20013003ea1001a890014003ab000139a0018003a6c0013970011003ee60017b8000e003a510013d1000b003edd0017f6000b003a410017f4001c0036f40013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cells25 : List ℕ := [rawCell1600, rawCell1601, rawCell1602, rawCell1603, rawCell1604, rawCell1605, rawCell1606, rawCell1607, rawCell1608, rawCell1609, rawCell1610, rawCell1611, rawCell1612, rawCell1613, rawCell1614, rawCell1615, rawCell1616, rawCell1617, rawCell1618, rawCell1619, rawCell1620, rawCell1621, rawCell1622, rawCell1623, rawCell1624, rawCell1625, rawCell1626, rawCell1627, rawCell1628, rawCell1629, rawCell1630, rawCell1631, rawCell1632, rawCell1633, rawCell1634, rawCell1635, rawCell1636, rawCell1637, rawCell1638, rawCell1639, rawCell1640, rawCell1641, rawCell1642, rawCell1643, rawCell1644, rawCell1645, rawCell1646, rawCell1647, rawCell1648, rawCell1649, rawCell1650, rawCell1651, rawCell1652, rawCell1653, rawCell1654, rawCell1655, rawCell1656, rawCell1657, rawCell1658, rawCell1659, rawCell1660, rawCell1661, rawCell1662, rawCell1663]
def group25 : Short.Bucket s stream stride := ⟨cells25,by decide +kernel,directPush (x:=rawCell1600) (by decide +kernel) q1406 (directPush (x:=rawCell1601) (by decide +kernel) p194 (directPush (x:=rawCell1602) (by decide +kernel) q1407 (directPush (x:=rawCell1603) (by decide +kernel) p195 (directPush (x:=rawCell1604) (by decide +kernel) q1408 (directPush (x:=rawCell1605) (by decide +kernel) q1409 (directPush (x:=rawCell1606) (by decide +kernel) q1410 (directPush (x:=rawCell1607) (by decide +kernel) q1411 (directPush (x:=rawCell1608) (by decide +kernel) p196 (directPush (x:=rawCell1609) (by decide +kernel) q1412 (directPush (x:=rawCell1610) (by decide +kernel) p197 (directPush (x:=rawCell1611) (by decide +kernel) q1413 (directPush (x:=rawCell1612) (by decide +kernel) q1414 (directPush (x:=rawCell1613) (by decide +kernel) p198 (directPush (x:=rawCell1614) (by decide +kernel) q1415 (directPush (x:=rawCell1615) (by decide +kernel) q1416 (directPush (x:=rawCell1616) (by decide +kernel) q1417 (directPush (x:=rawCell1617) (by decide +kernel) q1418 (directPush (x:=rawCell1618) (by decide +kernel) q1419 (directPush (x:=rawCell1619) (by decide +kernel) q1420 (directPush (x:=rawCell1620) (by decide +kernel) q1421 (directPush (x:=rawCell1621) (by decide +kernel) q1422 (directPush (x:=rawCell1622) (by decide +kernel) q1423 (directPush (x:=rawCell1623) (by decide +kernel) q1424 (directPush (x:=rawCell1624) (by decide +kernel) q1425 (directPush (x:=rawCell1625) (by decide +kernel) p199 (directPush (x:=rawCell1626) (by decide +kernel) q1426 (directPush (x:=rawCell1627) (by decide +kernel) q1427 (directPush (x:=rawCell1628) (by decide +kernel) q1428 (directPush (x:=rawCell1629) (by decide +kernel) q1429 (directPush (x:=rawCell1630) (by decide +kernel) q1430 (directPush (x:=rawCell1631) (by decide +kernel) q1431 (directPush (x:=rawCell1632) (by decide +kernel) q1432 (directPush (x:=rawCell1633) (by decide +kernel) q1433 (directPush (x:=rawCell1634) (by decide +kernel) q1434 (directPush (x:=rawCell1635) (by decide +kernel) p200 (directPush (x:=rawCell1636) (by decide +kernel) q1435 (directPush (x:=rawCell1637) (by decide +kernel) p201 (directPush (x:=rawCell1638) (by decide +kernel) q1436 (directPush (x:=rawCell1639) (by decide +kernel) q1437 (directPush (x:=rawCell1640) (by decide +kernel) q1438 (directPush (x:=rawCell1641) (by decide +kernel) q1439 (directPush (x:=rawCell1642) (by decide +kernel) q1440 (directPush (x:=rawCell1643) (by decide +kernel) q1441 (directPush (x:=rawCell1644) (by decide +kernel) q1442 (directPush (x:=rawCell1645) (by decide +kernel) q1443 (directPush (x:=rawCell1646) (by decide +kernel) q1444 (directPush (x:=rawCell1647) (by decide +kernel) q1445 (directPush (x:=rawCell1648) (by decide +kernel) q1446 (directPush (x:=rawCell1649) (by decide +kernel) q1447 (directPush (x:=rawCell1650) (by decide +kernel) q1448 (directPush (x:=rawCell1651) (by decide +kernel) q1449 (directPush (x:=rawCell1652) (by decide +kernel) q1450 (directPush (x:=rawCell1653) (by decide +kernel) q1451 (directPush (x:=rawCell1654) (by decide +kernel) q1452 (directPush (x:=rawCell1655) (by decide +kernel) q1453 (directPush (x:=rawCell1656) (by decide +kernel) q1454 (directPush (x:=rawCell1657) (by decide +kernel) q1455 (directPush (x:=rawCell1658) (by decide +kernel) q1456 (directPush (x:=rawCell1659) (by decide +kernel) q1457 (directPush (x:=rawCell1660) (by decide +kernel) q1458 (directPush (x:=rawCell1661) (by decide +kernel) q1459 (directPush (x:=rawCell1662) (by decide +kernel) q1460 (directPush (x:=rawCell1663) (by decide +kernel) q1461 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q1462 : Good s t1462 := Bundle.recover ready fiveMask_ok wiredM11R12S0 5 (by decide) t1462 q1424 (by decide +kernel) (by decide +kernel)
lemma q1463 : Good s t1463 := Bundle.recover ready fiveMask_ok wiredM11R18S0 55 (by decide) t1463 q575 (by decide +kernel) (by decide +kernel)
lemma q1464 : Good s t1464 := Bundle.recover ready fiveMask_ok wiredM11R21S1 20 (by decide) t1464 q961 (by decide +kernel) (by decide +kernel)
lemma q1465 : Good s t1465 := Bundle.recover ready fiveMask_ok wiredM11R21S1 25 (by decide) t1465 q962 (by decide +kernel) (by decide +kernel)
lemma q1466 : Good s t1466 := shift hs t1466 35434594304 0x13900074e500030028530057d7000e0024d000583a00190024b800585e0013003e9f0031a5001a003f1f003202001a003f030032040015003ee6003333001a003a510032ea0001003edd0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1467 : Good s t1467 := Bundle.recover ready fiveMask_ok wiredM11R18S1 0 (by decide) t1467 q577 (by decide +kernel) (by decide +kernel)
lemma q1468 : Good s t1468 := Bundle.recover ready fiveMask_ok wiredM11R18S1 5 (by decide) t1468 q579 (by decide +kernel) (by decide +kernel)
lemma q1469 : Good s t1469 := Bundle.recover ready fiveMask_ok wiredM11R21S1 30 (by decide) t1469 q963 (by decide +kernel) (by decide +kernel)
lemma q1470 : Good s t1470 := Bundle.recover ready fiveMask_ok wiredM11R21S1 35 (by decide) t1470 p132 (by decide +kernel) (by decide +kernel)
lemma q1471 : Good s t1471 := Bundle.recover ready fiveMask_ok wiredM11R18S1 10 (by decide) t1471 q580 (by decide +kernel) (by decide +kernel)
lemma q1472 : Good s t1472 := Bundle.recover ready fiveMask_ok wiredM11R21S1 40 (by decide) t1472 q966 (by decide +kernel) (by decide +kernel)
lemma q1473 : Good s t1473 := shift hs t1473 35435577345 0x13d30074e500030024650057d7000e0024f000583a001900283800585e0013003eee0031a5001a003af0003202001a003ea10032040015003f2b003333001a003f180032ea00010044220033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1474 : Good s t1474 := shift hs t1474 35435577376 0x14270074e500030024460057d7000e00284100583a00190024f000585e0013003e710031a5001a003ec3003202001a003af000320400150043fc003333001a003f2b0032ea0001003f180033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1475 : Good s t1475 := shift hs t1475 35435577344 0x10120074e5000800133f0057d700050013660057fa001c00142700583a00090013d300585e00120027b100323f001500232b003192000a002817003290000f0024140031f40018002446003202000d002465003204001a0028140032a9000700243b00321e0005002451003248000200284100333300160024f00032ea000d0028380033b6000d00447e0016ab0018003e710012d80017003eee00130d000f003ec30017b80009003af00013d10013003ea10017f60013003ea50017f4001b003ab90013bb0013003ea800182600140043fc00235e0005003f2b001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1476 : Good s t1476 := shift hs t1476 35435577344 0x132a00587b001000133f0057d7000a0013660057fa001800142700583a00170013d300585e000a001a2700349f00070027b100323f00120028340031ac001d0023330031a8000300232b00319200120023810031cd00090023da0031ba00120027cb0031a600180027ed0031a5000d0028800031db00190028820031f90002002817003290001e0024140031f4000f002446003202001600246500320400100028140032a9000300243b00321e000d002451003248001800284100333300080024f00032ea000d0028380033b6001d00447e0016ab0006003e7c00127c0003003efa0012fc0006003e710012d80012003eee00130d00170043d8001a5b0009003f300015e2001b0043a1001a890002003af00013d10002003ea10017f6000b003ea50017f40001003ab90013bb0003003ea8001826000b0043fc00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1477 : Good s t1477 := shift hs t1477 35435578368 0x13660074e500030024140057d7000e00243b00583a001900245100585e00130043ae0031a5001a003a10003202001a003a860032040015003ea5003333001a003ab90032ea0001003ea80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1478 : Good s t1478 := shift hs t1478 35435577344 0x10120074e500020018830057e4001c00133f0057d700040013660057fa001b00142700583a00160013d300585e000d001a2700349f00150027b100323f000a0028340031ac000a00232b00319200150027cb0031a600180028800031db00050028820031f9000200281700329000130024140031f40009002446003202001800246500320400110028140032a9001400243b00321e0002002451003248000c00284100333300060024f00032ea000b0028380033b6000b00447e0016ab00070043ae0016fc00180043d8001a5b001b003f300015e200130043a1001a890014003a1000139a0018003a860013970011003ec30017b8000e003af00013d1000b003ea10017f6000b003ea50017f4001c003ab90013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1479 : Good s t1479 := Bundle.recover ready fiveMask_ok wiredM11R18S1 15 (by decide) t1479 q587 (by decide +kernel) (by decide +kernel)
lemma q1480 : Good s t1480 := Bundle.recover ready fiveMask_ok wiredM11R18S1 20 (by decide) t1480 q588 (by decide +kernel) (by decide +kernel)
lemma q1481 : Good s t1481 := Bundle.recover ready fiveMask_ok wiredM11R18S1 25 (by decide) t1481 q589 (by decide +kernel) (by decide +kernel)
lemma q1482 : Good s t1482 := Bundle.recover ready fiveMask_ok wiredM11R21S1 45 (by decide) t1482 q970 (by decide +kernel) (by decide +kernel)
lemma q1483 : Good s t1483 := shift hs t1483 35435610112 0x133f0074e500030028170057d7000e00244600583a001900246500585e0013003e200031a5001a003eaf003202001a003ebc0032040015003ec3003333001a003af00032ea0001003ea10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1484 : Good s t1484 := Bundle.recover ready fiveMask_ok wiredM11R18S1 30 (by decide) t1484 q596 (by decide +kernel) (by decide +kernel)
lemma q1485 : Good s t1485 := Bundle.recover ready fiveMask_ok wiredM11R18S1 35 (by decide) t1485 q591 (by decide +kernel) (by decide +kernel)
lemma q1486 : Good s t1486 := Bundle.recover ready fiveMask_ok wiredM11R18S1 40 (by decide) t1486 q592 (by decide +kernel) (by decide +kernel)
lemma q1487 : Good s t1487 := Bundle.recover ready fiveMask_ok wiredM11R18S1 45 (by decide) t1487 q593 (by decide +kernel) (by decide +kernel)
lemma q1488 : Good s t1488 := Bundle.recover ready fiveMask_ok wiredM11R21S1 50 (by decide) t1488 p134 (by decide +kernel) (by decide +kernel)
lemma q1489 : Good s t1489 := shift hs t1489 68719478785 0x1afb0074e50003002a310057d7000e002a7700583a0019002da200585e00130043720031a5001a003ee7003202001a004448003204001500446a003333001a0044250032ea00010049c70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1490 : Good s t1490 := Bundle.recover ready fiveMask_ok wiredM11R21S1 55 (by decide) t1490 q840 (by decide +kernel) (by decide +kernel)
lemma q1491 : Good s t1491 := Bundle.recover ready fiveMask_ok wiredM11R21S2 0 (by decide) t1491 q841 (by decide +kernel) (by decide +kernel)
lemma q1492 : Good s t1492 := Bundle.recover ready fiveMask_ok wiredM11R21S2 5 (by decide) t1492 p122 (by decide +kernel) (by decide +kernel)
lemma q1493 : Good s t1493 := Bundle.recover ready fiveMask_ok wiredM11R21S2 10 (by decide) t1493 q844 (by decide +kernel) (by decide +kernel)
lemma q1494 : Good s t1494 := Bundle.recover ready fiveMask_ok wiredM11R21S2 15 (by decide) t1494 q845 (by decide +kernel) (by decide +kernel)
lemma q1495 : Good s t1495 := Bundle.recover ready fiveMask_ok wiredM11R21S2 20 (by decide) t1495 p123 (by decide +kernel) (by decide +kernel)
lemma q1496 : Good s t1496 := Bundle.recover ready fiveMask_ok wiredM11R21S2 25 (by decide) t1496 q848 (by decide +kernel) (by decide +kernel)
lemma q1497 : Good s t1497 := Bundle.recover ready fiveMask_ok wiredM11R21S2 30 (by decide) t1497 q852 (by decide +kernel) (by decide +kernel)
lemma q1498 : Good s t1498 := Bundle.recover ready fiveMask_ok wiredM11R21S2 35 (by decide) t1498 p125 (by decide +kernel) (by decide +kernel)
lemma q1499 : Good s t1499 := Bundle.recover ready fiveMask_ok wiredM11R21S2 40 (by decide) t1499 p59 (by decide +kernel) (by decide +kernel)
lemma q1500 : Good s t1500 := Bundle.recover ready fiveMask_ok wiredM11R21S2 45 (by decide) t1500 q1499 (by decide +kernel) (by decide +kernel)
lemma p202 : Good s v202 := Short.verify (d:=stride) hs stream_ok v202 [(0xbe9141b852d3aaf8cd7b23f0dc74261d800000000000000000000000000000000000000000000000,group22), (0x1dece41b21f43349e8,group23), (0x4f2000000,group24), (0x14356f78eb248af4dec11d5aa8339936400000000000000000000000000000000000000000000000,group25)] (Packet.join (Packet.add 23 q1462 (Packet.add 12 q1463 (Packet.add 28 q1464 (Packet.add 5 q1465 (Packet.add 29 q1466 (Packet.add 16 q1467 (Packet.add 3 q1468 (Packet.add 7 q1469 (Packet.add 9 q1470 (Packet.add 13 q1471 (Packet.add 23 q1472 (Packet.add 1 q1473 (Packet.add 19 q1474 (Packet.add 19 q1475 (Packet.add 17 q1476 (Packet.add 9 q1477 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 29 q1478 (Packet.add 15 q1479 (Packet.add 29 q1480 (Packet.add 4 q1481 (Packet.add 15 q1482 (Packet.add 25 q1483 (Packet.add 15 q1484 (Packet.add 17 q1485 (Packet.add 18 q1486 (Packet.add 12 q1487 (Packet.add 22 q1488 (Packet.add 14 q1489 (Packet.add 21 q1490 (Packet.add 25 q1491 (Packet.add 14 q1492 (Packet.add 1 q1493 (partial_zero s))))))))))))))))) (Packet.add 23 q1494 (Packet.add 8 q1495 (Packet.add 6 q1496 (Packet.add 5 q1497 (Packet.add 29 q1498 (Packet.add 13 q1500 (partial_zero s))))))))) (by decide +kernel)
lemma q1501 : Good s t1501 := Bundle.recover ready fiveMask_ok wiredM11R21S2 50 (by decide) t1501 p128 (by decide +kernel) (by decide +kernel)
lemma q1502 : Good s t1502 := Bundle.recover ready fiveMask_ok wiredM11R18S1 50 (by decide) t1502 p124 (by decide +kernel) (by decide +kernel)
lemma q1503 : Good s t1503 := shift hs t1503 35433578496 0x18e80074e50003002c4c0057d7000e0028d600583a00190028fc00585e0013003ed90031a5001a0044f3003202001a0044b800320400150044a0003333001a003f5a0032ea000100449f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1504 : Good s t1504 := Bundle.recover ready fiveMask_ok wiredM11R18S1 55 (by decide) t1504 q551 (by decide +kernel) (by decide +kernel)
lemma q1505 : Good s t1505 := Bundle.recover ready fiveMask_ok wiredM11R18S2 0 (by decide) t1505 q552 (by decide +kernel) (by decide +kernel)
lemma q1506 : Good s t1506 := Bundle.recover ready fiveMask_ok wiredM11R18S2 5 (by decide) t1506 q553 (by decide +kernel) (by decide +kernel)
lemma q1507 : Good s t1507 := Bundle.recover ready fiveMask_ok wiredM11R18S2 10 (by decide) t1507 q852 (by decide +kernel) (by decide +kernel)
lemma q1508 : Good s t1508 := shift hs t1508 35434528800 0xfad00587b0010000ffc0057d7000a0010030057fa001800142600583a001700102700585e000a00197a00349f00070027b500323f00120023810031ac001d001f030031a80003001f06003192001200239d0031cd0009001fa20031ba00120024460031a6001800243b0031a5000d0028410031db00190024f00031f900020024d0003290001e001fae0031f4000f00249a003202001600200000320400100024890032a9000300247500321e000d00203f00324800180028a400333300080024a80032ea000d00248f0033b6001d003e7c0016ab0006003ec300127c0003003af00012fc0006003ea50012d80012003ab900130d00170043fc001a5b0009003f2b0015e2001b003f18001a890002003ab10013d10002003aa10017f6000b003ed30017f40001003ad60013bb0003003aa3001826000b0043d700235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1509 : Good s t1509 := Bundle.recover ready fiveMask_ok wiredM11R18S2 15 (by decide) t1509 q578 (by decide +kernel) (by decide +kernel)
lemma q1510 : Good s t1510 := Bundle.recover ready fiveMask_ok wiredM11R21S2 55 (by decide) t1510 p133 (by decide +kernel) (by decide +kernel)
lemma q1511 : Good s t1511 := Bundle.recover ready fiveMask_ok wiredM11R21S3 0 (by decide) t1511 p124 (by decide +kernel) (by decide +kernel)
lemma p203 : Good s v203 := Short.verify (d:=stride) hs stream_ok v203 [(0xc422776ead8274b4e461bb6e9a5e6d0a800000000000000000000000000000000000000000000000,group22), (0x138704cc5684f5e31d,group23), (0x1ce000000,group24), (0x6ed3d6e2cfb109622a6bec6a213dac58000000000000000000000000000000000000000000000000,group25)] (Packet.join (Packet.join (Packet.add 9 q1501 (Packet.add 22 q1502 (Packet.add 30 q1503 (Packet.add 8 q1504 (Packet.add 16 q1505 (Packet.add 4 q1506 (Packet.add 12 q1507 (Packet.add 10 q1508 (Packet.add 22 q1462 (Packet.add 27 q1463 (Packet.add 27 q1464 (Packet.add 26 q1465 (Packet.add 10 q1466 (Packet.add 17 q1467 (Packet.add 3 q1509 (Packet.add 27 q1468 (partial_zero s))))))))))))))))) (Packet.add 5 q1469 (Packet.add 30 q1470 (Packet.add 12 q1471 (Packet.add 18 q1472 (Packet.add 2 q1510 (Packet.add 7 q1473 (Packet.add 9 q1474 (Packet.add 9 q1475 (Packet.add 26 q1476 (Packet.add 1 q1477 (Packet.add 17 q1478 (Packet.add 12 q1479 (Packet.add 17 q1480 (Packet.add 28 q1481 (Packet.add 12 q1482 (Packet.add 20 q1483 (partial_zero s)))))))))))))))))) (Packet.join (Packet.add 12 q1484 (Packet.add 26 q1485 (Packet.add 2 q1486 (Packet.add 22 q1487 (Packet.add 30 q1488 (Packet.add 14 q1489 (Packet.add 1 q1490 (Packet.add 18 q1491 (Packet.add 18 q1492 (Packet.add 22 q1493 (Packet.add 26 q1494 (Packet.add 13 q1495 (Packet.add 9 q1496 (Packet.add 1 q1511 (Packet.add 21 q1497 (Packet.add 9 q1498 (partial_zero s))))))))))))))))) (Packet.add 13 q1500 (Packet.add 10 p202 (partial_zero s))))) (by decide +kernel)
lemma q1512 : Good s t1512 := Bundle.recover ready fiveMask_ok wiredM11R15S0 10 (by decide) t1512 p109 (by decide +kernel) (by decide +kernel)
lemma q1513 : Good s t1513 := Bundle.recover ready fiveMask_ok wiredM11R21S3 5 (by decide) t1513 p83 (by decide +kernel) (by decide +kernel)
lemma q1514 : Good s t1514 := shift hs t1514 35433480195 0x18f60074e500030028880057d7000e0028e500583a0019002c1e00585e0013003ea20031a5001a003fbb003202001a00446d0032040015004505003333001a0044f50032ea0001004a590033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1515 : Good s t1515 := shift hs t1515 35433480226 0x158e0074e500030025070057d7000e0028c500583a00190028e500585e0013003aa30031a5001a003f95003202001a003fbb00320400150044d6003333001a0045050032ea00010044f50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1516 : Good s t1516 := shift hs t1516 35433480257 0x14eb0074e500030025500057d7000e00291300583a00190028c500585e0013003ad60031a5001a003f85003202001a003f950032040015004514003333001a0044d60032ea00010045050033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1517 : Good s t1517 := shift hs t1517 35433480288 0x19180074e500030028d50057d7000e002c6700583a001900291300585e0013003ed30031a5001a00449d003202001a003f850032040015004a6c003333001a0045140032ea00010044d60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1518 : Good s t1518 := shift hs t1518 35433480256 0x10d90074e500080014630057d700050014320057fa001c00191800583a00090014eb00585e0012002b8000323f0015002441003192000a00288f003290000f0024cc0031f400180028d5003202000d002550003204001a0028ad0032a900070028aa00321e00050025260032480002002c6700333300160029130032ea000d0028c50033b6000d003ec30016ab0018003ed30012d80017003ad600130d000f00449d0017b80009003f850013d10013003f950017f600130044920017f4001b003fb20013bb0013003fa40018260014004a6c00235e0005004514001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1519 : Good s t1519 := shift hs t1519 35433480256 0x141c00587b00100014630057d7000a0014320057fa001800191800583a00170014eb00585e000a001e6200349f0007002b8000323f001200239d0031ac001d0024070031a8000300244100319200120028180031cd00090024830031ba001200249a0031a600180024750031a5000d0028a40031db00190024a80031f9000200288f003290001e0024cc0031f4000f0028d5003202001600255000320400100028ad0032a900030028aa00321e000d0025260032480018002c6700333300080029130032ea000d0028c50033b6001d003ec30016ab0006003eea00127c0003003ab10012fc0006003ed30012d80012003ad600130d00170043d7001a5b0009003f360015e2001b003efe001a890002003f850013d10002003f950017f6000b0044920017f40001003fb20013bb0003003fa4001826000b004a6c00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1520 : Good s t1520 := shift hs t1520 35433481218 0x14ac0074e500030024dd0057d7000e00250500583a001900285b00585e0013003ee50031a5001a003b27003202001a003f580032040015003fa4003333001a003f860032ea00010044380033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1521 : Good s t1521 := shift hs t1521 35433481280 0x14320074e500030024cc0057d7000e0028aa00583a001900252600585e0013003ea30031a5001a003f59003202001a003b5d0032040015004492003333001a003fb20032ea0001003fa40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1522 : Good s t1522 := shift hs t1522 35433481248 0xd840074e5000800109b0057d700050014a80057fa001c00143200583a000900110c00585e001200280b00323f00150024a3003192000a0025a2003290000f00252e0031f400180024cc003202000d00210c003204001a0028fa0032a900070028ad00321e000500258000324800020028aa00333300160025260032ea000d0025050033b6000d003a100016ab0018003ea30012d80017003acc00130d000f003f590017b80009003b5d0013d10013003b270017f6001300446e0017f4001b003fb70013bb0013003f8e001826001400449200235e0005003fb2001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
