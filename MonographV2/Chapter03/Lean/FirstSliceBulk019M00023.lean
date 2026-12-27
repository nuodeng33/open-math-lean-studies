module
public import FirstSliceBulk019M00022
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
def rawCell3412 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 223)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3107 : ℕ := Short.expand stream stride rawCell3412
def rawCell3413 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 224)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3108 : ℕ := Short.expand stream stride rawCell3413
def rawCell3414 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 225)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3109 : ℕ := Short.expand stream stride rawCell3414
def rawCell3415 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 244)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3110 : ℕ := Short.expand stream stride rawCell3415
def rawCell3416 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 226)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3111 : ℕ := Short.expand stream stride rawCell3416
def rawCell3417 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 227)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3112 : ℕ := Short.expand stream stride rawCell3417
def rawCell3418 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 247)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3113 : ℕ := Short.expand stream stride rawCell3418
def rawCell3419 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 297)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3114 : ℕ := Short.expand stream stride rawCell3419
def rawCell3420 : ℕ := by
  run_tac
    let w := short (thin 10 0x1e740180e4ae0a29721312cd64f5d4d021aa2542a777ae883f509b86a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3115 : ℕ := Short.expand stream stride rawCell3420
def rawCell3421 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 233)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3116 : ℕ := Short.expand stream stride rawCell3421
def rawCell3422 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 236)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3117 : ℕ := Short.expand stream stride rawCell3422
def rawCell3423 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 238)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3118 : ℕ := Short.expand stream stride rawCell3423
def rawCell3424 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 249)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3119 : ℕ := Short.expand stream stride rawCell3424
def rawCell3425 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 252)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3120 : ℕ := Short.expand stream stride rawCell3425
def rawCell3426 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 254)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3121 : ℕ := Short.expand stream stride rawCell3426
def rawCell3427 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 256)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3122 : ℕ := Short.expand stream stride rawCell3427
def rawCell3428 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 259)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3123 : ℕ := Short.expand stream stride rawCell3428
def rawCell3429 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 301)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3124 : ℕ := Short.expand stream stride rawCell3429
def rawCell3430 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 261)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3125 : ℕ := Short.expand stream stride rawCell3430
def rawCell3431 : ℕ := by
  run_tac
    let w := short (thin 10 0xa1401c2400e97c03331c04e400ad1c121a36242ae60869cf100bb7201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3126 : ℕ := Short.expand stream stride rawCell3431
def rawCell3432 : ℕ := by
  run_tac
    let w := short (thin 10 0x9b401c1b00e9860332f804e418ad1ae21a38242ae92869cc100b9e201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3127 : ℕ := Short.expand stream stride rawCell3432
def rawCell3433 : ℕ := by
  run_tac
    let w := short (thin 28 0x1750104ac0149840e1b580926d024e46056614054a100f8180312a20360d80d4c500795700b06800a9f00b4c300d97c01a4188608cd0bc8314f6d74126b884ce0909b62a1b3524266ba85296502ba4a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3128 : ℕ := Short.expand stream stride rawCell3433
def rawCell3434 : ℕ := by
  run_tac
    let w := short (thin 40 0x37e0204ac0289840c1b581726d014a3001dc8c094b881d99000730a04a9f804cd20127e9030fc003649c0cc2780294203d03003e5440b41b01098a0072ae0360d00c53e00898601b2f80748310310120389428c46684a418abb5a2092d443653c808d71011c120b6c54026a480cd7505d2ca01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3129 : ℕ := Short.expand stream stride rawCell3434
def rawCell3435 : ℕ := by
  run_tac
    let w := short (thin 10 0xa0801c1500e84a0332d404c9ed0d4d595a2e942a6ba868cc900b78201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3130 : ℕ := Short.expand stream stride rawCell3435
def rawCell3436 : ℕ := by
  run_tac
    let w := short (thin 10 0x6e401b6d00e83403309404e554ad4cf15a9ab2aa6a4868d7500999201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3131 : ℕ := Short.expand stream stride rawCell3436
def rawCell3437 : ℕ := by
  run_tac
    let w := short (thin 10 0x98401c0c00e95703306804ca310d175a1a99e2aad8a868d49009aea01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3132 : ℕ := Short.expand stream stride rawCell3437
def rawCell3438 : ℕ := by
  run_tac
    let w := short (thin 28 0xe701031c0149540e1308091b9024b960566d40541780f83f031030035b680d4d380798a00b10e00a55c0b41a00d84a01afb2560a310bcaa94f2eb41333c54e6aca9b6f21b3834266fe851b15029a9201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3133 : ℕ := Short.expand stream stride rawCell3438
def rawCell3439 : ℕ := by
  run_tac
    let w := short (thin 10 0x9ec01c2580e8870332e604cf690d4eb95a37942a706868dfd00b6da01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3134 : ℕ := Short.expand stream stride rawCell3439
def rawCell3440 : ℕ := by
  run_tac
    let w := short (thin 10 0x95401c1f80e98a03310e04cb7d0d166a1a9d72aadbc868e0d009bfa01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3135 : ℕ := Short.expand stream stride rawCell3440
def rawCell3441 : ℕ := by
  run_tac
    let w := short (thin 28 0x18c0104e2014de80e12a80927b024c88054092554c780f99403107e03612c0d5498079a700b3a600a6280b44380d97301a520860b7d0b9ed20f2cd4133ae54cde509c5d21b5fb42706c851b79029c1a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3136 : ℕ := Short.expand stream stride rawCell3441
def rawCell3442 : ℕ := by
  run_tac
    let w := short (thin 40 0x3e00204e2028de80c12a81727b01480a01d9100951a01da740060492ca6d404d350128020312be035f600cc1000298f03d32803e0fc0b425810a9300734e03674c0c4c500888701b2e6074a410343b94394728c5be848f690b9462099552b64f680a75ca11bca0b8ba402bf680e0d905b6f201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3137 : ℕ := Short.expand stream stride rawCell3442
def rawCell3443 : ℕ := by
  run_tac
    let w := short (thin 10 0xde801cca00e9a70333a604e19d0d2c9a1a59b42b1748697ed00c1b201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3138 : ℕ := Short.expand stream stride rawCell3443
def rawCell3444 : ℕ := by
  run_tac
    let w := short (thin 35 0x3180089440e13880437a0364aa0589ec06a028156440154680280925ac010187d800b04000a63c09cca00983f031096046a4c0a4d38029d301931401a21c05cb980b29040f0ce860a310dcaa95327b428b2686166d08966a0e9d72966f282e2e90e2fda01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3139 : ℕ := Short.expand stream stride rawCell3444
def rawCell3445 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 355)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3140 : ℕ := Short.expand stream stride rawCell3445
def rawCell3446 : ℕ := by
  run_tac
    let w := short (thin 10 0x9e001cac80e8480332de04e144ad184a1a6ed42a704868d8900b6a201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3141 : ℕ := Short.expand stream stride rawCell3446
def rawCell3447 : ℕ := by
  run_tac
    let w := short (thin 10 0x6b401c1900e83603309004cfe0ad18921a30942a6b8868e09009b1201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3142 : ℕ := Short.expand stream stride rawCell3447
def rawCell3448 : ℕ := by
  run_tac
    let w := short (thin 10 0x95801ca100e95103306c04e0acad34da1a31242adae868d71009c1201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3143 : ℕ := Short.expand stream stride rawCell3448
def rawCell3449 : ℕ := by
  run_tac
    let w := short (thin 28 0xe001049c0146380e12b0091ad024b740561d8054ba00f82f0312840360c80d41f80781800adb400a5440b41b00d84801a4788620acab9fc14f69b41262484cc2509975a1b99e2a7356551b5d029ae201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3144 : ℕ := Short.expand stream stride rawCell3449
def rawCell3450 : ℕ := by
  run_tac
    let w := short (thin 40 0x27502049c0286380c12b0171ad0147de01d6e80942301d98b0070ec04a64004c4a8127c4030cc6035fa40cb5580297403d05e03e5080b41901083f007030035b680c4a880883601b0900748f103107a038a728d056548fe0ab9012098942b713e508c4901184a0b2eb40333c50e6aca5b6ba01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3145 : ℕ := Short.expand stream stride rawCell3450
def rawCell3451 : ℕ := by
  run_tac
    let w := short (thin 10 0x6e801c2700e6da03305404e51cad4c615a37742b33c56a6aca0974a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3146 : ℕ := Short.expand stream stride rawCell3451
def rawCell3452 : ℕ := by
  run_tac
    let w := short (thin 10 0x63801c1780e818032db404e1dcad15ca1a98c2aa5d686a678a0cd5941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3147 : ℕ := Short.expand stream stride rawCell3452
def rawCell3453 : ℕ := by
  run_tac
    let w := short (thin 28 0xec0104b60149c40e0c70091ba0249420569d0054d980f98f03105e0361380d4ca00783f00b09600a0600b36d00d82a01a4ce8621dcabca394f2b941331854cddd09966a1b9d72a66f2850bad02ccf141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3148 : ℕ := Short.expand stream stride rawCell3453
def rawCell3454 : ℕ := by
  run_tac
    let w := short (thin 40 0x2d20204b60289c40c0c70171ba01454e01d2840948b81da710074e804a1d804cb18127f703100403598c0cb560029b303d31e03e0bc0b42701099400707e03612c0c40c0086da01b05407499d0346a1439ac28d0ee54a51cabc159493f82b70a250a630a11bba0b2cd4033ae50cde505975a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3149 : ℕ := Short.expand stream stride rawCell3454
def rawCell3455 : ℕ := by
  run_tac
    let w := short (thin 10 0x9c401cc780e83f03309604d1850d273a1a52342a59a86a75ca09bca01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3150 : ℕ := Short.expand stream stride rawCell3455
def rawCell3456 : ℕ := by
  run_tac
    let w := short (thin 35 0x1d800863c0e12d80427103631c0586e8069538154a101522e02a9d00abfb81866300ad5800a6cc09cc780982f03109c0466500a41f80284b019030019b6805c1500b26740e8c28620acad9fc1538512a89ce86148d0895ca0e98c2966ee82cb350e4eb941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3151 : ℕ := Short.expand stream stride rawCell3456
def rawCell3457 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 367)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3152 : ℕ := Short.expand stream stride rawCell3457
def rawCell3458 : ℕ := by
  run_tac
    let w := short (thin 10 0x9f801cbb80e8320332b204e6b0ad1a6a1a76742a624868c2500b76a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3153 : ℕ := Short.expand stream stride rawCell3458
def rawCell3459 : ℕ := by
  run_tac
    let w := short (thin 10 0x93801cba00e94203306404e350ad36c21a34d42ad36868c4900984a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3154 : ℕ := Short.expand stream stride rawCell3459
def rawCell3460 : ℕ := by
  run_tac
    let w := short (thin 28 0x1710106b401496c0e12700927e024ba80569c40554f80f9b30312e80365dc0d4c780782f00b09c00a5080b41900d95901af4c862350abcd614f6d841269a84dd9d0995ca1b98c2a66ee851a6d02989201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3155 : ℕ := Short.expand stream stride rawCell3460
def rawCell3461 : ℕ := by
  run_tac
    let w := short (thin 40 0x3e60206b402896c0c12701727e0147b001d7500951f81d0269474e204a62c04d1e812978030fee035f100cc05802a9f03d36603e5d00b4bb81098f00705e0361380c4a100883201b2b2075e990319fa0337240d1a854a6b0ab907a098a72b64ec808d35013b3a0b2b940331850cddd05b4da01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3156 : ℕ := Short.expand stream stride rawCell3461
def rawCell3462 : ℕ := by
  run_tac
    let w := short (thin 10 0x96c01cd980e82f03309c04d0c10d27421a50042a57286a630a09bba01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3157 : ℕ := Short.expand stream stride rawCell3462
def rawCell3463 : ℕ := by
  run_tac
    let w := short (thin 35 0x2e20089200e1ad00425b03649c0589f8069ec0155d401547e02a9c40acbc0187c400b01600aa7c09cd98099740312ee04663c0a41780284e01928401a0c805cac80b7a640e86086083d0dc539532764289d086140108b6c20e34d416ece82cae50e4c6141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3158 : ℕ := Short.expand stream stride rawCell3463
def rawCell3464 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 374)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3159 : ℕ := Short.expand stream stride rawCell3464
def rawCell3465 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 375)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3160 : ℕ := Short.expand stream stride rawCell3465
def rawCell3466 : ℕ := by
  run_tac
    let w := short (thin 10 0xd6801d4f80e9740332ee04d2bd0d45ca1a89042adb0868d3500bb3a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3161 : ℕ := Short.expand stream stride rawCell3466
def rawCell3467 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 377)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3162 : ℕ := Short.expand stream stride rawCell3467
def rawCell3468 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 423)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3163 : ℕ := Short.expand stream stride rawCell3468
def rawCell3469 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 378)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3164 : ℕ := Short.expand stream stride rawCell3469
def rawCell3470 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 379)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3165 : ℕ := Short.expand stream stride rawCell3470
def rawCell3471 : ℕ := by
  run_tac
    let w := short (thin 10 0x96401bf980e82903328604c8690d44f95a22d42a53c868bb100b48a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3166 : ℕ := Short.expand stream stride rawCell3471
def rawCell3472 : ℕ := by
  run_tac
    let w := short (thin 10 0x65001b5580e84f03305204e310ad44a15a89f2aa5a8868a7900976201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3167 : ℕ := Short.expand stream stride rawCell3472
def rawCell3473 : ℕ := by
  run_tac
    let w := short (thin 10 0x90001bf480e92703309e04c78d0d10121a8942aad68868b510094f201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3168 : ℕ := Short.expand stream stride rawCell3473
def rawCell3474 : ℕ := by
  run_tac
    let w := short (thin 28 0xdb0102f401460c0e120009194024b38056108053e200f663030fd2035aac0d3ec0077e000ad9600a49c0b42780d82901a3aa86078d0bc6214f20241312854e27ca9919a1b9062a7200551ad10296a201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3169 : ℕ := Short.expand stream stride rawCell3474
def rawCell3475 : ℕ := by
  run_tac
    let w := short (thin 40 0x2700202f402860c0c1200171940147a801d670094c901d84600708404a5c404c348127ba030fbc0364cc0cc0a8027c403ccc603dfa40b3558107d8006fc0035b2c0c49380884f01b0520747550310620389e28c3c684a310abb2a2092c043651480a250a144f94b23340320c50e400a5b5a201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3170 : ℕ := Short.expand stream stride rawCell3475
def rawCell3476 : ℕ := by
  run_tac
    let w := short (thin 10 0x68001b5600e6cb03301404c9c10d1fc15a8512ab20c56a400a093d201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3171 : ℕ := Short.expand stream stride rawCell3476
def rawCell3477 : ℕ := by
  run_tac
    let w := short (thin 10 0x60c01b3180e7e0032d9604c67d0d41595a3f82aa46686a418a0c80141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3172 : ℕ := Short.expand stream stride rawCell3477
def rawCell3478 : ℕ := by
  run_tac
    let w := short (thin 28 0xe401031e0149440e0c18091a00248d00568d0053fb80f802030cc6035ab00d4af8077d800b040009f800b36580d80a01a38e86067d0b93820f82b2927f054e144a994621b9552a64f68508cd02c83141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3173 : ℕ := Short.expand stream stride rawCell3478
def rawCell3479 : ℕ := by
  run_tac
    let w := short (thin 40 0x2cd02031e0289440c0c18171a001452e01d1a00951701d91700746804a10804c510127db031268035f780cbf70027f703d00403d98c0b35601095f006fb00360800c3f00086cb01b01407471d033ec94384d28c33e8489c10b8f1a098c42b6434808fe0a142894b28c4032aa50c9ed05919a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3174 : ℕ := Short.expand stream stride rawCell3479
def rawCell3480 : ℕ := by
  run_tac
    let w := short (thin 10 0x94401c0100e7d803304004dcdd0d43b95a9472aa51886a554a093da01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3175 : ℕ := Short.expand stream stride rawCell3480
def rawCell3481 : ℕ := by
  run_tac
    let w := short (thin 35 0x1c800895c0e0c78042510363060586800694b81546801545c02a8d00abed8187de00afdc009fdc09c01009663030d5804657c0a3ec002820018fc0019b2c05c0500b1c740ee6e86078d0dc6215321a4290ee56251ca8c1594e3f82970a252ca310e4aa941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3176 : ℕ := Short.expand stream stride rawCell3481
def rawCell3482 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 391)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3177 : ℕ := Short.expand stream stride rawCell3482
def rawCell3483 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 392)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3178 : ℕ := Short.expand stream stride rawCell3483
def rawCell3484 : ℕ := by
  run_tac
    let w := short (thin 10 0x65c01c0580e6ab032fe604e134ad45395a27642b12856a27ca0916a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3179 : ℕ := Short.expand stream stride rawCell3484
def rawCell3485 : ℕ := by
  run_tac
    let w := short (thin 10 0x5e801be200e7e9032d5604df64ad107a1a8a72aa40486a250a0c4f941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3180 : ℕ := Short.expand stream stride rawCell3485
def rawCell3486 : ℕ := by
  run_tac
    let w := short (thin 28 0xde01049001463c0e0bd00919702488a05645c054bc00f7f7030f8803602c0d40100766300ad58009fa40b35580d7f301abbe861f64abc2694f20f41314e54c9d909c1595b3f82a70a255080902c4a141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3181 : ℕ := Short.expand stream stride rawCell3486
def rawCell3487 : ℕ := by
  run_tac
    let w := short (thin 40 0x2b402049002863c0c0bd01719701452601d114094cd01da3f00722e04a11804c4601290e030fb6035ee80cbf580297803cfee03df100b405810802006cc6035ab00c3f48086ab01afe607577d0311e20321040cfb254a134ab90620989e2b640280a29ca113b20b82b2827f050e144a5901201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3182 : ℕ := Short.expand stream stride rawCell3487
def rawCell3488 : ℕ := by
  run_tac
    let w := short (thin 10 0x63c01bfb80e663032d5804ca410d46a15a9ac2ab056568fe0a0c28941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3183 : ℕ := Short.expand stream stride rawCell3488
def rawCell3489 : ℕ := by
  run_tac
    let w := short (thin 35 0x1bc0088f00e12400418f0362f405865c0694981544501533402a45c0ac870187ba00afd600a5e009bfb8097c40310160460080a3318026ac018fd2019aac05bf980b5df40e5208608310dc4f1532014291a85626b0a8907a0e8a72964ec82e0acae1fc141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3184 : ℕ := Short.expand stream stride rawCell3489
def rawCell3490 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 399)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3185 : ℕ := Short.expand stream stride rawCell3490
def rawCell3491 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 400)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3186 : ℕ := Short.expand stream stride rawCell3491
def rawCell3492 : ℕ := by
  run_tac
    let w := short (thin 10 0x92001cbc00e7c403301604c99d0d19fa1a37242a41e86a29ca093b201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3187 : ℕ := Short.expand stream stride rawCell3492
def rawCell3493 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 402)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3188 : ℕ := Short.expand stream stride rawCell3493
def rawCell3494 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 403)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3189 : ℕ := Short.expand stream stride rawCell3494
def rawCell3495 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 404)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3190 : ℕ := Short.expand stream stride rawCell3495
def rawCell3496 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 405)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3191 : ℕ := Short.expand stream stride rawCell3496
def rawCell3497 : ℕ := by
  run_tac
    let w := short (thin 10 0x99401bf580e81503328a04ca210d44f15a20142a580868a2900b22201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3192 : ℕ := Short.expand stream stride rawCell3497
def rawCell3498 : ℕ := by
  run_tac
    let w := short (thin 10 0x8ec01bdd00e93303302a04c7e50d10621a89e2aaca8868b0100945201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3193 : ℕ := Short.expand stream stride rawCell3498
def rawCell3499 : ℕ := by
  run_tac
    let w := short (thin 28 0x17301047801495c0e11d809265024b440568b80548700f7db030f74035fac0d49a0077de00afdc00a4cc0b40a80d94501ad788607e50b94420f20c41313c54c805098f1a1b8c42a643485195102960201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3194 : ℕ := Short.expand stream stride rawCell3499
def rawCell3500 : ℕ := by
  run_tac
    let w := short (thin 40 0x45502047802895c0c11d8172650147da01d6880901c4bd99a00745c04a64804d218129160312b40366580ccb400290e03cfb603dee80b3f5810934006fbc035fb80c49980881501b28a075af1030eaa0325140c3f2848a210bb99a093d3436cda80a278a1100a0b1e340318850c86905b2a201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3195 : ℕ := Short.expand stream stride rawCell3500
def rawCell3501 : ℕ := by
  run_tac
    let w := short (thin 10 0x95c01bed80e7de032fdc04dba50d3ec95a84d2aa3c686a310a090d201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3196 : ℕ := Short.expand stream stride rawCell3501
def rawCell3502 : ℕ := by
  run_tac
    let w := short (thin 35 0x2e6008ddc0e11e004257036476058994069f68155a20140712aa8b80ac8b01899600b2d000a43809bed8097ba030fd60464d00a3ef0027ee01926601a05405ca280b6bc40edd2861ccd0d9e9a1366d428fb2562134a890620e89e29640282c78d0e462141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3197 : ℕ := Short.expand stream stride rawCell3502
def rawCell3503 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 411)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3198 : ℕ := Short.expand stream stride rawCell3503
def rawCell3504 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 412)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3199 : ℕ := Short.expand stream stride rawCell3504
def rawCell3505 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 413)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3200 : ℕ := Short.expand stream stride rawCell3505
def rawCell3506 : ℕ := by
  run_tac
    let w := short (thin 10 0x8f001c8700e7ba032fd604c71d0d11e21a21042a41886a278a0900a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3201 : ℕ := Short.expand stream stride rawCell3506
def rawCell3507 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 415)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3202 : ℕ := Short.expand stream stride rawCell3507
def rawCell3508 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 416)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3203 : ℕ := Short.expand stream stride rawCell3508
def rawCell3509 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 417)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3204 : ℕ := Short.expand stream stride rawCell3509
def rawCell3510 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 418)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3205 : ℕ := Short.expand stream stride rawCell3510
def rawCell3511 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 419)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3206 : ℕ := Short.expand stream stride rawCell3511
def rawCell3512 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 420)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3207 : ℕ := Short.expand stream stride rawCell3512
def rawCell3513 : ℕ := by
  run_tac
    let w := short (thin 10 0xddc01c8b00e9960332d004e1e90d0eaa1a25142ae66868f4d00b36a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3208 : ℕ := Short.expand stream stride rawCell3513
def rawCell3514 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 425)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3209 : ℕ := Short.expand stream stride rawCell3514
def rawCell3515 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 431)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3210 : ℕ := Short.expand stream stride rawCell3515
def rawCell3516 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 435)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3211 : ℕ := Short.expand stream stride rawCell3516
def rawCell3517 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 438)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3212 : ℕ := Short.expand stream stride rawCell3517
def rawCell3518 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 442)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3213 : ℕ := Short.expand stream stride rawCell3518
def rawCell3519 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 456)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3214 : ℕ := Short.expand stream stride rawCell3519
def rawCell3520 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 459)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3215 : ℕ := Short.expand stream stride rawCell3520
def rawCell3521 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 462)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3216 : ℕ := Short.expand stream stride rawCell3521
def rawCell3522 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 464)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3217 : ℕ := Short.expand stream stride rawCell3522
def rawCell3523 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 467)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3218 : ℕ := Short.expand stream stride rawCell3523
def rawCell3524 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 470)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3219 : ℕ := Short.expand stream stride rawCell3524
def rawCell3525 : ℕ := by
  run_tac
    let w := short (thin 10 0xc7401c6900e90603342804c3c50d0fe21a5c842acb68699f900cdb201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3220 : ℕ := Short.expand stream stride rawCell3525
def rawCell3526 : ℕ := by
  run_tac
    let w := short (thin 10 0x8d801bd680e8ec03320c04de14ad0d821a1fc42acc886996d00b3f201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3221 : ℕ := Short.expand stream stride rawCell3526
def rawCell3527 : ℕ := by
  run_tac
    let w := short (thin 10 0x8f801bd700e8ff0331d804df18ad0f021a1b042ad2c86999100b2da01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3222 : ℕ := Short.expand stream stride rawCell3527
def rawCell3528 : ℕ := by
  run_tac
    let w := short (thin 10 0xc7801c5900ea020331fe04c44d0d30321a1e042b316869a5900b32201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3223 : ℕ := Short.expand stream stride rawCell3528
def rawCell3529 : ℕ := by
  run_tac
    let w := short (thin 28 0x14901041e0148780e18f00923e024dee055c600545a80f768031164035eb80d4880078b900af4c00a8080b47f80d8ec01a11c86044d0bbe314f6064123c084c6c109af7a1b2574263fa85262d02b4b201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3224 : ℕ := Short.expand stream stride rawCell3529
def rawCell3530 : ℕ := by
  run_tac
    let w := short (thin 40 0x1b802041e0288780c18f01723e0149d001dbdc0937d01d716006e3004a1bc04bb201274a030e620363080cbcf0028b503ced003e2c80b3d7010910007172035e980c5010088ff01b1d80742390307c20377328c226849f18abaeaa091d4436308808781010d820b5ef4024ae80c7f505cc5a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3225 : ℕ := Short.expand stream stride rawCell3530
def rawCell3531 : ℕ := by
  run_tac
    let w := short (thin 10 0x88001b9e80e77f03318a04c4110d3f195a10d42a3fa86885500adba01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3226 : ℕ := Short.expand stream stride rawCell3531
def rawCell3532 : ℕ := by
  run_tac
    let w := short (thin 10 0x59001b1380e7a6032efe04de34ad43015a7e32aa4ae8687f50090aa01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3227 : ℕ := Short.expand stream stride rawCell3532
def rawCell3533 : ℕ := by
  run_tac
    let w := short (thin 10 0x87801bb400e8b9032f4c04c5310d0c8a1a8602aabde86895d008fea01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3228 : ℕ := Short.expand stream stride rawCell3533
def rawCell3534 : ℕ := by
  run_tac
    let w := short (thin 28 0xb601029a01485c0e10f009164024ada055d2c053fe80f7cb030ed003589c0d4a000791000b01800a2e40b3d300d77f01ad605605310bbc694f1914130c054df8ca9b1421b2844263e48517bd0292ba01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3229 : ℕ := Short.expand stream stride rawCell3534
def rawCell3535 : ℕ := by
  run_tac
    let w := short (thin 40 0x11502029a02885c0c10f01716401472601d5b4092c401d5af006e96049c6004af80125cd030e4a035cc40cb078027fd03cf9603dda00b3138109400072200360300c45c8087a601aefe075ac0a33609432d128c298849e34ab889a097c62b6f0a50a180a13f194b62840250880c7c905af7a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3230 : ℕ := Short.expand stream stride rawCell3535
def rawCell3536 : ℕ := by
  run_tac
    let w := short (thin 10 0x8b001beb80e80c0331a004cf290d48815a31442a5088687c900ad0a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3231 : ℕ := Short.expand stream stride rawCell3536
def rawCell3537 : ℕ := by
  run_tac
    let w := short (thin 10 0x85c01be580e91003301804c8850d112a1a9102aac50868a11008f9201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3232 : ℕ := Short.expand stream stride rawCell3537
def rawCell3538 : ℕ := by
  run_tac
    let w := short (thin 28 0x13c01040e014c000e10b80922c024c020564800549a80f93e030f96035f5c0d52900794000b29600a4400b40600d8d001a4948608850b9e520f22541322054cc5109bcda1b4d8426e428518a102942201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3233 : ℕ := Short.expand stream stride rawCell3538
def rawCell3539 : ℕ := by
  run_tac
    let w := short (thin 40 0x1c502040e028c000c10b81722c01473801d8040936a81d7d4007240049d2c04baf81277e0311da035c940cbab00293503d27c03df2c0b3eb810a5200728003652c0c48800880c01b1a0074929033c19438fb28c442848f290b8a620978d2b620880a440a118a20b79b4029b080dc8505b14201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3234 : ℕ := Short.expand stream stride rawCell3539
def rawCell3540 : ℕ := by
  run_tac
    let w := short (thin 10 0xc0001c9f00e94003329604e0890d28fa1a52c42af3686936100b90a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3235 : ℕ := Short.expand stream stride rawCell3540
def rawCell3541 : ℕ := by
  run_tac
    let w := short (thin 35 0x27800877c0e10380430003642e0588b0069ce015601014daa02a4800abbf01872500aeac00a4d409c9f0097cb030fae0469480a4a000294b01922001a03005c6800b24a40f0448605310dbc6953104428a3e8614b108912a0e91029662882de6d0e26c201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3236 : ℕ := Short.expand stream stride rawCell3541
def rawCell3542 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 506)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3237 : ℕ := Short.expand stream stride rawCell3542
def rawCell3543 : ℕ := by
  run_tac
    let w := short (thin 10 0x85401c5700e7ad0331a404daf4ad0de21a5a942a3608687f100ae4201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3238 : ℕ := Short.expand stream stride rawCell3543
def rawCell3544 : ℕ := by
  run_tac
    let w := short (thin 10 0x57c01bcb00e7ae032f5a04cb44ad0d421a1bc42a3c08686c1008fe201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3239 : ℕ := Short.expand stream stride rawCell3544
def rawCell3545 : ℕ := by
  run_tac
    let w := short (thin 10 0x83c01c5a80e8b2032f5c04db04ad2db21a1a842ac0c868781008d8201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3240 : ℕ := Short.expand stream stride rawCell3545
def rawCell3546 : ℕ := by
  run_tac
    let w := short (thin 28 0xaf0103ea0145340e10780915f024b020556bc0548c80f7fd03116a035e580d3e580776800ac4e00a2c80b3d700d7ad01a1be861b04ab96894f5b641235084c6f1098c8a1b8602a6fc6551819028f0201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3241 : ℕ := Short.expand stream stride rawCell3546
def rawCell3547 : ℕ := by
  run_tac
    let w := short (thin 10 0x58401bf200e627032e7a04e3ecad45815a2fe42b0c0569f8ca0886a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3242 : ℕ := Short.expand stream stride rawCell3547
def rawCell3548 : ℕ := by
  run_tac
    let w := short (thin 10 0x53401bfe80e768032c4e04de0cad10421a8b02aa32286a180a0bf1941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3243 : ℕ := Short.expand stream stride rawCell3548
def rawCell3549 : ℕ := by
  run_tac
    let w := short (thin 28 0xa601040001481c0e0a6809161024878055f500549480f935030ffa035f900d49f0077cb00afae009da00b31380d73d01a41a861e0cabc7d94f20841316054cbf909912a1b9102a662885064502c30141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3244 : ℕ := Short.expand stream stride rawCell3549
def rawCell3550 : ℕ := by
  run_tac
    let w := short (thin 40 0x11f02040002881c0c0a68171610144d001d0f0092c301d7cc006fa80496bc04ae5012766030efc0357340cae780292903d26a03dff40b3f201093e006f96035f5c0c3b400862701ae7a074835033ee9438be28cf0654a3ecabb609492d12b6d7a50a2c0a117f20b22540322050cc51058c8a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3245 : ℕ := Short.expand stream stride rawCell3550
def rawCell3551 : ℕ := by
  run_tac
    let w := short (thin 10 0x81c01c9a80e7cb032fae04cff90d25821a4b442a44a86a440a098a201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3246 : ℕ := Short.expand stream stride rawCell3551
def rawCell3552 : ℕ := by
  run_tac
    let w := short (thin 35 0x14c00848c0e10000420703629a0585840693401543c014b0c029f500abb30185cd00ab9e00a4a409c9a8097fd030fc80464f80a3e58027d7018ed001989c05b9e80b20d40e7fc861b04ad9689536bd2a89608612d10890420e8b02965fc82c8950e488141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3247 : ℕ := Short.expand stream stride rawCell3552
def rawCell3553 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 518)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3248 : ℕ := Short.expand stream stride rawCell3553
def rawCell3554 : ℕ := by
  run_tac
    let w := short (thin 10 0x88401c9780e79603315c04e2f8ad12d21a6f842a3508686f100ad4a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3249 : ℕ := Short.expand stream stride rawCell3554
def rawCell3555 : ℕ := by
  run_tac
    let w := short (thin 10 0x7d401c8c80e8b5032f2c04df74ad30621a25a42ab6c8686a1008de201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3250 : ℕ := Short.expand stream stride rawCell3555
def wireM23R28S0 : ℕ × ℕ := by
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
    let x ← collect [223, 224, 225, 244, 226, 227, 247, 297, 233, 236, 238, 249]
    let y ← collect [3412, 3413, 3414, 3415, 3416, 3417, 3418, 3419, 3421, 3422, 3423, 3424]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM23R28S0 : Bundle.Follows s 35184372088832 wireM23R28S0.1 wireM23R28S0.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

def wireM23R28S1 : ℕ × ℕ := by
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
    let x ← collect [252, 254, 256, 259, 301, 261, 355, 367, 374, 375, 377, 423]
    let y ← collect [3425, 3426, 3427, 3428, 3429, 3430, 3445, 3457, 3464, 3465, 3467, 3468]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM23R28S1 : Bundle.Follows s 35184372088832 wireM23R28S1.1 wireM23R28S1.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

def wireM23R28S2 : ℕ × ℕ := by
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
    let x ← collect [378, 379, 391, 392, 399, 400, 402, 403, 404, 405, 411, 412]
    let y ← collect [3469, 3470, 3482, 3483, 3490, 3491, 3493, 3494, 3495, 3496, 3503, 3504]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM23R28S2 : Bundle.Follows s 35184372088832 wireM23R28S2.1 wireM23R28S2.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

def wireM23R28S3 : ℕ × ℕ := by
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
    let x ← collect [413, 415, 416, 417, 418, 419, 420, 425, 431, 435, 438, 442]
    let y ← collect [3505, 3507, 3508, 3509, 3510, 3511, 3512, 3514, 3515, 3516, 3517, 3518]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM23R28S3 : Bundle.Follows s 35184372088832 wireM23R28S3.1 wireM23R28S3.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

def wireM23R28S4 : ℕ × ℕ := by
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
    let x ← collect [456, 459, 462, 464, 467, 470, 506, 518]
    let y ← collect [3519, 3520, 3521, 3522, 3523, 3524, 3542, 3553]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM23R28S4 : Bundle.Follows s 35184372088832 wireM23R28S4.1 wireM23R28S4.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

lemma q3107 : Good s t3107 := Bundle.recover ready fiveMask_ok wiredM23R28S0 0 (by decide) t3107 q184 (by decide +kernel) (by decide +kernel)
lemma q3108 : Good s t3108 := Bundle.recover ready fiveMask_ok wiredM23R28S0 5 (by decide) t3108 q185 (by decide +kernel) (by decide +kernel)
lemma q3109 : Good s t3109 := Bundle.recover ready fiveMask_ok wiredM23R28S0 10 (by decide) t3109 q186 (by decide +kernel) (by decide +kernel)
lemma q3110 : Good s t3110 := Bundle.recover ready fiveMask_ok wiredM23R28S0 15 (by decide) t3110 p45 (by decide +kernel) (by decide +kernel)
lemma q3111 : Good s t3111 := Bundle.recover ready fiveMask_ok wiredM23R28S0 20 (by decide) t3111 q187 (by decide +kernel) (by decide +kernel)
lemma q3112 : Good s t3112 := Bundle.recover ready fiveMask_ok wiredM23R28S0 25 (by decide) t3112 p39 (by decide +kernel) (by decide +kernel)
lemma q3113 : Good s t3113 := Bundle.recover ready fiveMask_ok wiredM23R28S0 30 (by decide) t3113 p46 (by decide +kernel) (by decide +kernel)
lemma q3114 : Good s t3114 := Bundle.recover ready fiveMask_ok wiredM23R28S0 35 (by decide) t3114 p65 (by decide +kernel) (by decide +kernel)
lemma q3115 : Good s t3115 := shift hs t3115 35184376283136 0x79d0074e50003000ae80057d7000e000b6e00583a0019000b6400585e00130030c10031a5001a002a02003202001a002a870032040015002ee9003333001a002d3d0032ea0001002e9e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3116 : Good s t3116 := Bundle.recover ready fiveMask_ok wiredM23R28S0 40 (by decide) t3116 p41 (by decide +kernel) (by decide +kernel)
lemma q3117 : Good s t3117 := Bundle.recover ready fiveMask_ok wiredM23R28S0 45 (by decide) t3117 p42 (by decide +kernel) (by decide +kernel)
lemma q3118 : Good s t3118 := Bundle.recover ready fiveMask_ok wiredM23R28S0 50 (by decide) t3118 p43 (by decide +kernel) (by decide +kernel)
lemma q3119 : Good s t3119 := Bundle.recover ready fiveMask_ok wiredM23R28S0 55 (by decide) t3119 p47 (by decide +kernel) (by decide +kernel)
lemma q3120 : Good s t3120 := Bundle.recover ready fiveMask_ok wiredM23R28S1 0 (by decide) t3120 p48 (by decide +kernel) (by decide +kernel)
lemma q3121 : Good s t3121 := Bundle.recover ready fiveMask_ok wiredM23R28S1 5 (by decide) t3121 p49 (by decide +kernel) (by decide +kernel)
lemma q3122 : Good s t3122 := Bundle.recover ready fiveMask_ok wiredM23R28S1 10 (by decide) t3122 p50 (by decide +kernel) (by decide +kernel)
lemma q3123 : Good s t3123 := Bundle.recover ready fiveMask_ok wiredM23R28S1 15 (by decide) t3123 p51 (by decide +kernel) (by decide +kernel)
lemma q3124 : Good s t3124 := Bundle.recover ready fiveMask_ok wiredM23R28S1 20 (by decide) t3124 p67 (by decide +kernel) (by decide +kernel)
lemma q3125 : Good s t3125 := Bundle.recover ready fiveMask_ok wiredM23R28S1 25 (by decide) t3125 p52 (by decide +kernel) (by decide +kernel)
lemma q3126 : Good s t3126 := shift hs t3126 35184405643298 0x2850074e500030008480057d7000e00097c00583a001900098e00585e0013001e970031a5001a0023e4003202001a0023c40032040015002792003333001a00279e0032ea00010027d00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3127 : Good s t3127 := shift hs t3127 35184405643329 0x26d0074e500030008360057d7000e00098600583a001900097c00585e0013001e9d0031a5001a0023be003202001a0023e400320400150027ab003333001a0027920032ea000100279e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3128 : Good s t3128 := shift hs t3128 35184405643328 0x1750074e500080002560057d700050002610057fa001c00036b00583a000900026d00585e001200072300323f0015000985003192000a000942003290000f0008180031f40018000951003202000d000836003204001a00098a0032a9000700095700321e00050008340032480002000a7c00333300160009860032ea000d00097c0033b6000d00226e0016ab00180022950012d80017001e9d00130d000f0027390017b800090023be0013d100130023e40017f600130027270017f4001b0023b40013bb00130023bf0018260014002abb00235e00050027ab001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3129 : Good s t3129 := shift hs t3129 35184405643328 0x37e00587b00100002560057d7000a0002610057fa001800036b00583a001700026d00585e000a00051800349f000700072300323f00120009710031ac001d0009900031a800030009850031920012000a7e0031cd00090009a40031ba00120007e90031a600180007e00031a5000d0009270031db001900084f0031f90002000942003290001e0008180031f4000f0009510032020016000836003204001000098a0032a9000300095700321e000d0008340032480018000a7c00333300080009860032ea000d00097c0033b6001d00226e0016ab000600226400127c0003001e2b0012fc00060022950012d80012001e9d00130d0017002716001a5b00090023360015e2001b002300001a8900020023be0013d100020023e40017f6000b0027270017f400010023b40013bb00030023bf001826000b002abb00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3130 : Good s t3130 := shift hs t3130 35184405644290 0x2820074e5000300082a0057d7000e00084a00583a001900096a00585e00130022dd0031a5001a001f42003202001a00234b00320400150023bf003333001a0023940032ea00010027520033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3131 : Good s t3131 := shift hs t3131 35184405644321 0x1b90074e500030006da0057d7000e00083400583a001900084a00585e0013001eec0031a5001a001f35003202001a001f4200320400150023b4003333001a0023bf0032ea00010023940033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3132 : Good s t3132 := shift hs t3132 35184405644352 0x2610074e500030008180057d7000e00095700583a001900083400585e00130022ee0031a5001a00234d003202001a001f350032040015002727003333001a0023b40032ea00010023bf0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3133 : Good s t3133 := shift hs t3133 35184405644320 0xe70074e5000800018e0057d700050002550057fa001c00026100583a00090001b900585e00120005cb00323f00150009b5003192000a00082f003290000f00083f0031f40018000818003202000d0006da003204001a0009a70032a9000700098a00321e0005000887003248000200095700333300160008340032ea000d00084a0033b6000d001d700016ab00180022ee0012d80017001eec00130d000f00234d0017b80009001f350013d10013001f420017f600130027400017f4001b0023e50013bb00130023e1001826001400272700235e00050023b4001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3134 : Good s t3134 := shift hs t3134 35184405645313 0x27b0074e5000300084b0057d7000e00088700583a001900097300585e001300243c0031a5001a001f6e003202001a0023db00320400150023e5003333001a0023e10032ea000100273d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3135 : Good s t3135 := shift hs t3135 35184405645344 0x2550074e5000300083f0057d7000e00098a00583a001900088700585e00130023410031a5001a00232f003202001a001f6e0032040015002740003333001a0023e50032ea00010023e10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3136 : Good s t3136 := shift hs t3136 35184405645312 0x18c0074e500080002710057d7000500037a0057fa001c00025500583a000900027b00585e001200064400323f0015000af0003192000a00098f003290000f0009940031f4001800083f003202000d00084b003204001a000a930032a900070009a700321e00050009d3003248000200098a00333300160008870032ea000d0009730033b6000d0022f20016ab00180023410012d8001700243c00130d000f00232f0017b80009001f6e0013d100130023db0017f6001300291c0017f4001b00265d0013bb0013002898001826001400274000235e00050023e5001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3137 : Good s t3137 := shift hs t3137 35184405645312 0x3e000587b00100002710057d7000a00037a0057fa001800025500583a001700027b00585e000a00040500349f000700064400323f0012000a340031ac001d000a740031a80003000af000319200120009b50031cd0009000a6a0031ba00120008020031a6001800095f0031a5000d0007d80031db00190008200031f9000200098f003290001e0009940031f4000f00083f003202001600084b0032040010000a930032a900030009a700321e000d0009d3003248001800098a00333300080008870032ea000d0009730033b6001d0022f20016ab0006001e0e00127c0003001ede0012fc00060023410012d8001200243c00130d00170022ee001a5b0009001eec0015e2001b0022dd001a890002001f6e0013d100020023db0017f6000b00291c0017f4000100265d0013bb0003002898001826000b00274000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3138 : Good s t3138 := shift hs t3138 35184405646336 0x37a0074e500030009940057d7000e0009a700583a00190009d300585e00130028c90031a5001a0025f5003202001a0025fd003204001500291c003333001a00265d0032ea00010028980033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3139 : Good s t3139 := shift hs t3139 35184405645312 0x18c0074e500020002510057e4001c0002710057d7000400037a0057fa001b00025500583a001600027b00585e000d00040500349f001500064400323f000a000a340031ac000a000af000319200150008020031a600180007d80031db00050008200031f9000200098f00329000130009940031f4000900083f003202001800084b0032040011000a930032a900140009a700321e00020009d3003248000c00098a00333300060008870032ea000b0009730033b6000b0022f20016ab00070028c90016fc00180022ee001a5b001b001eec0015e200130022dd001a8900140025f500139a00180025fd001397001100232f0017b8000e001f6e0013d1000b0023db0017f6000b00291c0017f4001c00265d0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3140 : Good s t3140 := Bundle.recover ready fiveMask_ok wiredM23R28S1 30 (by decide) t3140 q283 (by decide +kernel) (by decide +kernel)
lemma q3141 : Good s t3141 := shift hs t3141 35184405676034 0x2780074e500030009590057d7000e00084800583a001900096f00585e0013001de80031a5001a00236b003202001a00274f00320400150023e4003333001a0023c40032ea00010027360033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3142 : Good s t3142 := shift hs t3142 35184405676065 0x1ad0074e500030008320057d7000e00083600583a001900084800585e001300198f0031a5001a002374003202001a00236b00320400150023be003333001a0023e40032ea00010023c40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3143 : Good s t3143 := shift hs t3143 35184405676096 0x2560074e500030009420057d7000e00095100583a001900083600585e0013001dc20031a5001a0026fd003202001a0023740032040015002739003333001a0023be0032ea00010023e40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3144 : Good s t3144 := shift hs t3144 35184405676064 0xe00074e5000800024e0057d7000500018e0057fa001c00025600583a00090001ad00585e00120005ba00323f0015000876003192000a000974003290000f00082f0031f40018000942003202000d000832003204001a00083f0032a9000700081800321e00050006da003248000200095100333300160008360032ea000d0008480033b6000d00229e0016ab0018001dc20012d8001700198f00130d000f0026fd0017b800090023740013d1001300236b0017f6001300234d0017f4001b001f350013bb0013001f42001826001400273900235e00050023be001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3145 : Good s t3145 := shift hs t3145 35184405676064 0x27500587b001000024e0057d7000a00018e0057fa001800025600583a00170001ad00585e000a0003ef00349f00070005ba00323f00120008460031ac001d00098b0031a8000300087600319200120009900031cd00090008950031ba00120007c40031a600180006630031a5000d0007e90031db00190006ab0031f90002000974003290001e00082f0031f4000f0009420032020016000832003204001000083f0032a9000300081800321e000d0006da003248001800095100333300080008360032ea000d0008480033b6001d00229e0016ab000600227100127c0003001e3e0012fc0006001dc20012d8001200198f00130d0017002264001a5b0009001e2b0015e2001b001e36001a8900020023740013d1000200236b0017f6000b00234d0017f40001001f350013bb0003001f42001826000b00273900235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3146 : Good s t3146 := shift hs t3146 35184405677057 0x1ba0074e5000300084e0057d7000e0006da00583a001900082a00585e0013001ede0031a5001a001f23003202001a0023d90032040015001f35003333001a001f420032ea000100234b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3147 : Good s t3147 := shift hs t3147 35184405677088 0x18e0074e5000300082f0057d7000e00081800583a00190006da00585e0013001e0e0031a5001a00231b003202001a001f23003204001500234d003333001a001f350032ea0001001f420033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3148 : Good s t3148 := shift hs t3148 35184405677056 0xec0074e5000800025b0057d700050002710057fa001c00018e00583a00090001ba00585e00120004a100323f0015000a74003192000a0009b3003290000f00098f0031f4001800082f003202000d00084e003204001a0009940032a9000700083f00321e000500084b003248000200081800333300160006da0032ea000d00082a0033b6000d0022c90016ab0018001e0e0012d80017001ede00130d000f00231b0017b80009001f230013d100130023d90017f6001300232f0017f4001b001f6e0013bb00130023db001826001400234d00235e0005001f35001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3149 : Good s t3149 := shift hs t3149 35184405677056 0x2d200587b001000025b0057d7000a0002710057fa001800018e00583a00170001ba00585e000a0002a700349f00070004a100323f00120009170031ac001d000a710031a80003000a7400319200120008760031cd00090009630031ba00120007f70031a600180008020031a5000d0006630031db00190006ac0031f900020009b3003290001e00098f0031f4000f00082f003202001600084e00320400100009940032a9000300083f00321e000d00084b003248001800081800333300080006da0032ea000d00082a0033b6001d0022c90016ab0006001e6b00127c0003001f430012fc0006001e0e0012d80012001ede00130d0017001dc2001a5b000900198f0015e2001b001de8001a890002001f230013d100020023d90017f6000b00232f0017f40001001f6e0013bb00030023db001826000b00234d00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3150 : Good s t3150 := shift hs t3150 35184405678080 0x2710074e5000300098f0057d7000e00083f00583a001900084b00585e00130024c30031a5001a002549003202001a002585003204001500232f003333001a001f6e0032ea00010023db0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cells53 : List ℕ := [rawCell3392, rawCell3393, rawCell3394, rawCell3395, rawCell3396, rawCell3397, rawCell3398, rawCell3399, rawCell3400, rawCell3401, rawCell3402, rawCell3403, rawCell3404, rawCell3405, rawCell3406, rawCell3407, rawCell3408, rawCell3409, rawCell3410, rawCell3411, rawCell3412, rawCell3413, rawCell3414, rawCell3415, rawCell3416, rawCell3417, rawCell3418, rawCell3419, rawCell3420, rawCell3421, rawCell3422, rawCell3423, rawCell3424, rawCell3425, rawCell3426, rawCell3427, rawCell3428, rawCell3429, rawCell3430, rawCell3431, rawCell3432, rawCell3433, rawCell3434, rawCell3435, rawCell3436, rawCell3437, rawCell3438, rawCell3439, rawCell3440, rawCell3441, rawCell3442, rawCell3443, rawCell3444, rawCell3445, rawCell3446, rawCell3447, rawCell3448, rawCell3449, rawCell3450, rawCell3451, rawCell3452, rawCell3453, rawCell3454, rawCell3455]
def group53 : Short.Bucket s stream stride := ⟨cells53,by decide +kernel,directPush (x:=rawCell3392) (by decide +kernel) q3087 (directPush (x:=rawCell3393) (by decide +kernel) q3088 (directPush (x:=rawCell3394) (by decide +kernel) q3089 (directPush (x:=rawCell3395) (by decide +kernel) q3090 (directPush (x:=rawCell3396) (by decide +kernel) q3091 (directPush (x:=rawCell3397) (by decide +kernel) q3092 (directPush (x:=rawCell3398) (by decide +kernel) q3093 (directPush (x:=rawCell3399) (by decide +kernel) q3094 (directPush (x:=rawCell3400) (by decide +kernel) q3095 (directPush (x:=rawCell3401) (by decide +kernel) q3096 (directPush (x:=rawCell3402) (by decide +kernel) q3097 (directPush (x:=rawCell3403) (by decide +kernel) q3098 (directPush (x:=rawCell3404) (by decide +kernel) q3099 (directPush (x:=rawCell3405) (by decide +kernel) q3100 (directPush (x:=rawCell3406) (by decide +kernel) q3101 (directPush (x:=rawCell3407) (by decide +kernel) q3102 (directPush (x:=rawCell3408) (by decide +kernel) q3103 (directPush (x:=rawCell3409) (by decide +kernel) q3104 (directPush (x:=rawCell3410) (by decide +kernel) q3105 (directPush (x:=rawCell3411) (by decide +kernel) q3106 (directPush (x:=rawCell3412) (by decide +kernel) q3107 (directPush (x:=rawCell3413) (by decide +kernel) q3108 (directPush (x:=rawCell3414) (by decide +kernel) q3109 (directPush (x:=rawCell3415) (by decide +kernel) q3110 (directPush (x:=rawCell3416) (by decide +kernel) q3111 (directPush (x:=rawCell3417) (by decide +kernel) q3112 (directPush (x:=rawCell3418) (by decide +kernel) q3113 (directPush (x:=rawCell3419) (by decide +kernel) q3114 (directPush (x:=rawCell3420) (by decide +kernel) q3115 (directPush (x:=rawCell3421) (by decide +kernel) q3116 (directPush (x:=rawCell3422) (by decide +kernel) q3117 (directPush (x:=rawCell3423) (by decide +kernel) q3118 (directPush (x:=rawCell3424) (by decide +kernel) q3119 (directPush (x:=rawCell3425) (by decide +kernel) q3120 (directPush (x:=rawCell3426) (by decide +kernel) q3121 (directPush (x:=rawCell3427) (by decide +kernel) q3122 (directPush (x:=rawCell3428) (by decide +kernel) q3123 (directPush (x:=rawCell3429) (by decide +kernel) q3124 (directPush (x:=rawCell3430) (by decide +kernel) q3125 (directPush (x:=rawCell3431) (by decide +kernel) q3126 (directPush (x:=rawCell3432) (by decide +kernel) q3127 (directPush (x:=rawCell3433) (by decide +kernel) q3128 (directPush (x:=rawCell3434) (by decide +kernel) q3129 (directPush (x:=rawCell3435) (by decide +kernel) q3130 (directPush (x:=rawCell3436) (by decide +kernel) q3131 (directPush (x:=rawCell3437) (by decide +kernel) q3132 (directPush (x:=rawCell3438) (by decide +kernel) q3133 (directPush (x:=rawCell3439) (by decide +kernel) q3134 (directPush (x:=rawCell3440) (by decide +kernel) q3135 (directPush (x:=rawCell3441) (by decide +kernel) q3136 (directPush (x:=rawCell3442) (by decide +kernel) q3137 (directPush (x:=rawCell3443) (by decide +kernel) q3138 (directPush (x:=rawCell3444) (by decide +kernel) q3139 (directPush (x:=rawCell3445) (by decide +kernel) q3140 (directPush (x:=rawCell3446) (by decide +kernel) q3141 (directPush (x:=rawCell3447) (by decide +kernel) q3142 (directPush (x:=rawCell3448) (by decide +kernel) q3143 (directPush (x:=rawCell3449) (by decide +kernel) q3144 (directPush (x:=rawCell3450) (by decide +kernel) q3145 (directPush (x:=rawCell3451) (by decide +kernel) q3146 (directPush (x:=rawCell3452) (by decide +kernel) q3147 (directPush (x:=rawCell3453) (by decide +kernel) q3148 (directPush (x:=rawCell3454) (by decide +kernel) q3149 (directPush (x:=rawCell3455) (by decide +kernel) q3150 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q3151 : Good s t3151 := shift hs t3151 35184405677056 0xec0074e5000200018f0057e4001c00025b0057d700040002710057fa001b00018e00583a00160001ba00585e000d0002a700349f00150004a100323f000a0009170031ac000a000a7400319200150007f70031a600180006630031db00050006ac0031f900020009b3003290001300098f0031f4000900082f003202001800084e00320400110009940032a9001400083f00321e000200084b003248000c00081800333300060006da0032ea000b00082a0033b6000b0022c90016ab00070024c30016fc0018001dc2001a5b001b00198f0015e20013001de8001a89001400254900139a0018002585001397001100231b0017b8000e001f230013d1000b0023d90017f6000b00232f0017f4001c001f6e0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3152 : Good s t3152 := Bundle.recover ready fiveMask_ok wiredM23R28S1 35 (by decide) t3152 q295 (by decide +kernel) (by decide +kernel)
lemma q3153 : Good s t3153 := shift hs t3153 35184405708801 0x27e0074e500030009770057d7000e00083200583a001900095900585e0013001f430031a5001a0023af003202001a0027c90032040015002374003333001a00236b0032ea000100274f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3154 : Good s t3154 := shift hs t3154 35184405708832 0x24e0074e500030009740057d7000e00094200583a001900083200585e0013001e6b0031a5001a00273a003202001a0023af00320400150026fd003333001a0023740032ea000100236b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3155 : Good s t3155 := shift hs t3155 35184405708800 0x1710074e5000800035a0057d7000500025b0057fa001c00024e00583a000900027e00585e00120005d400323f0015000a71003192000a000a9f003290000f0009b30031f40018000974003202000d000977003204001a00098f0032a9000700082f00321e000500084e003248000200094200333300160008320032ea000d0009590033b6000d0028080016ab0018001e6b0012d80017001f4300130d000f00273a0017b800090023af0013d100130027c90017f6001300231b0017f4001b001f230013bb00130023d900182600140026fd00235e0005002374001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3156 : Good s t3156 := shift hs t3156 35184405708800 0x3e600587b001000035a0057d7000a00025b0057fa001800024e00583a001700027e00585e000a0003d800349f00070005d400323f0012000a3f0031ac001d000af20031a80003000a71003192001200098b0031cd0009000a3d0031ba00120009780031a600180007f70031a5000d0007c40031db001900080b0031f90002000a9f003290001e0009b30031f4000f0009740032020016000977003204001000098f0032a9000300082f00321e000d00084e003248001800094200333300080008320032ea000d0009590033b6001d0028080016ab00060023a100127c00030023d40012fc0006001e6b0012d80012001f4300130d0017002271001a5b0009001e3e0015e2001b0022d8001a8900020023af0013d100020027c90017f6000b00231b0017f40001001f230013bb00030023d9001826000b0026fd00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3157 : Good s t3157 := shift hs t3157 35184405709824 0x25b0074e500030009b30057d7000e00082f00583a001900084e00585e00130024920031a5001a00254a003202001a002562003204001500231b003333001a001f230032ea00010023d90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3158 : Good s t3158 := shift hs t3158 35184405708800 0x1710074e500020002480057e4001c00035a0057d7000400025b0057fa001b00024e00583a001600027e00585e000d0003d800349f00150005d400323f000a000a3f0031ac000a000a7100319200150009780031a600180007c40031db000500080b0031f90002000a9f00329000130009b30031f400090009740032020018000977003204001100098f0032a9001400082f00321e000200084e003248000c00094200333300060008320032ea000b0009590033b6000b0028080016ab00070024920016fc0018002271001a5b001b001e3e0015e200130022d8001a89001400254a00139a0018002562001397001100273a0017b8000e0023af0013d1000b0027c90017f6000b00231b0017f4001c001f230013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3159 : Good s t3159 := Bundle.recover ready fiveMask_ok wiredM23R28S1 40 (by decide) t3159 q302 (by decide +kernel) (by decide +kernel)
lemma q3160 : Good s t3160 := Bundle.recover ready fiveMask_ok wiredM23R28S1 45 (by decide) t3160 q303 (by decide +kernel) (by decide +kernel)
lemma q3161 : Good s t3161 := shift hs t3161 35184405741568 0x35a0074e50003000a9f0057d7000e00097400583a001900097700585e00130025110031a5001a00291b003202001a0028f2003204001500273a003333001a0023af0032ea00010027c90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3162 : Good s t3162 := Bundle.recover ready fiveMask_ok wiredM23R28S1 50 (by decide) t3162 q305 (by decide +kernel) (by decide +kernel)
lemma q3163 : Good s t3163 := Bundle.recover ready fiveMask_ok wiredM23R28S1 55 (by decide) t3163 q350 (by decide +kernel) (by decide +kernel)
lemma q3164 : Good s t3164 := Bundle.recover ready fiveMask_ok wiredM23R28S2 0 (by decide) t3164 q306 (by decide +kernel) (by decide +kernel)
lemma q3165 : Good s t3165 := Bundle.recover ready fiveMask_ok wiredM23R28S2 5 (by decide) t3165 q307 (by decide +kernel) (by decide +kernel)
lemma q3166 : Good s t3166 := shift hs t3166 35184406691842 0x2590074e500030007f30057d7000e00082900583a001900094300585e001300227c0031a5001a001e36003202001a00228f0032040015002300003333001a00234e0032ea00010026f30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3167 : Good s t3167 := shift hs t3167 35184406691873 0x1940074e500030006ab0057d7000e00084f00583a001900082900585e0013001e5b0031a5001a001e2b003202001a001e360032040015002336003333001a0023000032ea000100234e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3168 : Good s t3168 := shift hs t3168 35184406691904 0x2400074e500030007e90057d7000e00092700583a001900084f00585e00130022450031a5001a002264003202001a001e2b0032040015002716003333001a0023360032ea00010023000033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3169 : Good s t3169 := shift hs t3169 35184406691872 0xdb0074e5000800017a0057d700050001830057fa001c00024000583a000900019400585e001200059c00323f0015000842003192000a0007c4003290000f0006630031f400180007e9003202000d0006ab003204001a0007d80032a900070007e000321e00050006cb0032480002000927003333001600084f0032ea000d0008290033b6000d0022370016ab00180022450012d80017001e5b00130d000f0022640017b80009001e2b0013d10013001e360017f600130022950017f4001b001e9d0013bb0013001e97001826001400271600235e0005002336001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3170 : Good s t3170 := shift hs t3170 35184406691872 0x27000587b001000017a0057d7000a0001830057fa001800024000583a001700019400585e000a0003d400349f000700059c00323f00120009920031ac001d0008460031a8000300084200319200120009710031cd00090008690031ba00120007ba0031a600180007de0031a5000d0009330031db00190008150031f900020007c4003290001e0006630031f4000f0007e900320200160006ab00320400100007d80032a900030007e000321e000d0006cb0032480018000927003333000800084f0032ea000d0008290033b6001d0022370016ab000600226e00127c0003001e350012fc00060022450012d80012001e5b00130d00170026b6001a5b00090023220015e2001b0022ec001a890002001e2b0013d10002001e360017f6000b0022950017f40001001e9d0013bb0003001e97001826000b00271600235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3171 : Good s t3171 := shift hs t3171 35184406692865 0x1a00074e500030006ac0057d7000e0006cb00583a001900080a00585e00130022d20031a5001a00198f003202001a001de80032040015001e9d003333001a001e970032ea00010022dc0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3172 : Good s t3172 := shift hs t3172 35184406692896 0x1830074e500030006630057d7000e0007e000583a00190006cb00585e00130022010031a5001a001dc2003202001a00198f0032040015002295003333001a001e9d0032ea0001001e970033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3173 : Good s t3173 := shift hs t3173 35184406692864 0xe40074e5000800018f0057d700050002510057fa001c00018300583a00090001a000585e001200046800323f0015000a34003192000a0007f7003290000f0008020031f40018000663003202000d0006ac003204001a00095f0032a900070007d800321e000500082000324800020007e000333300160006cb0032ea000d00080a0033b6000d0022290016ab00180022010012d800170022d200130d000f001dc20017b8000900198f0013d10013001de80017f600130022ee0017f4001b001eec0013bb00130022dd001826001400229500235e0005001e9d001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3174 : Good s t3174 := shift hs t3174 35184406692864 0x2cd00587b001000018f0057d7000a0002510057fa001800018300583a00170001a000585e000a00029700349f000700046800323f0012000a2e0031ac001d0009170031a80003000a3400319200120008420031cd00090008a20031ba00120007db0031a600180009340031a5000d0007de0031db00190007ee0031f900020007f7003290001e0008020031f4000f00066300320200160006ac003204001000095f0032a900030007d800321e000d00082000324800180007e000333300080006cb0032ea000d00080a0033b6001d0022290016ab0006001d7000127c0003001de40012fc00060022010012d800120022d200130d0017002245001a5b0009001e5b0015e2001b00227c001a89000200198f0013d10002001de80017f6000b0022ee0017f40001001eec0013bb00030022dd001826000b00229500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3175 : Good s t3175 := shift hs t3175 35184406693888 0x2510074e500030008020057d7000e0007d800583a001900082000585e00130027990031a5001a001e0e003202001a001ede00320400150022ee003333001a001eec0032ea00010022dd0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3176 : Good s t3176 := shift hs t3176 35184406692864 0xe40074e500020002570057e4001c00018f0057d700040002510057fa001b00018300583a00160001a000585e000d00029700349f001500046800323f000a000a2e0031ac000a000a3400319200150007db0031a600180007de0031db00050007ee0031f900020007f700329000130008020031f4000900066300320200180006ac003204001100095f0032a900140007d800321e0002000820003248000c0007e000333300060006cb0032ea000b00080a0033b6000b0022290016ab00070027990016fc0018002245001a5b001b001e5b0015e2001300227c001a890014001e0e00139a0018001ede0013970011001dc20017b8000e00198f0013d1000b001de80017f6000b0022ee0017f4001c001eec0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3177 : Good s t3177 := Bundle.recover ready fiveMask_ok wiredM23R28S2 10 (by decide) t3177 q319 (by decide +kernel) (by decide +kernel)
lemma q3178 : Good s t3178 := Bundle.recover ready fiveMask_ok wiredM23R28S2 15 (by decide) t3178 q320 (by decide +kernel) (by decide +kernel)
lemma q3179 : Good s t3179 := shift hs t3179 35184406724609 0x1970074e5000300080b0057d7000e0006ab00583a00190007f300585e0013001de40031a5001a001e3e003202001a0022d80032040015001e2b003333001a001e360032ea000100228f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3180 : Good s t3180 := shift hs t3180 35184406724640 0x17a0074e500030007c40057d7000e0007e900583a00190006ab00585e0013001d700031a5001a002271003202001a001e3e0032040015002264003333001a001e2b0032ea0001001e360033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3181 : Good s t3181 := shift hs t3181 35184406724608 0xde0074e500080002480057d7000500018f0057fa001c00017a00583a000900019700585e001200044500323f0015000917003192000a000978003290000f0007f70031f400180007c4003202000d00080b003204001a0008020032a9000700066300321e00050006ac00324800020007e900333300160006ab0032ea000d0007f30033b6000d0026410016ab0018001d700012d80017001de400130d000f0022710017b80009001e3e0013d100130022d80017f60013001dc20017f4001b00198f0013bb0013001de8001826001400226400235e0005001e2b001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3182 : Good s t3182 := shift hs t3182 35184406724608 0x2b400587b00100002480057d7000a00018f0057fa001800017a00583a001700019700585e000a00029300349f000700044500323f001200099a0031ac001d000a3f0031a8000300091700319200120008460031cd000900088c0031ba001200090e0031a600180007db0031a5000d0007ba0031db00190007eb0031f90002000978003290001e0007f70031f4000f0007c4003202001600080b00320400100008020032a9000300066300321e000d0006ac00324800180007e900333300080006ab0032ea000d0007f30033b6001d0026410016ab000600229e00127c00030022720012fc0006001d700012d80012001de400130d001700226e001a5b0009001e350015e2001b002263001a890002001e3e0013d100020022d80017f6000b001dc20017f4000100198f0013bb0003001de8001826000b00226400235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3183 : Good s t3183 := shift hs t3183 35184406725632 0x18f0074e500030007f70057d7000e00066300583a00190006ac00585e00130022f20031a5001a001e6b003202001a001f430032040015001dc2003333001a00198f0032ea0001001de80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3184 : Good s t3184 := shift hs t3184 35184406724608 0xde0074e5000200023c0057e4001c0002480057d7000400018f0057fa001b00017a00583a001600019700585e000d00029300349f001500044500323f000a00099a0031ac000a000917003192001500090e0031a600180007ba0031db00050007eb0031f9000200097800329000130007f70031f400090007c4003202001800080b00320400110008020032a9001400066300321e00020006ac003248000c0007e900333300060006ab0032ea000b0007f30033b6000b0026410016ab00070022f20016fc001800226e001a5b001b001e350015e20013002263001a890014001e6b00139a0018001f4300139700110022710017b8000e001e3e0013d1000b0022d80017f6000b001dc20017f4001c00198f0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3185 : Good s t3185 := Bundle.recover ready fiveMask_ok wiredM23R28S2 20 (by decide) t3185 q327 (by decide +kernel) (by decide +kernel)
lemma q3186 : Good s t3186 := Bundle.recover ready fiveMask_ok wiredM23R28S2 25 (by decide) t3186 q328 (by decide +kernel) (by decide +kernel)
lemma q3187 : Good s t3187 := shift hs t3187 35184406757376 0x2480074e500030009780057d7000e0007c400583a001900080b00585e00130022c90031a5001a0023a1003202001a0023d40032040015002271003333001a001e3e0032ea00010022d80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3188 : Good s t3188 := Bundle.recover ready fiveMask_ok wiredM23R28S2 30 (by decide) t3188 q330 (by decide +kernel) (by decide +kernel)
lemma q3189 : Good s t3189 := Bundle.recover ready fiveMask_ok wiredM23R28S2 35 (by decide) t3189 q331 (by decide +kernel) (by decide +kernel)
lemma q3190 : Good s t3190 := Bundle.recover ready fiveMask_ok wiredM23R28S2 40 (by decide) t3190 q332 (by decide +kernel) (by decide +kernel)
lemma q3191 : Good s t3191 := Bundle.recover ready fiveMask_ok wiredM23R28S2 45 (by decide) t3191 q333 (by decide +kernel) (by decide +kernel)
lemma q3192 : Good s t3192 := shift hs t3192 35184407740417 0x2650074e500030007eb0057d7000e00081500583a001900094500585e00130022ea0031a5001a001e35003202001a0022630032040015002322003333001a0022ec0032ea00010026a60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3193 : Good s t3193 := shift hs t3193 35184407740448 0x23b0074e500030007ba0057d7000e00093300583a001900081500585e001300225b0031a5001a00226e003202001a001e3500320400150026b6003333001a0023220032ea00010022ec0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3194 : Good s t3194 := shift hs t3194 35184407740416 0x1730074e5000800023c0057d700050002570057fa001c00023b00583a000900026500585e00120005a200323f0015000a2e003192000a00090e003290000f0007db0031f400180007ba003202000d0007eb003204001a0009340032a900070007de00321e00050007ee003248000200093300333300160008150032ea000d0009450033b6000d00271e0016ab001800225b0012d800170022ea00130d000f00226e0017b80009001e350013d100130022630017f600130022450017f4001b001e5b0013bb001300227c00182600140026b600235e0005002322001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3195 : Good s t3195 := shift hs t3195 35184407740416 0x45500587b001000023c0057d7000a0002570057fa001800023b00583a001700026500585e000a0003ed00349f00070005a200323f0012000b040031ac001d00099a0031a80003000a2e00319200120009920031cd0009000a430031ba00120009160031a6001800095a0031a5000d0009960031db00190009680031f9000200090e003290001e0007db0031f4000f0007ba00320200160007eb00320400100009340032a900030007de00321e000d0007ee003248001800093300333300080008150032ea000d0009450033b6001d00271e0016ab000600223700127c00030022b30012fc000600225b0012d800120022ea00130d0017002795001a5b00090024350015e2001b0026cf001a890002001e350013d100020022630017f6000b0022450017f40001001e5b0013bb000300227c001826000b0026b600235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3196 : Good s t3196 := shift hs t3196 35184407741440 0x2570074e500030007db0057d7000e0007de00583a00190007ee00585e001300274b0031a5001a001d70003202001a001de40032040015002245003333001a001e5b0032ea000100227c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3197 : Good s t3197 := shift hs t3197 35184407740416 0x1730074e500020003770057e4001c00023c0057d700040002570057fa001b00023b00583a001600026500585e000d0003ed00349f00150005a200323f000a000b040031ac000a000a2e00319200150009160031a600180009960031db00050009680031f9000200090e00329000130007db0031f400090007ba00320200180007eb00320400110009340032a900140007de00321e00020007ee003248000c00093300333300060008150032ea000b0009450033b6000b00271e0016ab000700274b0016fc0018002795001a5b001b0024350015e200130026cf001a890014001d7000139a0018001de4001397001100226e0017b8000e001e350013d1000b0022630017f6000b0022450017f4001c001e5b0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3198 : Good s t3198 := Bundle.recover ready fiveMask_ok wiredM23R28S2 50 (by decide) t3198 q339 (by decide +kernel) (by decide +kernel)
lemma q3199 : Good s t3199 := Bundle.recover ready fiveMask_ok wiredM23R28S2 55 (by decide) t3199 q340 (by decide +kernel) (by decide +kernel)
lemma q3200 : Good s t3200 := Bundle.recover ready fiveMask_ok wiredM23R28S3 0 (by decide) t3200 q341 (by decide +kernel) (by decide +kernel)
lemma q3201 : Good s t3201 := shift hs t3201 35184407773184 0x23c0074e5000300090e0057d7000e0007ba00583a00190007eb00585e00130022290031a5001a00229e003202001a002272003204001500226e003333001a001e350032ea00010022630033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3202 : Good s t3202 := Bundle.recover ready fiveMask_ok wiredM23R28S3 5 (by decide) t3202 q343 (by decide +kernel) (by decide +kernel)
lemma q3203 : Good s t3203 := Bundle.recover ready fiveMask_ok wiredM23R28S3 10 (by decide) t3203 q344 (by decide +kernel) (by decide +kernel)
lemma q3204 : Good s t3204 := Bundle.recover ready fiveMask_ok wiredM23R28S3 15 (by decide) t3204 q345 (by decide +kernel) (by decide +kernel)
lemma q3205 : Good s t3205 := Bundle.recover ready fiveMask_ok wiredM23R28S3 20 (by decide) t3205 q346 (by decide +kernel) (by decide +kernel)
lemma q3206 : Good s t3206 := Bundle.recover ready fiveMask_ok wiredM23R28S3 25 (by decide) t3206 q347 (by decide +kernel) (by decide +kernel)
lemma q3207 : Good s t3207 := Bundle.recover ready fiveMask_ok wiredM23R28S3 30 (by decide) t3207 p72 (by decide +kernel) (by decide +kernel)
lemma q3208 : Good s t3208 := shift hs t3208 35184408788992 0x3770074e500030009160057d7000e00099600583a001900096800585e00130028dc0031a5001a002237003202001a0022b30032040015002795003333001a0024350032ea00010026cf0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3209 : Good s t3209 := Bundle.recover ready fiveMask_ok wiredM23R28S3 35 (by decide) t3209 p73 (by decide +kernel) (by decide +kernel)
lemma q3210 : Good s t3210 := Bundle.recover ready fiveMask_ok wiredM23R28S3 40 (by decide) t3210 p74 (by decide +kernel) (by decide +kernel)
lemma q3211 : Good s t3211 := Bundle.recover ready fiveMask_ok wiredM23R28S3 45 (by decide) t3211 p75 (by decide +kernel) (by decide +kernel)
lemma q3212 : Good s t3212 := Bundle.recover ready fiveMask_ok wiredM23R28S3 50 (by decide) t3212 p76 (by decide +kernel) (by decide +kernel)
lemma q3213 : Good s t3213 := Bundle.recover ready fiveMask_ok wiredM23R28S3 55 (by decide) t3213 p77 (by decide +kernel) (by decide +kernel)
lemma q3214 : Good s t3214 := Bundle.recover ready fiveMask_ok wiredM23R28S4 0 (by decide) t3214 p78 (by decide +kernel) (by decide +kernel)
def cells54 : List ℕ := [rawCell3456, rawCell3457, rawCell3458, rawCell3459, rawCell3460, rawCell3461, rawCell3462, rawCell3463, rawCell3464, rawCell3465, rawCell3466, rawCell3467, rawCell3468, rawCell3469, rawCell3470, rawCell3471, rawCell3472, rawCell3473, rawCell3474, rawCell3475, rawCell3476, rawCell3477, rawCell3478, rawCell3479, rawCell3480, rawCell3481, rawCell3482, rawCell3483, rawCell3484, rawCell3485, rawCell3486, rawCell3487, rawCell3488, rawCell3489, rawCell3490, rawCell3491, rawCell3492, rawCell3493, rawCell3494, rawCell3495, rawCell3496, rawCell3497, rawCell3498, rawCell3499, rawCell3500, rawCell3501, rawCell3502, rawCell3503, rawCell3504, rawCell3505, rawCell3506, rawCell3507, rawCell3508, rawCell3509, rawCell3510, rawCell3511, rawCell3512, rawCell3513, rawCell3514, rawCell3515, rawCell3516, rawCell3517, rawCell3518, rawCell3519]
def group54 : Short.Bucket s stream stride := ⟨cells54,by decide +kernel,directPush (x:=rawCell3456) (by decide +kernel) q3151 (directPush (x:=rawCell3457) (by decide +kernel) q3152 (directPush (x:=rawCell3458) (by decide +kernel) q3153 (directPush (x:=rawCell3459) (by decide +kernel) q3154 (directPush (x:=rawCell3460) (by decide +kernel) q3155 (directPush (x:=rawCell3461) (by decide +kernel) q3156 (directPush (x:=rawCell3462) (by decide +kernel) q3157 (directPush (x:=rawCell3463) (by decide +kernel) q3158 (directPush (x:=rawCell3464) (by decide +kernel) q3159 (directPush (x:=rawCell3465) (by decide +kernel) q3160 (directPush (x:=rawCell3466) (by decide +kernel) q3161 (directPush (x:=rawCell3467) (by decide +kernel) q3162 (directPush (x:=rawCell3468) (by decide +kernel) q3163 (directPush (x:=rawCell3469) (by decide +kernel) q3164 (directPush (x:=rawCell3470) (by decide +kernel) q3165 (directPush (x:=rawCell3471) (by decide +kernel) q3166 (directPush (x:=rawCell3472) (by decide +kernel) q3167 (directPush (x:=rawCell3473) (by decide +kernel) q3168 (directPush (x:=rawCell3474) (by decide +kernel) q3169 (directPush (x:=rawCell3475) (by decide +kernel) q3170 (directPush (x:=rawCell3476) (by decide +kernel) q3171 (directPush (x:=rawCell3477) (by decide +kernel) q3172 (directPush (x:=rawCell3478) (by decide +kernel) q3173 (directPush (x:=rawCell3479) (by decide +kernel) q3174 (directPush (x:=rawCell3480) (by decide +kernel) q3175 (directPush (x:=rawCell3481) (by decide +kernel) q3176 (directPush (x:=rawCell3482) (by decide +kernel) q3177 (directPush (x:=rawCell3483) (by decide +kernel) q3178 (directPush (x:=rawCell3484) (by decide +kernel) q3179 (directPush (x:=rawCell3485) (by decide +kernel) q3180 (directPush (x:=rawCell3486) (by decide +kernel) q3181 (directPush (x:=rawCell3487) (by decide +kernel) q3182 (directPush (x:=rawCell3488) (by decide +kernel) q3183 (directPush (x:=rawCell3489) (by decide +kernel) q3184 (directPush (x:=rawCell3490) (by decide +kernel) q3185 (directPush (x:=rawCell3491) (by decide +kernel) q3186 (directPush (x:=rawCell3492) (by decide +kernel) q3187 (directPush (x:=rawCell3493) (by decide +kernel) q3188 (directPush (x:=rawCell3494) (by decide +kernel) q3189 (directPush (x:=rawCell3495) (by decide +kernel) q3190 (directPush (x:=rawCell3496) (by decide +kernel) q3191 (directPush (x:=rawCell3497) (by decide +kernel) q3192 (directPush (x:=rawCell3498) (by decide +kernel) q3193 (directPush (x:=rawCell3499) (by decide +kernel) q3194 (directPush (x:=rawCell3500) (by decide +kernel) q3195 (directPush (x:=rawCell3501) (by decide +kernel) q3196 (directPush (x:=rawCell3502) (by decide +kernel) q3197 (directPush (x:=rawCell3503) (by decide +kernel) q3198 (directPush (x:=rawCell3504) (by decide +kernel) q3199 (directPush (x:=rawCell3505) (by decide +kernel) q3200 (directPush (x:=rawCell3506) (by decide +kernel) q3201 (directPush (x:=rawCell3507) (by decide +kernel) q3202 (directPush (x:=rawCell3508) (by decide +kernel) q3203 (directPush (x:=rawCell3509) (by decide +kernel) q3204 (directPush (x:=rawCell3510) (by decide +kernel) q3205 (directPush (x:=rawCell3511) (by decide +kernel) q3206 (directPush (x:=rawCell3512) (by decide +kernel) q3207 (directPush (x:=rawCell3513) (by decide +kernel) q3208 (directPush (x:=rawCell3514) (by decide +kernel) q3209 (directPush (x:=rawCell3515) (by decide +kernel) q3210 (directPush (x:=rawCell3516) (by decide +kernel) q3211 (directPush (x:=rawCell3517) (by decide +kernel) q3212 (directPush (x:=rawCell3518) (by decide +kernel) q3213 (directPush (x:=rawCell3519) (by decide +kernel) q3214 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q3215 : Good s t3215 := Bundle.recover ready fiveMask_ok wiredM23R28S4 5 (by decide) t3215 p79 (by decide +kernel) (by decide +kernel)
lemma q3216 : Good s t3216 := Bundle.recover ready fiveMask_ok wiredM23R28S4 10 (by decide) t3216 p80 (by decide +kernel) (by decide +kernel)
lemma q3217 : Good s t3217 := Bundle.recover ready fiveMask_ok wiredM23R28S4 15 (by decide) t3217 p81 (by decide +kernel) (by decide +kernel)
lemma q3218 : Good s t3218 := Bundle.recover ready fiveMask_ok wiredM23R28S4 20 (by decide) t3218 p82 (by decide +kernel) (by decide +kernel)
lemma q3219 : Good s t3219 := Bundle.recover ready fiveMask_ok wiredM23R28S4 25 (by decide) t3219 p83 (by decide +kernel) (by decide +kernel)
lemma q3220 : Good s t3220 := shift hs t3220 35185445830659 0x31d0074e500030008d20057d7000e00090600583a0019000a1400585e00130021530031a5001a00225e003202001a00262a00320400150026bd003333001a0026e00032ea0001002a180033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3221 : Good s t3221 := shift hs t3221 35185445830690 0x2360074e500030007ad0057d7000e0008ec00583a001900090600585e0013001d1c0031a5001a002212003202001a00225e00320400150026c6003333001a0026bd0032ea00010026e00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3222 : Good s t3222 := shift hs t3222 35185445830721 0x23e0074e500030007ae0057d7000e0008ff00583a00190008ec00585e0013001d5d0031a5001a002242003202001a00221200320400150026f8003333001a0026c60032ea00010026bd0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3223 : Good s t3223 := shift hs t3223 35185445830752 0x31e0074e500030008b20057d7000e000a0200583a00190008ff00585e00130021750031a5001a002668003202001a00224200320400150029ed003333001a0026f80032ea00010026c60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3224 : Good s t3224 := shift hs t3224 35185445830720 0x1490074e5000800020f0057d7000500021e0057fa001c00031e00583a000900023e00585e00120006f700323f0015000718003192000a0008b5003290000f0007680031f400180008b2003202000d0007ae003204001a0009100032a900070008b900321e00050007a60032480002000a0200333300160008ff0032ea000d0008ec0033b6000d0020f00016ab00180021750012d80017001d5d00130d000f0026680017b800090022420013d100130022120017f600130026510017f4001b0022b90013bb001300225f00182600140029ed00235e00050026f8001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3225 : Good s t3225 := shift hs t3225 35185445830720 0x1b800587b001000020f0057d7000a00021e0057fa001800031e00583a001700023e00585e000a0004e800349f00070006f700323f00120006fa0031ac001d0007160031a80003000718003192001200086f0031cd00090007640031ba001200074a0031a600180007310031a5000d0008c20031db001900079e0031f900020008b5003290001e0007680031f4000f0008b200320200160007ae00320400100009100032a900030008b900321e000d0007a60032480018000a0200333300080008ff0032ea000d0008ec0033b6001d0020f00016ab000600215a00127c0003001d0a0012fc00060021750012d80012001d5d00130d0017002637001a5b00090022360015e2001b0021e6001a8900020022420013d100020022120017f6000b0026510017f400010022b90013bb000300225f001826000b0029ed00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3226 : Good s t3226 := shift hs t3226 35185445831682 0x2200074e5000300073d0057d7000e00077f00583a00190008c500585e00130021660031a5001a001d7a003202001a00216f003204001500225f003333001a0022770032ea00010026190033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3227 : Good s t3227 := shift hs t3227 35185445831713 0x1640074e500030006270057d7000e0007a600583a001900077f00585e0013001d240031a5001a001df7003202001a001d7a00320400150022b9003333001a00225f0032ea00010022770033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3228 : Good s t3228 := shift hs t3228 35185445831744 0x21e0074e500030007680057d7000e0008b900583a00190007a600585e00130021ae0031a5001a0021f3003202001a001df70032040015002651003333001a0022b90032ea000100225f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3229 : Good s t3229 := shift hs t3229 35185445831712 0xb60074e5000800014d0057d700050002170057fa001c00021e00583a000900016400585e001200056d00323f001500074b003192000a0007fd003290000f0007cb0031f40018000768003202000d000627003204001a0009400032a9000700091000321e000500080c00324800020008b900333300160007a60032ea000d00077f0033b6000d001c470016ab00180021ae0012d80017001d2400130d000f0021f30017b80009001df70013d10013001d7a0017f6001300268a0017f4001b0022e60013bb0013002254001826001400265100235e00050022b9001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3230 : Good s t3230 := shift hs t3230 35185445831712 0x11500587b001000014d0057d7000a0002170057fa001800021e00583a001700016400585e000a00039300349f000700056d00323f00120005880031ac001d0005af0031a8000300074b00319200120007180031cd00090005f00031ba00120005cd0031a600180007250031a5000d0007310031db001900060f0031f900020007fd003290001e0007cb0031f4000f000768003202001600062700320400100009400032a9000300091000321e000d00080c00324800180008b900333300080007a60032ea000d00077f0033b6001d001c470016ab0006001c5800127c00030018680012fc00060021ae0012d80012001d2400130d0017002175001a5b0009001d5d0015e2001b001d1c001a890002001df70013d10002001d7a0017f6000b00268a0017f400010022e60013bb0003002254001826000b00265100235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3231 : Good s t3231 := shift hs t3231 35185445832705 0x22c0074e500030007d70057d7000e00080c00583a00190008d000585e001300242c0031a5001a001ea7003202001a00237600320400150022e6003333001a0022540032ea00010026030033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3232 : Good s t3232 := shift hs t3232 35185445832736 0x2170074e500030007cb0057d7000e00091000583a001900080c00585e00130022830031a5001a002287003202001a001ea7003204001500268a003333001a0022e60032ea00010022540033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3233 : Good s t3233 := shift hs t3233 35185445832704 0x13c0074e500080002070057d700050003000057fa001c00021700583a000900022c00585e001200060100323f0015000920003192000a000935003290000f00093e0031f400180007cb003202000d0007d7003204001a000a520032a9000700094000321e000500094b0032480002000910003333001600080c0032ea000d0008d00033b6000d0022ac0016ab00180022830012d8001700242c00130d000f0022870017b80009001ea70013d100130023760017f600130027fd0017f4001b00253a0013bb0013002783001826001400268a00235e00050022e6001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3234 : Good s t3234 := shift hs t3234 35185445832704 0x1c500587b00100002070057d7000a0003000057fa001800021700583a001700022c00585e000a00039c00349f000700060100323f00120006d50031ac001d0007d40031a80003000920003192001200074b0031cd000900075f0031ba001200077e0031a600180008ed0031a5000d0007250031db00190007560031f90002000935003290001e00093e0031f4000f0007cb00320200160007d70032040010000a520032a9000300094000321e000d00094b0032480018000910003333000800080c0032ea000d0008d00033b6001d0022ac0016ab0006001d1a00127c0003001e920012fc00060022830012d8001200242c00130d00170021ae001a5b0009001d240015e2001b002166001a890002001ea70013d100020023760017f6000b0027fd0017f4000100253a0013bb0003002783001826000b00268a00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3235 : Good s t3235 := shift hs t3235 35185445833728 0x3000074e5000300093e0057d7000e00094000583a001900094b00585e00130028840031a5001a002581003202001a00258e00320400150027fd003333001a00253a0032ea00010027830033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3236 : Good s t3236 := shift hs t3236 35185445832704 0x13c0074e500020001df0057e4001c0002070057d700040003000057fa001b00021700583a001600022c00585e000d00039c00349f001500060100323f000a0006d50031ac000a000920003192001500077e0031a600180007250031db00050007560031f90002000935003290001300093e0031f400090007cb00320200180007d70032040011000a520032a9001400094000321e000200094b003248000c000910003333000600080c0032ea000b0008d00033b6000b0022ac0016ab00070028840016fc00180021ae001a5b001b001d240015e20013002166001a89001400258100139a001800258e00139700110022870017b8000e001ea70013d1000b0023760017f6000b0027fd0017f4001c00253a0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3237 : Good s t3237 := Bundle.recover ready fiveMask_ok wiredM23R28S4 30 (by decide) t3237 q421 (by decide +kernel) (by decide +kernel)
lemma q3238 : Good s t3238 := shift hs t3238 35185445863426 0x2150074e500030008ae0057d7000e0007ad00583a00190008d200585e0013001c540031a5001a00221e003202001a00260b0032040015002212003333001a00225e0032ea000100262a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3239 : Good s t3239 := shift hs t3239 35185445863457 0x15f0074e500030007960057d7000e0007ae00583a00190007ad00585e00130018680031a5001a00220a003202001a00221e0032040015002242003333001a0022120032ea000100225e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3240 : Good s t3240 := shift hs t3240 35185445863488 0x20f0074e500030008b50057d7000e0008b200583a00190007ae00585e0013001c580031a5001a002618003202001a00220a0032040015002668003333001a0022420032ea00010022120033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3241 : Good s t3241 := shift hs t3241 35185445863456 0xaf0074e500080001f50057d7000500014d0057fa001c00020f00583a000900015f00585e001200058100323f00150005af003192000a000919003290000f0007fd0031f400180008b5003202000d000796003204001a0007cb0032a9000700076800321e000500062700324800020008b200333300160007ae0032ea000d0007ad0033b6000d0021410016ab0018001c580012d8001700186800130d000f0026180017b8000900220a0013d1001300221e0017f600130021f30017f4001b001df70013bb0013001d7a001826001400266800235e0005002242001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3242 : Good s t3242 := shift hs t3242 35185445864449 0x1610074e500030007e40057d7000e00062700583a001900073d00585e0013001e920031a5001a001e47003202001a0023600032040015001df7003333001a001d7a0032ea000100216f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3243 : Good s t3243 := shift hs t3243 35185445864480 0x14d0074e500030007fd0057d7000e00076800583a001900062700585e0013001d1a0031a5001a00226a003202001a001e4700320400150021f3003333001a001df70032ea0001001d7a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3244 : Good s t3244 := shift hs t3244 35185445864448 0xa60074e500080002000057d700050002070057fa001c00014d00583a000900016100585e001200043c00323f00150007d4003192000a000929003290000f0009350031f400180007fd003202000d0007e4003204001a00093e0032a900070007cb00321e00050007d7003248000200076800333300160006270032ea000d00073d0033b6000d00226f0016ab0018001d1a0012d80017001e9200130d000f00226a0017b80009001e470013d100130023600017f600130022870017f4001b001ea70013bb001300237600182600140021f300235e0005001df7001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3245 : Good s t3245 := shift hs t3245 35185445864448 0x11f00587b00100002000057d7000a0002070057fa001800014d00583a001700016100585e000a00026800349f000700043c00323f00120005860031ac001d0007cc0031a800030007d400319200120005af0031cd00090005ca0031ba00120007660031a6001800077e0031a5000d0005cd0031db00190005cf0031f90002000929003290001e0009350031f4000f0007fd00320200160007e4003204001000093e0032a900030007cb00321e000d0007d7003248001800076800333300080006270032ea000d00073d0033b6001d00226f0016ab0006001d7400127c0003001e550012fc0006001d1a0012d80012001e9200130d0017001c58001a5b00090018680015e2001b001c54001a890002001e470013d100020023600017f6000b0022870017f40001001ea70013bb0003002376001826000b0021f300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3246 : Good s t3246 := shift hs t3246 35185445865472 0x2070074e500030009350057d7000e0007cb00583a00190007d700585e00130024600031a5001a002512003202001a0025160032040015002287003333001a001ea70032ea00010023760033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3247 : Good s t3247 := shift hs t3247 35185445864448 0xa60074e500020001230057e4001c0002000057d700040002070057fa001b00014d00583a001600016100585e000d00026800349f001500043c00323f000a0005860031ac000a0007d400319200150007660031a600180005cd0031db00050005cf0031f9000200092900329000130009350031f400090007fd00320200180007e4003204001100093e0032a900140007cb00321e00020007d7003248000c00076800333300060006270032ea000b00073d0033b6000b00226f0016ab00070024600016fc0018001c58001a5b001b0018680015e20013001c54001a89001400251200139a0018002516001397001100226a0017b8000e001e470013d1000b0023600017f6000b0022870017f4001c001ea70013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3248 : Good s t3248 := Bundle.recover ready fiveMask_ok wiredM23R28S4 35 (by decide) t3248 q433 (by decide +kernel) (by decide +kernel)
lemma q3249 : Good s t3249 := shift hs t3249 35185445896193 0x2210074e5000300092f0057d7000e00079600583a00190008ae00585e0013001e550031a5001a0022bc003202001a00275a003204001500220a003333001a00221e0032ea000100260b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3250 : Good s t3250 := shift hs t3250 35185445896224 0x1f50074e500030009190057d7000e0008b500583a001900079600585e0013001d740031a5001a00266e003202001a0022bc0032040015002618003333001a00220a0032ea000100221e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
