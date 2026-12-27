module
public import FirstSliceBulk019M00023
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
def rawCell3556 : ℕ := by
  run_tac
    let w := short (thin 28 0x12a0105860148000e0fa809221024afa055f300552a00f9290312320364bc0d49a8077fd00afc800a2d40b3cb00d8ae01ad7c861f74abc5f14f60c4124b484dbe10990421b8b02a65fc8516d9028d4201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3251 : ℕ := Short.expand stream stride rawCell3556
def rawCell3557 : ℕ := by
  run_tac
    let w := short (thin 40 0x1bd0205860288000c0fa81722101470601d5f40937581d911006f98049c1804b8b8128eb030ecc035ca40cb97802a5403d25203e4640b497810935006ffa035f900c45a80879601b15c075af903182a032be40cfba54a2f8ab85820972c2b614e8089690137c20b20840316050cbf905adb201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3252 : ℕ := Short.expand stream stride rawCell3557
def rawCell3558 : ℕ := by
  run_tac
    let w := short (thin 10 0x80001c9480e7fd032fc804cf710d26ca1a4be42a41086a2c0a097f201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3253 : ℕ := Short.expand stream stride rawCell3558
def rawCell3559 : ℕ := by
  run_tac
    let w := short (thin 35 0x2540087440e1618042000363ea058884069c181557d014dd6029f300ac7581872900ae5e00a95009c9480991903125e0464d40a3fe8027e401916a019e5805c5700b6be40e7b88602c10db961530a74289b28612f908b0620e25a416df082c8210e458141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3254 : ℕ := Short.expand stream stride rawCell3559
def rawCell3560 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 525)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3255 : ℕ := Short.expand stream stride rawCell3560
def rawCell3561 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 526)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3256 : ℕ := Short.expand stream stride rawCell3561
def rawCell3562 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 528)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3257 : ℕ := Short.expand stream stride rawCell3562
def rawCell3563 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 529)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3258 : ℕ := Short.expand stream stride rawCell3563
def rawCell3564 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 530)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3259 : ℕ := Short.expand stream stride rawCell3564
def rawCell3565 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 531)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3260 : ℕ := Short.expand stream stride rawCell3565
def rawCell3566 : ℕ := by
  run_tac
    let w := short (thin 10 0x83801b9300e76f03314604c3850d3d715a09942a3088686c500ab6a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3261 : ℕ := Short.expand stream stride rawCell3566
def rawCell3567 : ℕ := by
  run_tac
    let w := short (thin 10 0x57001af980e79e032ede04de4cad3b995a7ae2aa3a8868611008d8a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3262 : ℕ := Short.expand stream stride rawCell3567
def rawCell3568 : ℕ := by
  run_tac
    let w := short (thin 10 0x82c01ba500e8c2032f3c04c2e10d07c21a7732aabaa868751008c2201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3263 : ℕ := Short.expand stream stride rawCell3568
def rawCell3569 : ℕ := by
  run_tac
    let w := short (thin 28 0xa40102840145140e10580915c024aaa0556200539480f5cd030e940357cc0d39280773100ac1e00a3080b3cf00d76f01a1388602e10bbc994f0f8412ee654deb8a9889a1b7c62a6f0a551755028ea201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3264 : ℕ := Short.expand stream stride rawCell3569
def rawCell3570 : ℕ := by
  run_tac
    let w := short (thin 40 0x10d0202840285140c10581715c01474401d5540938c81d57c006b10049be804ae0012736030e380362840cbb600272903cb9a03dd280b2f9810725006e6203583c0c46100879e01aede0742710304720373b28c170849e4cabaa9a091ad436318809dcca13d714b113402f8c50de14a5aeaa01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3265 : ℕ := Short.expand stream stride rawCell3570
def rawCell3571 : ℕ := by
  run_tac
    let w := short (thin 10 0x54801ae780e60f032e7804c3190d16895a6bd2aaf8c569e14a0878a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3266 : ℕ := Short.expand stream stride rawCell3571
def rawCell3572 : ℕ := by
  run_tac
    let w := short (thin 10 0x51401ae680e731032c1e04c2150d36095a2d12aa226869f18a0bc2941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3267 : ℕ := Short.expand stream stride rawCell3572
def rawCell3573 : ℕ := by
  run_tac
    let w := short (thin 28 0x8b01024601477c0e0a28091520247fe055b54053b300f77e030b9a03573c0d47680772500aeac009cc40b30780d73c01a0ba8602150b86320f6c12925a254daf4a98a621b78d2a620885044d02be3141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3268 : ℕ := Short.expand stream stride rawCell3573
def rawCell3574 : ℕ := by
  run_tac
    let w := short (thin 40 0x11702024602877c0c0a28171520144bc01cffc0937501d586006daa04962004ad08126f8031154035c700cba600276603cefc03d7340b2e78108ed006e4a035d580c39880860f01ae780741750335814368e28c10a8483190b85c2097932b61c2808b44a135e94b14c402f1a50c41105889a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3269 : ℕ := Short.expand stream stride rawCell3574
def rawCell3575 : ℕ := by
  run_tac
    let w := short (thin 10 0x77c01bbf00e725032eac04dbc90d3c195a8fb2aa298869e34a0882201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3270 : ℕ := Short.expand stream stride rawCell3575
def rawCell3576 : ℕ := by
  run_tac
    let w := short (thin 35 0x1160087600e0918041df03628a0585480692f0153ff014dd4029b540ab7c01871c00ae98009d9809bbf0095cd030b9e0463b40a392802756018e6201983c05b9e00b05d40ede48602e10dbc99530e1428f065623eca8b6094e2d1296d7a52c5310e3c6941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3271 : ℕ := Short.expand stream stride rawCell3576
def rawCell3577 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 543)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3272 : ℕ := Short.expand stream stride rawCell3577
def rawCell3578 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 544)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3273 : ℕ := Short.expand stream stride rawCell3578
def rawCell3579 : ℕ := by
  run_tac
    let w := short (thin 10 0x51c01b9780e5f3032e4c04da38ad39615a0a742aee6569eb8a084ca01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3274 : ℕ := Short.expand stream stride rawCell3579
def rawCell3580 : ℕ := by
  run_tac
    let w := short (thin 10 0x50801b9480e74a032be604dac0ad05821a72c2aa1f0869dcca0bd7141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3275 : ℕ := Short.expand stream stride rawCell3580
def rawCell3581 : ℕ := by
  run_tac
    let w := short (thin 28 0x960103a201448c0e0a10091470248200556180547580f766030e52035cbc0d3bf0075cd00ab9e009d280b2f980d72601a908861ac0abb4714f0b0412e5854c29d09b6095b2d12a6d7a5503e102bb9941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3276 : ℕ := Short.expand stream stride rawCell3581
def rawCell3582 : ℕ := by
  run_tac
    let w := short (thin 40 0x1160203a202848c0c0a10171470144e401d0400937181d6eb006b0c0495f004ac4812851030df0035cd80cb938028eb03cecc03dca40b39781077e006b9a03573c0c3a50085f301ae4c0752110306fa0307140cd60549a38ab84720973b2b60fa809cb0a1053a0b6c12825a250daf4a587c201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3277 : ℕ := Short.expand stream stride rawCell3582
def rawCell3583 : ℕ := by
  run_tac
    let w := short (thin 10 0x48c01bb300e5cd032b9e04c9290d3ee95a8be2aad82568b44a0b5e941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3278 : ℕ := Short.expand stream stride rawCell3583
def rawCell3584 : ℕ := by
  run_tac
    let w := short (thin 35 0x12c00870c0e0e880412303628405851c06939015410014dc60296180ac2881873600ae4e00a3ac09bb3009729030e5e045df80a2e68025cf018e940197cc05b9300b48440e4948602390db9d95307d428fba5622f8a885820e72c29614e82db04ae168941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3279 : ℕ := Short.expand stream stride rawCell3584
def rawCell3585 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 551)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3280 : ℕ := Short.expand stream stride rawCell3585
def rawCell3586 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 552)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3281 : ℕ := Short.expand stream stride rawCell3586
def rawCell3587 : ℕ := by
  run_tac
    let w := short (thin 10 0x74401c7580e729032e5e04c8350d182a1a2be42a160869cb0a0853a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3282 : ℕ := Short.expand stream stride rawCell3587
def rawCell3588 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 554)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3283 : ℕ := Short.expand stream stride rawCell3588
def rawCell3589 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 555)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3284 : ℕ := Short.expand stream stride rawCell3589
def rawCell3590 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 556)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3285 : ℕ := Short.expand stream stride rawCell3590
def rawCell3591 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 557)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3286 : ℕ := Short.expand stream stride rawCell3591
def rawCell3592 : ℕ := by
  run_tac
    let w := short (thin 10 0x7dc01b9380e76c03312004c2cd0d39d95a07d42a35a86863100a86201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3287 : ℕ := Short.expand stream stride rawCell3592
def rawCell3593 : ℕ := by
  run_tac
    let w := short (thin 10 0x7e801b9b00e8a1032ed804c32d0d04721a73b2aaaa68686b5008c6201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3288 : ℕ := Short.expand stream stride rawCell3593
def rawCell3594 : ℕ := by
  run_tac
    let w := short (thin 28 0x1290103860147600e0fd0091f7024aba055ba80542880f6f8030e6c035c9c0d45500771c00ae9800a2840b3b600d89001aab686032d0b859a0f08e412e7654c1f50985c21b7932a61c285154d028d6a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3289 : ℕ := Short.expand stream stride rawCell3594
def rawCell3595 : ℕ := by
  run_tac
    let w := short (thin 40 0x1b40203860287600c0fd0171f701479401d5740945a01d6e3006dd4049c6404b8781285a03118e03648c0cc7e00285103cdf003dcd80b3938108aa006e38035d300c45080876c01b12007556d0304e2030d140c1968482cd0bb2aa092a8436ac6809ceca103ea0b0b8402f2650c38505aa9a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3290 : ℕ := Short.expand stream stride rawCell3595
def rawCell3596 : ℕ := by
  run_tac
    let w := short (thin 10 0x76001b7c00e71c032e9804d8fd0d35815a68e2aa170869e4ca0870a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3291 : ℕ := Short.expand stream stride rawCell3596
def rawCell3597 : ℕ := by
  run_tac
    let w := short (thin 35 0x252008c200e0e18041d80363f40587dc069e501555d015168029ba80ac2d01892300b1f800a14409b7c009736030e4e0462a80a38e00274c019142019db005c4800b55b40ec7e8619550d954213563428d60561a38a884720e73b2960fa82c2e10e3c9941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3292 : ℕ := Short.expand stream stride rawCell3597
def rawCell3598 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 563)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3293 : ℕ := Short.expand stream stride rawCell3598
def rawCell3599 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 565)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3294 : ℕ := Short.expand stream stride rawCell3599
def rawCell3600 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 567)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3295 : ℕ := Short.expand stream stride rawCell3600
def rawCell3601 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 568)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3296 : ℕ := Short.expand stream stride rawCell3601
def rawCell3602 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 569)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3297 : ℕ := Short.expand stream stride rawCell3602
def rawCell3603 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 570)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3298 : ℕ := Short.expand stream stride rawCell3603
def rawCell3604 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 571)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3299 : ℕ := Short.expand stream stride rawCell3604
def rawCell3605 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 572)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3300 : ℕ := Short.expand stream stride rawCell3605
def rawCell3606 : ℕ := by
  run_tac
    let w := short (thin 10 0xc2001c2d00e9230331f804de590d04e21a0d142acaa868aa100ab1a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3301 : ℕ := Short.expand stream stride rawCell3606
def rawCell3607 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 582)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3302 : ℕ := Short.expand stream stride rawCell3607
def rawCell3608 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 585)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3303 : ℕ := Short.expand stream stride rawCell3608
def rawCell3609 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 588)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3304 : ℕ := Short.expand stream stride rawCell3609
def rawCell3610 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 599)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3305 : ℕ := Short.expand stream stride rawCell3610
def rawCell3611 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3306 : ℕ := Short.expand stream stride rawCell3611
def rawCell3612 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 603)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3307 : ℕ := Short.expand stream stride rawCell3612
def rawCell3613 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 606)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3308 : ℕ := Short.expand stream stride rawCell3613
def rawCell3614 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 610)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3309 : ℕ := Short.expand stream stride rawCell3614
def rawCell3615 : ℕ := by
  run_tac
    let w := short (thin 10 0xa8801be000e8470332c404dba0ad42215a13242a6b0868ccd00b7a201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3310 : ℕ := Short.expand stream stride rawCell3615
def rawCell3616 : ℕ := by
  run_tac
    let w := short (thin 10 0x79801b4080e82503308e04cadcad43395a8442aa60e868d6100999a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3311 : ℕ := Short.expand stream stride rawCell3616
def rawCell3617 : ℕ := by
  run_tac
    let w := short (thin 10 0x77801b3500e83503304a04cb0cad40195a8672aa65c868c1d009ac201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3312 : ℕ := Short.expand stream stride rawCell3617
def rawCell3618 : ℕ := by
  run_tac
    let w := short (thin 10 0xa5001bd280e95b03306a04dafcad092a1a8032aad9e868cb900983a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3313 : ℕ := Short.expand stream stride rawCell3618
def rawCell3619 : ℕ := by
  run_tac
    let w := short (thin 28 0x11c0103260146840e14a0091de02523005572c053d380f63b030f4a0359a80d40b00779300ace000a56c0b41a80d82501ad0e561afcab96194f12541300654e19ca98aba1b8382a6f6a551b3d02997201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3314 : ℕ := Short.expand stream stride rawCell3619
def rawCell3620 : ℕ := by
  run_tac
    let w := short (thin 40 0x1430203260286840c14a0171de01489001e460092ce01d5ba006b96049c8c04afd812605030c24035e180cb360027a703cc7603de940b335010816006f260359c00c4ad80883501b04a075a1ca33659432b928cd7e548b0cab8692097872b6edc50a00ca143394b15740307050ded4a5b67a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3315 : ℕ := Short.expand stream stride rawCell3620
def rawCell3621 : ℕ := by
  run_tac
    let w := short (thin 10 0x6c001b2100e679032f6804dce8ad19595a7372aaf6a56a050a089aa01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3316 : ℕ := Short.expand stream stride rawCell3621
def rawCell3622 : ℕ := by
  run_tac
    let w := short (thin 10 0x46001a9700e670032cf204cdc8ad19695a32b2ab070569ed4a0c0a141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3317 : ℕ := Short.expand stream stride rawCell3622
def rawCell3623 : ℕ := by
  run_tac
    let w := short (thin 10 0x68401b1d80e793032ce004dd60ad3a295a32d2aa2ae86a0e0a0bda941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3318 : ℕ := Short.expand stream stride rawCell3623
def rawCell3624 : ℕ := by
  run_tac
    let w := short (thin 28 0x6c0102040146940e0d0809118024f100559100535000f6a7030c760354b80d42200781600adbc009e4c0b33800d67901a332561d60ab9b914f74529265a54ccaca98e221b8d02a70e055055d02c1c141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3319 : ℕ := Short.expand stream stride rawCell3624
def rawCell3625 : ℕ := by
  run_tac
    let w := short (thin 40 0xb10202040286940c0d08171180145bc01de200923401d4a1006c8804972c04a69812498030c080358480ca7b0026a003cd4e03d8ec0b29701084400702c035b780c3c980867001acf2074664a31011438a794ceb0548dc8abb5f9492c32b656e508cb4a119594b1c44031a050e1c0a58aba01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3320 : ℕ := Short.expand stream stride rawCell3625
def rawCell3626 : ℕ := by
  run_tac
    let w := short (thin 10 0x69401b5380e816032dbc04e034ad41195a43b2aa38886a340a0c38141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3321 : ℕ := Short.expand stream stride rawCell3626
def rawCell3627 : ℕ := by
  run_tac
    let w := short (thin 28 0xfc01033401497c0e0d28091b10250be0560e00543a80f884030d4e035b240d4e500784400b0a000a0580b36f00d7a001b0ea562034abcf594f82329287654e66ca9ab921b24e4267ca85071102c68141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3322 : ℕ := Short.expand stream stride rawCell3627
def rawCell3628 : ℕ := by
  run_tac
    let w := short (thin 40 0x17202033402897c0c0d28171b101469201e17c092e181d6d600707004991004b6101264d030fc60358100cb1500287503d10803da9c0b3648109ca0070880361400c40b0086de01af400761d4a317094345c28d01a54a7acabbac1493722b6e745090eca14cd94b57240249c80cf95058e2201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3323 : ℕ := Short.expand stream stride rawCell3628
def rawCell3629 : ℕ := by
  run_tac
    let w := short (thin 10 0x97c01c4200e8440330a004d5710d0e9a1a21942aae4868939009f2a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3324 : ℕ := Short.expand stream stride rawCell3629
def rawCell3630 : ℕ := by
  run_tac
    let w := short (thin 35 0x1f80086100e0cd00425f03634a0586c4069a481585f014b8602a0e00ab2681860400ac5400a1d409c420096a7030d920467280a42200285001902c019b7805bd000b87528eab8861d60ad9b915373a2a83a686086508c1194e43b29733652d5c90e127201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3325 : ℕ := Short.expand stream stride rawCell3630
def rawCell3631 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 628)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3326 : ℕ := Short.expand stream stride rawCell3631
def rawCell3632 : ℕ := by
  run_tac
    let w := short (thin 10 0x6dc01be280e681032f8004ca90ad3f215a14242b0ce56a110a0899201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3327 : ℕ := Short.expand stream stride rawCell3632
def rawCell3633 : ℕ := by
  run_tac
    let w := short (thin 10 0x45001b2c80e66a032d0204e29e5d3b895a7e42ab00656a19ca0c22141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3328 : ℕ := Short.expand stream stride rawCell3633
def rawCell3634 : ℕ := by
  run_tac
    let w := short (thin 10 0x64c01bd380e7a5032cd404c808ad08ea1a7712aa24a86a00ca0c33941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3329 : ℕ := Short.expand stream stride rawCell3634
def rawCell3635 : ℕ := by
  run_tac
    let w := short (thin 28 0x690103440144080e0c9809114024f060552840540d00f6a0030f4e0359640d35380763b00aa5c009e940b33500d68101ad40560808abc53caf11d412ee254df90a9ba295b32d2a665655049502c01941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3330 : ℕ := Short.expand stream stride rawCell3635
def rawCell3636 : ℕ := by
  run_tac
    let w := short (thin 40 0xb40203440284080c0c98171140145b801de0c0922281d5d40069420496e804a600126150309300358140ca8480281a03cd4003de9c0b32c8106a7006c760354b80c3d280866a01ad02075a80a335194326828c40454a29e5bb659492b92b65ae509dc4a13f214b74528265a50ccaca5892a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3331 : ℕ := Short.expand stream stride rawCell3636
def rawCell3637 : ℕ := by
  run_tac
    let w := short (thin 10 0x42c01b5280e52e032c8404d170ad1bf15a8fd2aa65a568caca0b9b941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3332 : ℕ := Short.expand stream stride rawCell3637
def rawCell3638 : ℕ := by
  run_tac
    let w := short (thin 10 0x40801b5000e63b032a5c04cb84ad3be15a37e2aae8a568cb4a0995941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3333 : ℕ := Short.expand stream stride rawCell3638
def rawCell3639 : ℕ := by
  run_tac
    let w := short (thin 28 0x6701032c0146680e08100910b024c90055b580543e80f875030d40035a940d4420076a700ad920098ec0b29700d64201b022560b84aba2e14f77c2926fc54e3f4a9c1195b43b2a7336551d14a2996941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3334 : ℕ := Short.expand stream stride rawCell3639
def rawCell3640 : ℕ := by
  run_tac
    let w := short (thin 40 0xd602032c0286680c08101710b01440401d9200924e01d6cc006dac04928404a72812641030c9a0352600ca7100287d03d0ea03da800b352810884006d4e035b240c31d80852e01ac84076044a317114341f28c5c2549170ab9011498a7976548508df8a147e94b82328287650e66ca5ba2941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3335 : ℕ := Short.expand stream stride rawCell3640
def rawCell3641 : ℕ := by
  run_tac
    let w := short (thin 10 0x66801c3a80e6a7032d9204c3510d08ba1a14d42b0465690eca0ccd941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3336 : ℕ := Short.expand stream stride rawCell3641
def rawCell3642 : ℕ := by
  run_tac
    let w := short (thin 35 0xce0083a80e0cb00419a03620405842c06901015648014938029b580ab2081849800a9c400a1f409c3a8096a0030d4a0462100a3538026c9018c760194b805b2100b81128e1a8860808adc53cb32a42a822e86053508bbe14e37e2971fa52e08cae21d941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3337 : ℕ := Short.expand stream stride rawCell3642
def rawCell3643 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 640)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3338 : ℕ := Short.expand stream stride rawCell3643
def rawCell3644 : ℕ := by
  run_tac
    let w := short (thin 10 0x6c801c0380e659032f8a04d07cad44515a2ff42aee2569f90a08a1201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3339 : ℕ := Short.expand stream stride rawCell3644
def rawCell3645 : ℕ := by
  run_tac
    let w := short (thin 10 0x68801c0d00e7a7032cb204cb88ad0bea1a88a2aa23a869dc4a0bf2141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3340 : ℕ := Short.expand stream stride rawCell3645
def rawCell3646 : ℕ := by
  run_tac
    let w := short (thin 28 0xf60104a40146580e0d10091b2024f52055b30054d300f87d03103403601c0d43a8076a000ad4a009e9c0b32c80d7c501a574860b88aba0f94f17d41311454cbfd09bbe15b37e2a71fa55047502bb8941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3341 : ℕ := Short.expand stream stride rawCell3646
def rawCell3647 : ℕ := by
  run_tac
    let w := short (thin 40 0x1660204a40286580c0d10171b201455801dea40934201d81f006d9804975004afb8127f9030c820358540cb118029a603d0fa03e0680b403810875006d40035a940c3d380865901af8a074ae90348a94390928c5c454907cabb519492682b6dc250a228a117fa0b77c2826fc50e3f4a588ea01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3342 : ℕ := Short.expand stream stride rawCell3647
def rawCell3648 : ℕ := by
  run_tac
    let w := short (thin 10 0x65801c3e80e6a0032d4a04c2d10d0bca1a12242aef8568df8a0c7e941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3343 : ℕ := Short.expand stream stride rawCell3648
def rawCell3649 : ℕ := by
  run_tac
    let w := short (thin 35 0x1ec0085dc0e1290041960363440586c8069560157a9014d08029b300abfc81861500ac4600a69809c3e80981a03100e0461d40a3500026a5018f4e01996405be280b2ba40e168861a8cad9341536e12a82f2860489088bea0e88a2965fe82ddf0ae1bf141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3344 : ℕ := Short.expand stream stride rawCell3649
def rawCell3650 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 647)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3345 : ℕ := Short.expand stream stride rawCell3650
def rawCell3651 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 648)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3346 : ℕ := Short.expand stream stride rawCell3651
def rawCell3652 : ℕ := by
  run_tac
    let w := short (thin 10 0x94801cd300e81a03300e04c3710d297a1a56a42a2fa86a228a097fa01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3347 : ℕ := Short.expand stream stride rawCell3652
def rawCell3653 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 651)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3348 : ℕ := Short.expand stream stride rawCell3653
def rawCell3654 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 652)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3349 : ℕ := Short.expand stream stride rawCell3654
def rawCell3655 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 653)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3350 : ℕ := Short.expand stream stride rawCell3655
def rawCell3656 : ℕ := by
  run_tac
    let w := short (thin 10 0x69801b1300e66d032f1804db78ad16b95a6a82aaedc569fd4a0877a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3351 : ℕ := Short.expand stream stride rawCell3656
def rawCell3657 : ℕ := by
  run_tac
    let w := short (thin 10 0x42801a8480e66c032cda04c9fcad15c95a2d72aaf0e569db8a0bfa941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3352 : ℕ := Short.expand stream stride rawCell3657
def rawCell3658 : ℕ := by
  run_tac
    let w := short (thin 10 0x67401b0280e786032cd804d970ad36595a2b92aa1a4869e1ca0bb7141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3353 : ℕ := Short.expand stream stride rawCell3658
def rawCell3659 : ℕ := by
  run_tac
    let w := short (thin 28 0x660101c60143c00e0ce80910a024eba0551a00530a80f498030c0a0354240d30200761200a9ec009e180b33600d66d01ace2561970ab93f94f6cb29257254cb5ca9b5f95b2c32a656e55034902bc3941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3354 : ℕ := Short.expand stream stride rawCell3659
def rawCell3660 : ℕ := by
  run_tac
    let w := short (thin 40 0xb20201c60283c00c0ce81710a01457c01dd74092d101d4450068d004967004a4f012603030bda035d440cb2980261503c93003d8140b284810604006c240353d80c3c300866c01acda0759c4a33439432c028ccb85489fcab86ca097632b6f42508ae4a116b94b6bf28258650cadca5869201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3355 : ℕ := Short.expand stream stride rawCell3660
def rawCell3661 : ℕ := by
  run_tac
    let w := short (thin 10 0x40c01a7100e4f6032c3604dc5cad453cba2a42aa586568adca0b74141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3356 : ℕ := Short.expand stream stride rawCell3661
def rawCell3662 : ℕ := by
  run_tac
    let w := short (thin 10 0x3c001a4c00e6120329ec04db1cad10115a8a796ad7e568b0ca095b941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3357 : ℕ := Short.expand stream stride rawCell3662
def rawCell3663 : ℕ := by
  run_tac
    let w := short (thin 28 0x610101d40146100e078009103024bb805570c0532080f64d0309300353880d3f180760400ac540098480b27b00d61b01adaa561b1cabb8b94f20229314f2cca90a9bac15b3722a6e74551afca2961941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3358 : ℕ := Short.expand stream stride rawCell3663
def rawCell3664 : ℕ := by
  run_tac
    let w := short (thin 40 0xb70201d40286100c0780171030143ba01d770092c701d49c006b860491a004a460125c7030f300357b40cb0c00264103cc9a03d2600b2710107e3006c080358a80c3090084f601ac36075b54a30cc94329228cd8e549c5cabb2e14927f2b6dbc50a29e5115214b7582826e450dce8a5b5f941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3359 : ℕ := Short.expand stream stride rawCell3664
def rawCell3665 : ℕ := by
  run_tac
    let w := short (thin 35 0xc20085f40e0750041840361e005840c068ee8155dc014b1c02970c0aae38185ed00ac3000990409b268094980309c4045f8c0a30200262a018c240193d805b0d80b6d528e5ea861970ad93f9536de2a85c2561170a890114e8a795654852dd60ae1b9141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3360 : ℕ := Short.expand stream stride rawCell3665
def rawCell3666 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 665)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3361 : ℕ := Short.expand stream stride rawCell3666
def rawCell3667 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 666)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3362 : ℕ := Short.expand stream stride rawCell3667
def rawCell3668 : ℕ := by
  run_tac
    let w := short (thin 10 0x42001b1180e509032c4c04ca48ad13415a6e12aa572568b5ca0b54141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3363 : ℕ := Short.expand stream stride rawCell3668
def rawCell3669 : ℕ := by
  run_tac
    let w := short (thin 10 0x38c01b0a80e605032a1204c664ad35195a2682aad96568ae4a096b941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3364 : ℕ := Short.expand stream stride rawCell3669
def rawCell3670 : ℕ := by
  run_tac
    let w := short (thin 28 0x590102ee0143a80e071809108024bd8055270053fc80f641030c2a03588c0d32680749800a9c40098140b28480d62601a18a860664ab94914f6a32924d054db84a990115b8a7966548551b2ca295c941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3365 : ℕ := Short.expand stream stride rawCell3670
def rawCell3671 : ℕ := by
  run_tac
    let w := short (thin 40 0xc10202ee0283a80c0718171080143b801d7b0092d501d68400693804911404a4f812741030b8e03580c0cb088027f903cc8203d8540b31181064d0069300353880c30280850901ac4c074315033501436db28c332548a48abb439492c02b6d525089a0a137094b20228314f28ca90a5b65941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3366 : ℕ := Short.expand stream stride rawCell3671
def rawCell3672 : ℕ := by
  run_tac
    let w := short (thin 10 0x3a801b2080e4980329c404e1d4ad17115a41f2aa40456a29e50952141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3367 : ℕ := Short.expand stream stride rawCell3672
def rawCell3673 : ℕ := by
  run_tac
    let w := short (thin 35 0xb20085e40e0bb8040ea0361c6058420068ee0155ec014b540292700aba081860300ac22009fe409b20809615030c460459340a24c0024e2018c0a01942405b1300b0c540f0ea561a1cad9601536a92a85c456107ca8b5194e268296dc252c808ae453ca1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3368 : ℕ := Short.expand stream stride rawCell3673
def rawCell3674 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 673)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3369 : ℕ := Short.expand stream stride rawCell3674
def rawCell3675 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 674)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3370 : ℕ := Short.expand stream stride rawCell3675
def rawCell3676 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 676)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3371 : ℕ := Short.expand stream stride rawCell3676
def rawCell3677 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 677)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3372 : ℕ := Short.expand stream stride rawCell3677
def rawCell3678 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 678)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3373 : ℕ := Short.expand stream stride rawCell3678
def rawCell3679 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 679)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3374 : ℕ := Short.expand stream stride rawCell3679
def rawCell3680 : ℕ := by
  run_tac
    let w := short (thin 10 0x6b801b0880e653032f2204dde0ad16015a6a92aaec6569e84a0862201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3375 : ℕ := Short.expand stream stride rawCell3680
def rawCell3681 : ℕ := by
  run_tac
    let w := short (thin 10 0x69001b0180e751032ca604dbc4ad34395a2c02aa1b2869d8ca0bd0941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3376 : ℕ := Short.expand stream stride rawCell3681
def rawCell3682 : ℕ := by
  run_tac
    let w := short (thin 28 0xee0102f20145f40e0d20091ae024edc055638053a080f5c7030c060358440d3cc0075ed00ac30009d440b32980d79101a32c861bc4abbbc14f68729258054daa4a9b2e15b27f2a6dbc55036502bb1941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3377 : ℕ := Short.expand stream stride rawCell3682
def rawCell3683 : ℕ := by
  run_tac
    let w := short (thin 40 0x1460202f20285f40c0d20171ae0145b001ddb8093d201d5aa006b1c04968804af201274f030f5e03600c0cbf900274103cb8e03d80c0b308810798006bda0358600c3a880865301af220746590333894371b28cde2549de0ab9112098ef2b6174808b00a135494b65c2824fe50db78a586ca01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3378 : ℕ := Short.expand stream stride rawCell3683
def rawCell3684 : ℕ := by
  run_tac
    let w := short (thin 10 0x5f401ae380e5ed032c3004c93d0d0cc95a2922aacb85689fca0b6f141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3379 : ℕ := Short.expand stream stride rawCell3684
def rawCell3685 : ℕ := by
  run_tac
    let w := short (thin 35 0x1dc0089cc0e0bc80417d0363480586b80696c01576e014f480296380aba781880300afe4009d0409ae3809603030c22045e600a2f6802618018ea201994c05bc880b19640e49e8608890dc779530ba428332560a48a8b4394e2c0296d5252d970ae13f941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3380 : ℕ := Short.expand stream stride rawCell3685
def rawCell3686 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 686)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3381 : ℕ := Short.expand stream stride rawCell3686
def rawCell3687 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 687)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3382 : ℕ := Short.expand stream stride rawCell3687
def rawCell3688 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 688)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3383 : ℕ := Short.expand stream stride rawCell3688
def rawCell3689 : ℕ := by
  run_tac
    let w := short (thin 10 0x5e401ba080e603032c2204db54ad35015a6db2aad0e568b00a0b54941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3384 : ℕ := Short.expand stream stride rawCell3689
def rawCell3690 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 696)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3385 : ℕ := Short.expand stream stride rawCell3690
def rawCell3691 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 690)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3386 : ℕ := Short.expand stream stride rawCell3691
def rawCell3692 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 691)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3387 : ℕ := Short.expand stream stride rawCell3692
def rawCell3693 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 692)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3388 : ℕ := Short.expand stream stride rawCell3693
def rawCell3694 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 693)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3389 : ℕ := Short.expand stream stride rawCell3694
def rawCell3695 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 694)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3390 : ℕ := Short.expand stream stride rawCell3695
def rawCell3696 : ℕ := by
  run_tac
    let w := short (thin 10 0x9cc01ba780e803032fe404d05d0d33895a71b2aa44486a3bca085d201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3391 : ℕ := Short.expand stream stride rawCell3696
def rawCell3697 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 701)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t3392 : ℕ := Short.expand stream stride rawCell3697
def rawCell3698 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x5d3924b40d257d032d73dca24f4afa3ceb42f8c0c30de63ce804e9b3d0d136a538acef50a000000,1), (0x300060,2), (0x201d500c0aa41101a5606801883cf10000f32d861c5e5147c18c76a6c0003000000000000000000,3), (0xea1a98bae3201207e53206f40000e005800000000030001580d006000013000e00040000340f3012,4), (0x932f8179922f44d5891defb1d76b17bd3bd9849b3b00c549824bb0af0001a0014e1b4a401f507797,5), (0x90403216004400add0089400003850032999b13c975a002a1299fc91f8c169b859320a3c168c515,6), (0xaad90562151a7d4a77883580078414020004901503285d447e,7), (0x103c0200000001000c0c031ebea000000000000000000,9), (0x9000000000000000000000000000000000000000000000000000000000000000000000,10), (0xa818c4c1346a00f91000901e00006004b890000000000,11), (0xc19efe95f147b841ae6688b59f1f5cb42585f8af8aeab6ac033840100000000000000000c0030000,13), (0x1333af01e0f385a0b4c4523228adc19d512c586385eb3c58188b1a4a64c2cea64c8e9766af3df8ae,14), (0xef6938e9b0e0d7b38942589f5da09293293c57d7a69e9d2f4fc87602801807000030000036000000,15), (0x2400038000140000220081a00000e15997c9217f77ae2a50a1e60d4c0e3b791b12b4e33c7a4f602,16), (0x7336a15224f48d08807e9af0963da434e351668553600f34ec7ec62480007d0000034000000001e0,17), (0xde800e8009001c0076c00392bab800ed671573db2a7314ca2a26ca366bba293bdb81826f390b00dd,18), (0x5d004ceb9290c1ea0389034007000d0794b68c00d8008042200240d0809a04ea01b66a061be00000,19), (0x1fa5a003c00580003ec0a0320c800856492f357e8b216ab56105b0bd254b19436a71b696620e0680,20), (0xc1800011404818c03c0e3031c0584033c0e02360b1803015e0300209e40f32d7a9ad0000000c000d,21), (0xa8ec929ca5aae15dbf429754d7f096f580a45c00774800682007aac035a048322023603f013012e0,22), (0x411b1c5925b677ae19b3a7902da757c0579f76d4d5e3932e74230a19c8145df7f6c683d5cacf60a,23), (0x70000000000000000000000000000000000001004400180edb134017000,24), (0x7db46edad4ae7a61aa7458a97386b7a0000000000000020000000000000000000900000000100000,25), (0x5dd89ebf6571920c31b8c686e05ee050c01f541e4208fb04af68293cda512c50942b0269c0c1e788,26), (0xe4fc8778a75c814e11074d655699dba880c83caaac64039844ee47be8b97cba94ed4e63ccfcbacc6,27), (0x4a54413fc409cb5dec8f0468705dcc02f80f1c049d537f69d903ac024b6207782583b4ece29ec0cb,28), (0xd64de18391d3381055a034112a8c102f8c27b4277f3861c01dc3a922b84745b92dc6dc04b5060355,29), (0x4f95e6006d687eda8ee988fb8f88bcdd96eae016ae9ecf892d3e0eb8fb9e5104aca37d557042b5d,30), (0x30d67ccb566e404a83728721a021aa16c66b24706f03c93323d00000001a71baf77206e08207b8f5,31), (0x8000019432b7c0015d00000842323dd68d845b66d2a5d100d68e0c52f16779470e28229e0,32), (0x98000000000001300000000000000000060000000001e000000800000000002980000000000,33), (0x400002c00000000000000000500000000002800000003000000000028000000500000000000164,34), (0xe000000000000000000038000010000000a0000000000e8000000090000070000,35), (0x8dd63582f0000000000000000000000000000000,36), (0x8000000000011d00000000000000000000000200000000000,37), (0x720c0000000000000000000000000000360300005cce05087d91001d4d8723c00000000000000000,39), (0x54b21aeaf15ca3b8a789320097d14b3f1ae31079d763d91130b2715130082d8c3766548f0654cb9c,40), (0x21137517218233c8f874defa304e4f0b7164dd7e86040c3a43e6d50cd1e5cc13d89a99d157a39738,41), (0x1c0000084d6d170c000000a620dc8b80000000000000000000000a34f7de0a0cd8d072a07f6536,42), (0x206553544b62fc74da0c76a19ec6126d264a0d6be1b15ec000000180001590c85e80001800000000,43), (0x2bc94476421a5d79f774aa2ad40d74000000000c89a0793a2f366915bbb943eae15c1b3b7a8436b6,44), (0xc684270c476b8593929b9db9e11ae8a24eb3242756ef48a25e6bbb23eee69103db85f525d212888a,45), (0xb863aac569f5e633faac8153c830e4bc84e47a0db9e5a2cd2a0df7b6edfef60b4a788be99ad27048,46), (0x3f86a11c9c55f7bf0f12e348426898cf8471d93379ce46cab5e7743e5a5394aac726bb65e4289627,47), (0x381b0180f0780f057663dc8fdc592806c920e5a2e08148baec1603a1515440ac6c9a27e6183b771,48), (0x301c7750254e8003800e001c04000577d89180010000783b2819c00004000360cdc00008100540e,49), (0x3a30584771dc7061a54f081720401468ae0b803a000dc3cf56d6c12a83a06aa7b0240778001008c0,50), (0x8758a328d82f5ae2068479b1b5f48f2b1b4af9e31325b2983ad772ba5e8c9879328f42326de8947b,51), (0x89cd1ec1a72aadaca115e13997d926bdece316f5a4b5d56dbb4237c31cc8771bb3b3572ccfda682d,52), (0xece12a70778eb9b62939b93884b1669f578b7962cafb4122637f19cc52fb77a16f41e5f2363caddb,53), (0x2c10fede8d1d4bb42882f5aad38aaf13262d0ee512cdeb1b785f0af6bcd3735459df95851f695e4e,54), (0x621b6922159e477a17b489443b6b9d5c970104708aa019f5134052cf463aa72cb213a56e5f8b34e1,55), (0xbd97895338c5d5be4329e0703433016a06b218e9b650ed9e446c1a29d8b14f0a85f93851cf5ea4b4,56), (0x3af1f677598e219a7ae428b3c627e2cbbeb58d15088efacdcde1c232b9419f8,57)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v305 : ℕ := Short.expand stream stride rawCell3698
def wireM24R28S0 : ℕ × ℕ := by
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
    let x ← collect [525, 526, 528, 529, 530, 531, 543, 544, 551, 552, 554, 555]
    let y ← collect [3560, 3561, 3562, 3563, 3564, 3565, 3577, 3578, 3585, 3586, 3588, 3589]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM24R28S0 : Bundle.Follows s 35184372088832 wireM24R28S0.1 wireM24R28S0.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

def wireM24R28S1 : ℕ × ℕ := by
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
    let x ← collect [556, 557, 563, 565, 567, 568, 569, 570, 571, 572, 582, 585]
    let y ← collect [3590, 3591, 3598, 3599, 3600, 3601, 3602, 3603, 3604, 3605, 3607, 3608]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM24R28S1 : Bundle.Follows s 35184372088832 wireM24R28S1.1 wireM24R28S1.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

def wireM24R28S2 : ℕ × ℕ := by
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
    let x ← collect [588, 599, 601, 603, 606, 610, 628, 640, 647, 648, 651, 652]
    let y ← collect [3609, 3610, 3611, 3612, 3613, 3614, 3631, 3643, 3650, 3651, 3653, 3654]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM24R28S2 : Bundle.Follows s 35184372088832 wireM24R28S2.1 wireM24R28S2.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

def wireM24R28S3 : ℕ × ℕ := by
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
    let x ← collect [653, 665, 666, 673, 674, 676, 677, 678, 679, 686, 687, 688]
    let y ← collect [3655, 3666, 3667, 3674, 3675, 3676, 3677, 3678, 3679, 3686, 3687, 3688]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM24R28S3 : Bundle.Follows s 35184372088832 wireM24R28S3.1 wireM24R28S3.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

def wireM24R28S4 : ℕ × ℕ := by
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
    let x ← collect [696, 690, 691, 692, 693, 694, 701]
    let y ← collect [3690, 3691, 3692, 3693, 3694, 3695, 3697]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM24R28S4 : Bundle.Follows s 35184372088832 wireM24R28S4.1 wireM24R28S4.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

lemma q3251 : Good s t3251 := shift hs t3251 35185445896192 0x12a0074e500080002c30057d700050002000057fa001c0001f500583a000900022100585e001200057d00323f00150007cc003192000a000a54003290000f0009290031f40018000919003202000d00092f003204001a0009350032a900070007fd00321e00050007e400324800020008b500333300160007960032ea000d0008ae0033b6000d0027200016ab0018001d740012d80017001e5500130d000f00266e0017b800090022bc0013d1001300275a0017f6001300226a0017f4001b001e470013bb0013002360001826001400261800235e000500220a001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3252 : Good s t3252 := shift hs t3252 35185445896192 0x1bd00587b00100002c30057d7000a0002000057fa00180001f500583a001700022100585e000a00038300349f000700057d00323f00120006eb0031ac001d0009110031a800030007cc00319200120007060031cd00090007170031ba00120008eb0031a600180007660031a5000d0007290031db001900072f0031f90002000a54003290001e0009290031f4000f000919003202001600092f00320400100009350032a900030007fd00321e000d0007e400324800180008b500333300080007960032ea000d0008ae0033b6001d0027200016ab000600236700127c00030023200012fc0006001d740012d80012001e5500130d0017002112001a5b0009001cc30015e2001b002109001a8900020022bc0013d1000200275a0017f6000b00226a0017f40001001e470013bb0003002360001826000b00261800235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3253 : Good s t3253 := shift hs t3253 35185445897216 0x2000074e500030009290057d7000e0007fd00583a00190007e400585e001300243e0031a5001a00253b003202001a002520003204001500226a003333001a001e470032ea00010023600033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3254 : Good s t3254 := shift hs t3254 35185445896192 0x12a0074e500020001d10057e4001c0002c30057d700040002000057fa001b0001f500583a001600022100585e000d00038300349f001500057d00323f000a0006eb0031ac000a0007cc00319200150008eb0031a600180007290031db000500072f0031f90002000a5400329000130009290031f40009000919003202001800092f00320400110009350032a900140007fd00321e00020007e4003248000c0008b500333300060007960032ea000b0008ae0033b6000b0027200016ab000700243e0016fc0018002112001a5b001b001cc30015e20013002109001a89001400253b00139a0018002520001397001100266e0017b8000e0022bc0013d1000b00275a0017f6000b00226a0017f4001c001e470013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3255 : Good s t3255 := Bundle.recover ready fiveMask_ok wiredM24R28S0 0 (by decide) t3255 q440 (by decide +kernel) (by decide +kernel)
lemma q3256 : Good s t3256 := Bundle.recover ready fiveMask_ok wiredM24R28S0 5 (by decide) t3256 q441 (by decide +kernel) (by decide +kernel)
lemma q3257 : Good s t3257 := Bundle.recover ready fiveMask_ok wiredM24R28S0 10 (by decide) t3257 q443 (by decide +kernel) (by decide +kernel)
lemma q3258 : Good s t3258 := Bundle.recover ready fiveMask_ok wiredM24R28S0 15 (by decide) t3258 q444 (by decide +kernel) (by decide +kernel)
lemma q3259 : Good s t3259 := Bundle.recover ready fiveMask_ok wiredM24R28S0 20 (by decide) t3259 q445 (by decide +kernel) (by decide +kernel)
lemma q3260 : Good s t3260 := Bundle.recover ready fiveMask_ok wiredM24R28S0 25 (by decide) t3260 q446 (by decide +kernel) (by decide +kernel)
lemma q3261 : Good s t3261 := shift hs t3261 35185446879234 0x20e0074e500030007260057d7000e00076f00583a00190008a300585e00130021430031a5001a001d45003202001a0020fb00320400150021e6003333001a0022130032ea00010025cf0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3262 : Good s t3262 := shift hs t3262 35185446879265 0x15c0074e500030005f30057d7000e00079e00583a001900076f00585e0013001d2a0031a5001a001d0a003202001a001d450032040015002236003333001a0021e60032ea00010022130033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3263 : Good s t3263 := shift hs t3263 35185446879296 0x20b0074e5000300074a0057d7000e0008c200583a001900079e00585e001300211a0031a5001a00215a003202001a001d0a0032040015002637003333001a0022360032ea00010021e60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3264 : Good s t3264 := shift hs t3264 35185446879264 0xa40074e500080001420057d700050001450057fa001c00020b00583a000900015c00585e001200055500323f0015000588003192000a000729003290000f0005cd0031f4001800074a003202000d0005f3003204001a0007250032a9000700073100321e000500060f00324800020008c2003333001600079e0032ea000d00076f0033b6000d0020fe0016ab001800211a0012d80017001d2a00130d000f00215a0017b80009001d0a0013d10013001d450017f600130021750017f4001b001d5d0013bb0013001d1c001826001400263700235e0005002236001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3265 : Good s t3265 := shift hs t3265 35185446879264 0x10d00587b00100001420057d7000a0001450057fa001800020b00583a001700015c00585e000a0003a200349f000700055500323f00120007190031ac001d00057c0031a8000300058800319200120006fa0031cd00090005c00031ba00120007360031a6001800071c0031a5000d0008a10031db001900076c0031f90002000729003290001e0005cd0031f4000f00074a00320200160005f300320400100007250032a9000300073100321e000d00060f00324800180008c2003333000800079e0032ea000d00076f0033b6001d0020fe0016ab00060020f000127c0003001cd20012fc000600211a0012d80012001d2a00130d00170025b5001a5b000900220f0015e2001b0021ee001a890002001d0a0013d10002001d450017f6000b0021750017f40001001d5d0013bb0003001d1c001826000b00263700235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3266 : Good s t3266 := shift hs t3266 35185446880257 0x1520074e500030005cf0057d7000e00060f00583a001900073c00585e00130021280031a5001a001868003202001a001c540032040015001d5d003333001a001d1c0032ea00010021530033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3267 : Good s t3267 := shift hs t3267 35185446880288 0x1450074e500030005cd0057d7000e00073100583a001900060f00585e00130020e70031a5001a001c58003202001a0018680032040015002175003333001a001d5d0032ea0001001d1c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3268 : Good s t3268 := shift hs t3268 35185446880256 0x8b0074e500080001230057d700050001df0057fa001c00014500583a000900015200585e00120003ff00323f00150006d5003192000a000766003290000f00077e0031f400180005cd003202000d0005cf003204001a0008ed0032a9000700072500321e00050007560032480002000731003333001600060f0032ea000d00073c0033b6000d0020bf0016ab00180020e70012d8001700212800130d000f001c580017b800090018680013d10013001c540017f600130021ae0017f4001b001d240013bb0013002166001826001400217500235e0005001d5d001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3269 : Good s t3269 := shift hs t3269 35185446880256 0x11700587b00100001230057d7000a0001df0057fa001800014500583a001700015200585e000a00025e00349f00070003ff00323f00120006ea0031ac001d0005860031a800030006d500319200120005880031cd00090005a10031ba00120006f80031a600180008aa0031a5000d00071c0031db001900074c0031f90002000766003290001e00077e0031f4000f0005cd00320200160005cf00320400100008ed0032a9000300072500321e000d0007560032480018000731003333000800060f0032ea000d00073c0033b6001d0020bf0016ab0006001c4700127c0003001c250012fc00060020e70012d8001200212800130d001700211a001a5b0009001d2a0015e2001b002143001a8900020018680013d10002001c540017f6000b0021ae0017f40001001d240013bb0003002166001826000b00217500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3270 : Good s t3270 := shift hs t3270 35185446881280 0x1df0074e5000300077e0057d7000e00072500583a001900075600585e00130027540031a5001a001d1a003202001a001e9200320400150021ae003333001a001d240032ea00010021660033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3271 : Good s t3271 := shift hs t3271 35185446880256 0x8b0074e500020001d80057e4001c0001230057d700040001df0057fa001b00014500583a001600015200585e000d00025e00349f00150003ff00323f000a0006ea0031ac000a0006d500319200150006f80031a6001800071c0031db000500074c0031f90002000766003290001300077e0031f400090005cd00320200180005cf00320400110008ed0032a9001400072500321e0002000756003248000c000731003333000600060f0032ea000b00073c0033b6000b0020bf0016ab00070027540016fc001800211a001a5b001b001d2a0015e20013002143001a890014001d1a00139a0018001e920013970011001c580017b8000e0018680013d1000b001c540017f6000b0021ae0017f4001c001d240013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3272 : Good s t3272 := Bundle.recover ready fiveMask_ok wiredM24R28S0 30 (by decide) t3272 q458 (by decide +kernel) (by decide +kernel)
lemma q3273 : Good s t3273 := Bundle.recover ready fiveMask_ok wiredM24R28S0 35 (by decide) t3273 q459 (by decide +kernel) (by decide +kernel)
lemma q3274 : Good s t3274 := shift hs t3274 35185446912001 0x1470074e5000300072f0057d7000e0005f300583a001900072600585e0013001c250031a5001a001cc3003202001a0021090032040015001d0a003333001a001d450032ea00010020fb0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3275 : Good s t3275 := shift hs t3275 35185446912032 0x1420074e500030007290057d7000e00074a00583a00190005f300585e0013001c470031a5001a002112003202001a001cc3003204001500215a003333001a001d0a0032ea0001001d450033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3276 : Good s t3276 := shift hs t3276 35185446912000 0x960074e500080001d10057d700050001230057fa001c00014200583a000900014700585e001200041000323f0015000586003192000a0008eb003290000f0007660031f40018000729003202000d00072f003204001a00077e0032a900070005cd00321e00050005cf003248000200074a00333300160005f30032ea000d0007260033b6000d0024e60016ab0018001c470012d80017001c2500130d000f0021120017b80009001cc30013d100130021090017f60013001c580017f4001b0018680013bb0013001c54001826001400215a00235e0005001d0a001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3277 : Good s t3277 := shift hs t3277 35185446912000 0x11600587b00100001d10057d7000a0001230057fa001800014200583a001700014700585e000a00027200349f000700041000323f00120006e30031ac001d0006eb0031a80003000586003192001200057c0031cd00090005890031ba00120008510031a600180006f80031a5000d0007360031db00190007270031f900020008eb003290001e0007660031f4000f000729003202001600072f003204001000077e0032a900030005cd00321e000d0005cf003248001800074a00333300080005f30032ea000d0007260033b6001d0024e60016ab000600214100127c00030020d30012fc0006001c470012d80012001c2500130d00170020f0001a5b0009001cd20015e2001b0020df001a890002001cc30013d100020021090017f6000b001c580017f400010018680013bb0003001c54001826000b00215a00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3278 : Good s t3278 := shift hs t3278 35185446913024 0x1230074e500030007660057d7000e0005cd00583a00190005cf00585e00130022ac0031a5001a001d74003202001a001e550032040015001c58003333001a0018680032ea0001001c540033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cells55 : List ℕ := [rawCell3520, rawCell3521, rawCell3522, rawCell3523, rawCell3524, rawCell3525, rawCell3526, rawCell3527, rawCell3528, rawCell3529, rawCell3530, rawCell3531, rawCell3532, rawCell3533, rawCell3534, rawCell3535, rawCell3536, rawCell3537, rawCell3538, rawCell3539, rawCell3540, rawCell3541, rawCell3542, rawCell3543, rawCell3544, rawCell3545, rawCell3546, rawCell3547, rawCell3548, rawCell3549, rawCell3550, rawCell3551, rawCell3552, rawCell3553, rawCell3554, rawCell3555, rawCell3556, rawCell3557, rawCell3558, rawCell3559, rawCell3560, rawCell3561, rawCell3562, rawCell3563, rawCell3564, rawCell3565, rawCell3566, rawCell3567, rawCell3568, rawCell3569, rawCell3570, rawCell3571, rawCell3572, rawCell3573, rawCell3574, rawCell3575, rawCell3576, rawCell3577, rawCell3578, rawCell3579, rawCell3580, rawCell3581, rawCell3582, rawCell3583]
def group55 : Short.Bucket s stream stride := ⟨cells55,by decide +kernel,directPush (x:=rawCell3520) (by decide +kernel) q3215 (directPush (x:=rawCell3521) (by decide +kernel) q3216 (directPush (x:=rawCell3522) (by decide +kernel) q3217 (directPush (x:=rawCell3523) (by decide +kernel) q3218 (directPush (x:=rawCell3524) (by decide +kernel) q3219 (directPush (x:=rawCell3525) (by decide +kernel) q3220 (directPush (x:=rawCell3526) (by decide +kernel) q3221 (directPush (x:=rawCell3527) (by decide +kernel) q3222 (directPush (x:=rawCell3528) (by decide +kernel) q3223 (directPush (x:=rawCell3529) (by decide +kernel) q3224 (directPush (x:=rawCell3530) (by decide +kernel) q3225 (directPush (x:=rawCell3531) (by decide +kernel) q3226 (directPush (x:=rawCell3532) (by decide +kernel) q3227 (directPush (x:=rawCell3533) (by decide +kernel) q3228 (directPush (x:=rawCell3534) (by decide +kernel) q3229 (directPush (x:=rawCell3535) (by decide +kernel) q3230 (directPush (x:=rawCell3536) (by decide +kernel) q3231 (directPush (x:=rawCell3537) (by decide +kernel) q3232 (directPush (x:=rawCell3538) (by decide +kernel) q3233 (directPush (x:=rawCell3539) (by decide +kernel) q3234 (directPush (x:=rawCell3540) (by decide +kernel) q3235 (directPush (x:=rawCell3541) (by decide +kernel) q3236 (directPush (x:=rawCell3542) (by decide +kernel) q3237 (directPush (x:=rawCell3543) (by decide +kernel) q3238 (directPush (x:=rawCell3544) (by decide +kernel) q3239 (directPush (x:=rawCell3545) (by decide +kernel) q3240 (directPush (x:=rawCell3546) (by decide +kernel) q3241 (directPush (x:=rawCell3547) (by decide +kernel) q3242 (directPush (x:=rawCell3548) (by decide +kernel) q3243 (directPush (x:=rawCell3549) (by decide +kernel) q3244 (directPush (x:=rawCell3550) (by decide +kernel) q3245 (directPush (x:=rawCell3551) (by decide +kernel) q3246 (directPush (x:=rawCell3552) (by decide +kernel) q3247 (directPush (x:=rawCell3553) (by decide +kernel) q3248 (directPush (x:=rawCell3554) (by decide +kernel) q3249 (directPush (x:=rawCell3555) (by decide +kernel) q3250 (directPush (x:=rawCell3556) (by decide +kernel) q3251 (directPush (x:=rawCell3557) (by decide +kernel) q3252 (directPush (x:=rawCell3558) (by decide +kernel) q3253 (directPush (x:=rawCell3559) (by decide +kernel) q3254 (directPush (x:=rawCell3560) (by decide +kernel) q3255 (directPush (x:=rawCell3561) (by decide +kernel) q3256 (directPush (x:=rawCell3562) (by decide +kernel) q3257 (directPush (x:=rawCell3563) (by decide +kernel) q3258 (directPush (x:=rawCell3564) (by decide +kernel) q3259 (directPush (x:=rawCell3565) (by decide +kernel) q3260 (directPush (x:=rawCell3566) (by decide +kernel) q3261 (directPush (x:=rawCell3567) (by decide +kernel) q3262 (directPush (x:=rawCell3568) (by decide +kernel) q3263 (directPush (x:=rawCell3569) (by decide +kernel) q3264 (directPush (x:=rawCell3570) (by decide +kernel) q3265 (directPush (x:=rawCell3571) (by decide +kernel) q3266 (directPush (x:=rawCell3572) (by decide +kernel) q3267 (directPush (x:=rawCell3573) (by decide +kernel) q3268 (directPush (x:=rawCell3574) (by decide +kernel) q3269 (directPush (x:=rawCell3575) (by decide +kernel) q3270 (directPush (x:=rawCell3576) (by decide +kernel) q3271 (directPush (x:=rawCell3577) (by decide +kernel) q3272 (directPush (x:=rawCell3578) (by decide +kernel) q3273 (directPush (x:=rawCell3579) (by decide +kernel) q3274 (directPush (x:=rawCell3580) (by decide +kernel) q3275 (directPush (x:=rawCell3581) (by decide +kernel) q3276 (directPush (x:=rawCell3582) (by decide +kernel) q3277 (directPush (x:=rawCell3583) (by decide +kernel) q3278 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q3279 : Good s t3279 := shift hs t3279 35185446912000 0x960074e500020001c30057e4001c0001d10057d700040001230057fa001b00014200583a001600014700585e000d00027200349f001500041000323f000a0006e30031ac000a00058600319200150008510031a600180007360031db00050007270031f900020008eb00329000130007660031f40009000729003202001800072f003204001100077e0032a900140005cd00321e00020005cf003248000c00074a00333300060005f30032ea000b0007260033b6000b0024e60016ab00070022ac0016fc00180020f0001a5b001b001cd20015e200130020df001a890014001d7400139a0018001e5500139700110021120017b8000e001cc30013d1000b0021090017f6000b001c580017f4001c0018680013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3280 : Good s t3280 := Bundle.recover ready fiveMask_ok wiredM24R28S0 40 (by decide) t3280 q466 (by decide +kernel) (by decide +kernel)
lemma q3281 : Good s t3281 := Bundle.recover ready fiveMask_ok wiredM24R28S0 45 (by decide) t3281 q467 (by decide +kernel) (by decide +kernel)
lemma q3282 : Good s t3282 := shift hs t3282 35185446944768 0x1d10074e500030008eb0057d7000e00072900583a001900072f00585e001300226f0031a5001a002367003202001a0023200032040015002112003333001a001cc30032ea00010021090033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3283 : Good s t3283 := Bundle.recover ready fiveMask_ok wiredM24R28S0 50 (by decide) t3283 q469 (by decide +kernel) (by decide +kernel)
lemma q3284 : Good s t3284 := Bundle.recover ready fiveMask_ok wiredM24R28S0 55 (by decide) t3284 q470 (by decide +kernel) (by decide +kernel)
lemma q3285 : Good s t3285 := Bundle.recover ready fiveMask_ok wiredM24R28S1 0 (by decide) t3285 q471 (by decide +kernel) (by decide +kernel)
lemma q3286 : Good s t3286 := Bundle.recover ready fiveMask_ok wiredM24R28S1 5 (by decide) t3286 q472 (by decide +kernel) (by decide +kernel)
lemma q3287 : Good s t3287 := shift hs t3287 35185447927809 0x1f70074e500030007270057d7000e00076c00583a001900089000585e00130021150031a5001a001cd2003202001a0020df003204001500220f003333001a0021ee0032ea000100256e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3288 : Good s t3288 := shift hs t3288 35185447927840 0x1fa0074e500030007360057d7000e0008a100583a001900076c00585e001300212d0031a5001a0020f0003202001a001cd200320400150025b5003333001a00220f0032ea00010021ee0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3289 : Good s t3289 := shift hs t3289 35185447927808 0x1290074e500080001c30057d700050001d80057fa001c0001fa00583a00090001f700585e001200055d00323f00150006ea003192000a000851003290000f0006f80031f40018000736003202000d000727003204001a0008aa0032a9000700071c00321e000500074c00324800020008a1003333001600076c0032ea000d0008900033b6000d0025bd0016ab001800212d0012d8001700211500130d000f0020f00017b80009001cd20013d100130020df0017f6001300211a0017f4001b001d2a0013bb001300214300182600140025b500235e000500220f001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3290 : Good s t3290 := shift hs t3290 35185447927808 0x1b400587b00100001c30057d7000a0001d80057fa00180001fa00583a00170001f700585e000a0003ca00349f000700055d00323f00120008b40031ac001d0006e30031a800030006ea00319200120007190031cd000900070f0031ba001200085a0031a600180008c70031a5000d0009230031db00190008fc0031f90002000851003290001e0006f80031f4000f000736003202001600072700320400100008aa0032a9000300071c00321e000d00074c00324800180008a1003333000800076c0032ea000d0008900033b6001d0025bd0016ab00060020fe00127c00030021330012fc000600212d0012d8001200211500130d00170026b7001a5b000900230a0015e2001b0025c5001a890002001cd20013d100020020df0017f6000b00211a0017f40001001d2a0013bb0003002143001826000b0025b500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3291 : Good s t3291 := shift hs t3291 35185447928832 0x1d80074e500030006f80057d7000e00071c00583a001900074c00585e00130026a10031a5001a001c47003202001a001c25003204001500211a003333001a001d2a0032ea00010021430033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3292 : Good s t3292 := shift hs t3292 35185447927808 0x1290074e500020003080057e4001c0001c30057d700040001d80057fa001b0001fa00583a00160001f700585e000d0003ca00349f001500055d00323f000a0008b40031ac000a0006ea003192001500085a0031a600180009230031db00050008fc0031f9000200085100329000130006f80031f40009000736003202001800072700320400110008aa0032a9001400071c00321e000200074c003248000c0008a1003333000600076c0032ea000b0008900033b6000b0025bd0016ab00070026a10016fc00180026b7001a5b001b00230a0015e200130025c5001a890014001c4700139a0018001c2500139700110020f00017b8000e001cd20013d1000b0020df0017f6000b00211a0017f4001c001d2a0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3293 : Good s t3293 := Bundle.recover ready fiveMask_ok wiredM24R28S1 10 (by decide) t3293 q478 (by decide +kernel) (by decide +kernel)
lemma q3294 : Good s t3294 := Bundle.recover ready fiveMask_ok wiredM24R28S1 15 (by decide) t3294 q480 (by decide +kernel) (by decide +kernel)
lemma q3295 : Good s t3295 := Bundle.recover ready fiveMask_ok wiredM24R28S1 20 (by decide) t3295 q482 (by decide +kernel) (by decide +kernel)
lemma q3296 : Good s t3296 := Bundle.recover ready fiveMask_ok wiredM24R28S1 25 (by decide) t3296 q483 (by decide +kernel) (by decide +kernel)
lemma q3297 : Good s t3297 := Bundle.recover ready fiveMask_ok wiredM24R28S1 30 (by decide) t3297 q484 (by decide +kernel) (by decide +kernel)
lemma q3298 : Good s t3298 := Bundle.recover ready fiveMask_ok wiredM24R28S1 35 (by decide) t3298 q485 (by decide +kernel) (by decide +kernel)
lemma q3299 : Good s t3299 := Bundle.recover ready fiveMask_ok wiredM24R28S1 40 (by decide) t3299 q486 (by decide +kernel) (by decide +kernel)
lemma q3300 : Good s t3300 := Bundle.recover ready fiveMask_ok wiredM24R28S1 45 (by decide) t3300 p85 (by decide +kernel) (by decide +kernel)
lemma q3301 : Good s t3301 := shift hs t3301 35185448976384 0x3080074e5000300085a0057d7000e00092300583a00190008fc00585e00130027f80031a5001a0020fe003202001a00213300320400150026b7003333001a00230a0032ea00010025c50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3302 : Good s t3302 := Bundle.recover ready fiveMask_ok wiredM24R28S1 50 (by decide) t3302 p87 (by decide +kernel) (by decide +kernel)
lemma q3303 : Good s t3303 := Bundle.recover ready fiveMask_ok wiredM24R28S1 55 (by decide) t3303 p88 (by decide +kernel) (by decide +kernel)
lemma q3304 : Good s t3304 := Bundle.recover ready fiveMask_ok wiredM24R28S2 0 (by decide) t3304 p89 (by decide +kernel) (by decide +kernel)
lemma q3305 : Good s t3305 := Bundle.recover ready fiveMask_ok wiredM24R28S2 5 (by decide) t3305 p93 (by decide +kernel) (by decide +kernel)
lemma q3306 : Good s t3306 := Bundle.recover ready fiveMask_ok wiredM24R28S2 10 (by decide) t3306 p94 (by decide +kernel) (by decide +kernel)
lemma q3307 : Good s t3307 := Bundle.recover ready fiveMask_ok wiredM24R28S2 15 (by decide) t3307 p95 (by decide +kernel) (by decide +kernel)
lemma q3308 : Good s t3308 := Bundle.recover ready fiveMask_ok wiredM24R28S2 20 (by decide) t3308 p96 (by decide +kernel) (by decide +kernel)
lemma q3309 : Good s t3309 := Bundle.recover ready fiveMask_ok wiredM24R28S2 25 (by decide) t3309 p98 (by decide +kernel) (by decide +kernel)
lemma q3310 : Good s t3310 := shift hs t3310 35218731827203 0x2a20074e500030007c00057d7000e00084700583a001900096200585e0013001c7f0031a5001a001ddb003202001a00219400320400150023ba003333001a0023950032ea00010027560033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3311 : Good s t3311 := shift hs t3311 35218731827234 0x1e60074e500030006810057d7000e00082500583a001900084700585e001300184e0031a5001a001dfe003202001a001ddb0032040015002369003333001a0023ba0032ea00010023950033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3312 : Good s t3312 := shift hs t3312 35218731827265 0x1de0074e5000300066a0057d7000e00083500583a001900082500585e001300185a0031a5001a001d9a003202001a001dfe0032040015002390003333001a0023690032ea00010023ba0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3313 : Good s t3313 := shift hs t3313 35218731827296 0x2940074e500030007a50057d7000e00095b00583a001900083500585e0013001c560031a5001a002187003202001a001d9a0032040015002731003333001a0023900032ea00010023690033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3314 : Good s t3314 := shift hs t3314 35218731827264 0x11c0074e500080001930057d700050001a10057fa001c00029400583a00090001de00585e001200091800323f00150005cb003192000a0007a7003290000f00063b0031f400180007a5003202000d00066a003204001a0008160032a9000700079300321e0005000670003248000200095b00333300160008350032ea000d0008250033b6000d001c1e0016ab0018001c560012d8001700185a00130d000f0021870017b80009001d9a0013d10013001dfe0017f600130021b90017f4001b001dcf0013bb0013001d4c001826001400273100235e0005002390001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3315 : Good s t3315 := shift hs t3315 35218731827264 0x14300587b00100001930057d7000a0001a10057fa001800029400583a00170001de00585e000a00044800349f000700091800323f001200059c0031ac001d0005ba0031a800030005cb00319200120007230031cd00090005fb0031ba00120006050031a600180006120031a5000d0007860031db001900066c0031f900020007a7003290001e00063b0031f4000f0007a5003202001600066a00320400100008160032a9000300079300321e000d000670003248001800095b00333300080008350032ea000d0008250033b6001d001c1e0016ab0006001c6200127c00030018500012fc0006001c560012d8001200185a00130d0017002134001a5b0009001d1e0015e2001b001d05001a890002001d9a0013d10002001dfe0017f6000b0021b90017f40001001dcf0013bb0003001d4c001826000b00273100235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3316 : Good s t3316 := shift hs t3316 35218731828226 0x1b00074e500030006420057d7000e00067900583a00190007b400585e0013001cd10031a5001a0018c2003202001a001cce0032040015001d4c003333001a001dab0032ea00010021970033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3317 : Good s t3317 := shift hs t3317 35218731828257 0x1180074e5000300052e0057d7000e00067000583a001900067900585e00130019090031a5001a0018c4003202001a0018c20032040015001dcf003333001a001d4c0032ea0001001dab0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3318 : Good s t3318 := shift hs t3318 35218731828288 0x1a10074e5000300063b0057d7000e00079300583a001900067000585e0013001cef0031a5001a001cdc003202001a0018c400320400150021b9003333001a001dcf0032ea0001001d4c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3319 : Good s t3319 := shift hs t3319 35218731828256 0x6c0074e500080001020057d700050001a50057fa001c0001a100583a000900011800585e001200078800323f0015000644003192000a0006a0003290000f0006a70031f4001800063b003202000d00052e003204001a0008440032a9000700081600321e00050006de003248000200079300333300160006700032ea000d0006790033b6000d0017300016ab0018001cef0012d8001700190900130d000f001cdc0017b800090018c40013d100130018c20017f600130022260017f4001b001e670013bb0013001e0700182600140021b900235e0005001dcf001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3320 : Good s t3320 := shift hs t3320 35218731828256 0xb100587b00100001020057d7000a0001a50057fa00180001a100583a001700011800585e000a0002de00349f000700078800323f00120004680031ac001d0004a10031a8000300064400319200120005cb0031cd00090004d30031ba00120004980031a600180006040031a5000d0006120031db00190004f60031f900020006a0003290001e0006a70031f4000f00063b003202001600052e00320400100008440032a9000300081600321e000d0006de003248001800079300333300080006700032ea000d0006790033b6001d0017300016ab000600179900127c00030013730012fc0006001cef0012d8001200190900130d0017001c56001a5b000900185a0015e2001b00184e001a8900020018c40013d100020018c20017f6000b0022260017f40001001e670013bb0003001e07001826000b0021b900235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3321 : Good s t3321 := shift hs t3321 35218731829280 0x1a50074e500030006a70057d7000e00081600583a00190006de00585e0013001da40031a5001a001dba003202001a0019d20032040015002226003333001a001e670032ea0001001e070033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3322 : Good s t3322 := shift hs t3322 35218731829248 0xfc0074e5000800019a0057d7000500025f0057fa001c0001a500583a00090001b100585e001200085f00323f0015000838003192000a000875003290000f0008840031f400180006a7003202000d0006c9003204001a0009ca0032a9000700084400321e0005000850003248000200081600333300160006de0032ea000d0007a00033b6000d001e0c0016ab0018001da40012d80017001f8200130d000f001dba0017b800090019d20013d10013001f320017f600130025d40017f4001b0022b00013bb0013002447001826001400222600235e0005001e67001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3323 : Good s t3323 := shift hs t3323 35218731829248 0x17200587b001000019a0057d7000a00025f0057fa00180001a500583a00170001b100585e000a00034900349f000700085f00323f00120005c30031ac001d0006d60031a8000300083800319200120006440031cd00090006c20031ba001200064d0031a600180007e30031a5000d0006040031db001900062a0031f90002000875003290001e0008840031f4000f0006a700320200160006c900320400100009ca0032a9000300084400321e000d000850003248001800081600333300080006de0032ea000d0007a00033b6001d001e0c0016ab000600187800127c00030019f30012fc0006001da40012d80012001f8200130d0017001cef001a5b00090019090015e2001b001cd1001a8900020019d20013d10002001f320017f6000b0025d40017f400010022b00013bb0003002447001826000b00222600235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3324 : Good s t3324 := shift hs t3324 35218731830272 0x25f0074e500030008840057d7000e00084400583a001900085000585e00130025be0031a5001a002235003202001a00227b00320400150025d4003333001a0022b00032ea00010024470033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3325 : Good s t3325 := shift hs t3325 35218731829248 0xfc0074e500020001840057e4001c00019a0057d7000400025f0057fa001b0001a500583a00160001b100585e000d00034900349f001500085f00323f000a0005c30031ac000a000838003192001500064d0031a600180006040031db000500062a0031f9000200087500329000130008840031f400090006a700320200180006c900320400110009ca0032a9001400084400321e0002000850003248000c00081600333300060006de0032ea000b0007a00033b6000b001e0c0016ab00070025be0016fc0018001cef001a5b001b0019090015e20013001cd1001a89001400223500139a001800227b0013970011001dba0017b8000e0019d20013d1000b001f320017f6000b0025d40017f4001c0022b00013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3326 : Good s t3326 := Bundle.recover ready fiveMask_ok wiredM24R28S2 30 (by decide) t3326 q529 (by decide +kernel) (by decide +kernel)
lemma q3327 : Good s t3327 := shift hs t3327 35218731859970 0x1b70074e500030007c50057d7000e00068100583a00190007c000585e001300183b0031a5001a001d7b003202001a0021a40032040015001dfe003333001a001ddb0032ea00010021940033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3328 : Good s t3328 := shift hs t3328 35218731860001 0x1140074e500030006590057d7000e00066a00583a001900068100585e00130013730031a5001a001d08003202001a001d7b0032040015001d9a003333001a001dfe0032ea0001001ddb0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3329 : Good s t3329 := shift hs t3329 35218731860032 0x1930074e500030007a70057d7000e0007a500583a001900066a00585e00130017990031a5001a00217f003202001a001d080032040015002187003333001a001d9a0032ea0001001dfe0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3330 : Good s t3330 := shift hs t3330 35218731860000 0x690074e500080001a20057d700050001020057fa001c00019300583a000900011400585e001200078300323f00150004a1003192000a00081a003290000f0006a00031f400180007a7003202000d000659003204001a0006a70032a9000700063b00321e000500052e00324800020007a5003333001600066a0032ea000d0006810033b6000d001c370016ab00180017990012d8001700137300130d000f00217f0017b80009001d080013d10013001d7b0017f60013001cdc0017f4001b0018c40013bb00130018c2001826001400218700235e0005001d9a001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3331 : Good s t3331 := shift hs t3331 35218731860000 0xb400587b00100001a20057d7000a0001020057fa001800019300583a001700011400585e000a0002dc00349f000700078300323f00120004450031ac001d0005d40031a800030004a100319200120005ba0031cd00090004c00031ba00120006150031a600180004980031a5000d0006050031db00190005090031f9000200081a003290001e0006a00031f4000f0007a7003202001600065900320400100006a70032a9000300063b00321e000d00052e00324800180007a5003333000800066a0032ea000d0006810033b6001d001c370016ab0006001c3a00127c00030017ff0012fc00060017990012d8001200137300130d0017001c62001a5b00090018500015e2001b00186e001a890002001d080013d10002001d7b0017f6000b001cdc0017f400010018c40013bb00030018c2001826000b00218700235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3332 : Good s t3332 := shift hs t3332 35218731860993 0x10b0074e500030006a50057d7000e00052e00583a001900064200585e00130019f30031a5001a001915003202001a001e9400320400150018c4003333001a0018c20032ea0001001cce0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3333 : Good s t3333 := shift hs t3333 35218731861024 0x1020074e500030006a00057d7000e00063b00583a001900052e00585e00130018780031a5001a001d13003202001a0019150032040015001cdc003333001a0018c40032ea00010018c20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3334 : Good s t3334 := shift hs t3334 35218731860992 0x670074e500080001960057d7000500019a0057fa001c00010200583a000900010b00585e001200064800323f00150006d6003192000a00087d003290000f0008750031f400180006a0003202000d0006a5003204001a0008840032a900070006a700321e00050006c9003248000200063b003333001600052e0032ea000d0006420033b6000d001da80016ab00180018780012d800170019f300130d000f001d130017b800090019150013d10013001e940017f60013001dba0017f4001b0019d20013bb0013001f320018260014001cdc00235e00050018c4001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3335 : Good s t3335 := shift hs t3335 35218731860992 0xd600587b00100001960057d7000a00019a0057fa001800010200583a001700010b00585e000a00020200349f000700064800323f001200049c0031ac001d0006cc0031a800030006d600319200120004a10031cd00090004e50031ba00120006410031a6001800064d0031a5000d0004980031db00190004e20031f9000200087d003290001e0008750031f4000f0006a000320200160006a500320400100008840032a900030006a700321e000d0006c9003248001800063b003333000800052e0032ea000d0006420033b6001d001da80016ab000600187900127c00030019b60012fc00060018780012d800120019f300130d0017001799001a5b00090013730015e2001b00183b001a8900020019150013d10002001e940017f6000b001dba0017f400010019d20013bb0003001f32001826000b001cdc00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3336 : Good s t3336 := shift hs t3336 35218731862016 0x19a0074e500030008750057d7000e0006a700583a00190006c900585e00130021360031a5001a002179003202001a0021af0032040015001dba003333001a0019d20032ea0001001f320033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3337 : Good s t3337 := shift hs t3337 35218731860992 0x670074e500020000ea0057e4001c0001960057d7000400019a0057fa001b00010200583a001600010b00585e000d00020200349f001500064800323f000a00049c0031ac000a0006d600319200150006410031a600180004980031db00050004e20031f9000200087d00329000130008750031f400090006a000320200180006a500320400110008840032a900140006a700321e00020006c9003248000c00063b003333000600052e0032ea000b0006420033b6000b001da80016ab00070021360016fc0018001799001a5b001b0013730015e2001300183b001a89001400217900139a00180021af0013970011001d130017b8000e0019150013d1000b001e940017f6000b001dba0017f4001c0019d20013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3338 : Good s t3338 := Bundle.recover ready fiveMask_ok wiredM24R28S2 35 (by decide) t3338 q541 (by decide +kernel) (by decide +kernel)
lemma q3339 : Good s t3339 := shift hs t3339 35218731892737 0x1b20074e500030008070057d7000e00065900583a00190007c500585e00130019b60031a5001a001e21003202001a0023610032040015001d08003333001a001d7b0032ea00010021a40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3340 : Good s t3340 := shift hs t3340 35218731892768 0x1a20074e5000300081a0057d7000e0007a700583a001900065900585e00130018790031a5001a0021df003202001a001e21003204001500217f003333001a001d080032ea0001001d7b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3341 : Good s t3341 := shift hs t3341 35218731892736 0xf60074e500080002520057d700050001960057fa001c0001a200583a00090001b200585e00120007a900323f00150006cc003192000a0009a6003290000f00087d0031f4001800081a003202000d000807003204001a0008750032a900070006a000321e00050006a500324800020007a700333300160006590032ea000d0007c50033b6000d00231c0016ab00180018790012d800170019b600130d000f0021df0017b80009001e210013d100130023610017f60013001d130017f4001b0019150013bb0013001e94001826001400217f00235e0005001d08001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3342 : Good s t3342 := shift hs t3342 35218731892736 0x16600587b00100002520057d7000a0001960057fa00180001a200583a00170001b200585e000a0002ac00349f00070007a900323f00120006840031ac001d00081f0031a800030006cc00319200120005d40031cd00090005f70031ba00120007f90031a600180006410031a5000d0006150031db00190006230031f900020009a6003290001e00087d0031f4000f00081a003202001600080700320400100008750032a900030006a000321e000d0006a500324800180007a700333300080006590032ea000d0007c50033b6001d00231c0016ab0006001eac00127c0003001ea00012fc00060018790012d800120019b600130d0017001c3a001a5b00090017ff0015e2001b001c78001a890002001e210013d100020023610017f6000b001d130017f400010019150013bb0003001e94001826000b00217f00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cells56 : List ℕ := [rawCell3584, rawCell3585, rawCell3586, rawCell3587, rawCell3588, rawCell3589, rawCell3590, rawCell3591, rawCell3592, rawCell3593, rawCell3594, rawCell3595, rawCell3596, rawCell3597, rawCell3598, rawCell3599, rawCell3600, rawCell3601, rawCell3602, rawCell3603, rawCell3604, rawCell3605, rawCell3606, rawCell3607, rawCell3608, rawCell3609, rawCell3610, rawCell3611, rawCell3612, rawCell3613, rawCell3614, rawCell3615, rawCell3616, rawCell3617, rawCell3618, rawCell3619, rawCell3620, rawCell3621, rawCell3622, rawCell3623, rawCell3624, rawCell3625, rawCell3626, rawCell3627, rawCell3628, rawCell3629, rawCell3630, rawCell3631, rawCell3632, rawCell3633, rawCell3634, rawCell3635, rawCell3636, rawCell3637, rawCell3638, rawCell3639, rawCell3640, rawCell3641, rawCell3642, rawCell3643, rawCell3644, rawCell3645, rawCell3646, rawCell3647]
def group56 : Short.Bucket s stream stride := ⟨cells56,by decide +kernel,directPush (x:=rawCell3584) (by decide +kernel) q3279 (directPush (x:=rawCell3585) (by decide +kernel) q3280 (directPush (x:=rawCell3586) (by decide +kernel) q3281 (directPush (x:=rawCell3587) (by decide +kernel) q3282 (directPush (x:=rawCell3588) (by decide +kernel) q3283 (directPush (x:=rawCell3589) (by decide +kernel) q3284 (directPush (x:=rawCell3590) (by decide +kernel) q3285 (directPush (x:=rawCell3591) (by decide +kernel) q3286 (directPush (x:=rawCell3592) (by decide +kernel) q3287 (directPush (x:=rawCell3593) (by decide +kernel) q3288 (directPush (x:=rawCell3594) (by decide +kernel) q3289 (directPush (x:=rawCell3595) (by decide +kernel) q3290 (directPush (x:=rawCell3596) (by decide +kernel) q3291 (directPush (x:=rawCell3597) (by decide +kernel) q3292 (directPush (x:=rawCell3598) (by decide +kernel) q3293 (directPush (x:=rawCell3599) (by decide +kernel) q3294 (directPush (x:=rawCell3600) (by decide +kernel) q3295 (directPush (x:=rawCell3601) (by decide +kernel) q3296 (directPush (x:=rawCell3602) (by decide +kernel) q3297 (directPush (x:=rawCell3603) (by decide +kernel) q3298 (directPush (x:=rawCell3604) (by decide +kernel) q3299 (directPush (x:=rawCell3605) (by decide +kernel) q3300 (directPush (x:=rawCell3606) (by decide +kernel) q3301 (directPush (x:=rawCell3607) (by decide +kernel) q3302 (directPush (x:=rawCell3608) (by decide +kernel) q3303 (directPush (x:=rawCell3609) (by decide +kernel) q3304 (directPush (x:=rawCell3610) (by decide +kernel) q3305 (directPush (x:=rawCell3611) (by decide +kernel) q3306 (directPush (x:=rawCell3612) (by decide +kernel) q3307 (directPush (x:=rawCell3613) (by decide +kernel) q3308 (directPush (x:=rawCell3614) (by decide +kernel) q3309 (directPush (x:=rawCell3615) (by decide +kernel) q3310 (directPush (x:=rawCell3616) (by decide +kernel) q3311 (directPush (x:=rawCell3617) (by decide +kernel) q3312 (directPush (x:=rawCell3618) (by decide +kernel) q3313 (directPush (x:=rawCell3619) (by decide +kernel) q3314 (directPush (x:=rawCell3620) (by decide +kernel) q3315 (directPush (x:=rawCell3621) (by decide +kernel) q3316 (directPush (x:=rawCell3622) (by decide +kernel) q3317 (directPush (x:=rawCell3623) (by decide +kernel) q3318 (directPush (x:=rawCell3624) (by decide +kernel) q3319 (directPush (x:=rawCell3625) (by decide +kernel) q3320 (directPush (x:=rawCell3626) (by decide +kernel) q3321 (directPush (x:=rawCell3627) (by decide +kernel) q3322 (directPush (x:=rawCell3628) (by decide +kernel) q3323 (directPush (x:=rawCell3629) (by decide +kernel) q3324 (directPush (x:=rawCell3630) (by decide +kernel) q3325 (directPush (x:=rawCell3631) (by decide +kernel) q3326 (directPush (x:=rawCell3632) (by decide +kernel) q3327 (directPush (x:=rawCell3633) (by decide +kernel) q3328 (directPush (x:=rawCell3634) (by decide +kernel) q3329 (directPush (x:=rawCell3635) (by decide +kernel) q3330 (directPush (x:=rawCell3636) (by decide +kernel) q3331 (directPush (x:=rawCell3637) (by decide +kernel) q3332 (directPush (x:=rawCell3638) (by decide +kernel) q3333 (directPush (x:=rawCell3639) (by decide +kernel) q3334 (directPush (x:=rawCell3640) (by decide +kernel) q3335 (directPush (x:=rawCell3641) (by decide +kernel) q3336 (directPush (x:=rawCell3642) (by decide +kernel) q3337 (directPush (x:=rawCell3643) (by decide +kernel) q3338 (directPush (x:=rawCell3644) (by decide +kernel) q3339 (directPush (x:=rawCell3645) (by decide +kernel) q3340 (directPush (x:=rawCell3646) (by decide +kernel) q3341 (directPush (x:=rawCell3647) (by decide +kernel) q3342 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q3343 : Good s t3343 := shift hs t3343 35218731893760 0x1960074e5000300087d0057d7000e0006a000583a00190006a500585e00130021160031a5001a0021db003202001a0021840032040015001d13003333001a0019150032ea0001001e940033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3344 : Good s t3344 := shift hs t3344 35218731892736 0xf60074e500020001770057e4001c0002520057d700040001960057fa001b0001a200583a00160001b200585e000d0002ac00349f00150007a900323f000a0006840031ac000a0006cc00319200150007f90031a600180006150031db00050006230031f900020009a6003290001300087d0031f4000900081a003202001800080700320400110008750032a900140006a000321e00020006a5003248000c0007a700333300060006590032ea000b0007c50033b6000b00231c0016ab00070021160016fc0018001c3a001a5b001b0017ff0015e20013001c78001a8900140021db00139a001800218400139700110021df0017b8000e001e210013d1000b0023610017f6000b001d130017f4001c0019150013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3345 : Good s t3345 := Bundle.recover ready fiveMask_ok wiredM24R28S2 40 (by decide) t3345 q548 (by decide +kernel) (by decide +kernel)
lemma q3346 : Good s t3346 := Bundle.recover ready fiveMask_ok wiredM24R28S2 45 (by decide) t3346 q549 (by decide +kernel) (by decide +kernel)
lemma q3347 : Good s t3347 := shift hs t3347 35218731925504 0x2520074e500030009a60057d7000e00081a00583a001900080700585e001300213e0031a5001a002591003202001a0025cc00320400150021df003333001a001e210032ea00010023610033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3348 : Good s t3348 := Bundle.recover ready fiveMask_ok wiredM24R28S2 50 (by decide) t3348 q552 (by decide +kernel) (by decide +kernel)
lemma q3349 : Good s t3349 := Bundle.recover ready fiveMask_ok wiredM24R28S2 55 (by decide) t3349 q553 (by decide +kernel) (by decide +kernel)
lemma q3350 : Good s t3350 := Bundle.recover ready fiveMask_ok wiredM24R28S3 0 (by decide) t3350 q554 (by decide +kernel) (by decide +kernel)
lemma q3351 : Good s t3351 := shift hs t3351 35218732875778 0x1a60074e500030006260057d7000e00066d00583a001900078c00585e0013001c750031a5001a00186e003202001a001c3f0032040015001d05003333001a001d8c0032ea00010021510033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3352 : Good s t3352 := shift hs t3352 35218732875809 0x10a0074e500030005090057d7000e00066c00583a001900066d00585e00130018160031a5001a001850003202001a00186e0032040015001d1e003333001a001d050032ea0001001d8c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3353 : Good s t3353 := shift hs t3353 35218732875840 0x19d0074e500030006050057d7000e00078600583a001900066c00585e0013001bf30031a5001a001c62003202001a0018500032040015002134003333001a001d1e0032ea0001001d050033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3354 : Good s t3354 := shift hs t3354 35218732875808 0x660074e500080000e30057d700050000f00057fa001c00019d00583a000900010a00585e001200075d00323f0015000468003192000a000615003290000f0004980031f40018000605003202000d000509003204001a0006040032a9000700061200321e00050004f60032480002000786003333001600066c0032ea000d00066d0033b6000d001c080016ab0018001bf30012d8001700181600130d000f001c620017b800090018500013d1001300186e0017f60013001c560017f4001b00185a0013bb001300184e001826001400213400235e0005001d1e001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3355 : Good s t3355 := shift hs t3355 35218732875808 0xb200587b00100000e30057d7000a0000f00057fa001800019d00583a001700010a00585e000a0002be00349f000700075d00323f00120005a20031ac001d0004450031a80003000468003192001200059c0031cd000900049e0031ba00120006030031a600180005ed0031a5000d0007510031db00190006530031f90002000615003290001e0004980031f4000f000605003202001600050900320400100006040032a9000300061200321e000d0004f60032480018000786003333000800066c0032ea000d00066d0033b6001d001c080016ab0006001c1e00127c00030018570012fc0006001bf30012d8001200181600130d001700213b001a5b0009001cfa0015e2001b001d38001a8900020018500013d1000200186e0017f6000b001c560017f4000100185a0013bb000300184e001826000b00213400235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3356 : Good s t3356 := shift hs t3356 35218732876801 0x1030074e500030004e20057d7000e0004f600583a001900061b00585e0013001cae0031a5001a001373003202001a00183b003204001500185a003333001a00184e0032ea0001001c7f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3357 : Good s t3357 := shift hs t3357 35218732876832 0xf00074e500030004980057d7000e00061200583a00190004f600585e0013001c5e0031a5001a001799003202001a0013730032040015001c56003333001a00185a0032ea000100184e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3358 : Good s t3358 := shift hs t3358 35218732876800 0x610074e500080000ea0057d700050001840057fa001c0000f000583a000900010300585e00120005dc00323f00150005c3003192000a000641003290000f00064d0031f40018000498003202000d0004e2003204001a0007e30032a9000700060400321e000500062a003248000200061200333300160004f60032ea000d00061b0033b6000d001c6c0016ab0018001c5e0012d80017001cae00130d000f0017990017b800090013730013d1001300183b0017f60013001cef0017f4001b0019090013bb0013001cd10018260014001c5600235e000500185a001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3359 : Good s t3359 := shift hs t3359 35218732876800 0xb700587b00100000ea0057d7000a0001840057fa00180000f000583a001700010300585e000a0001dd00349f00070005dc00323f001200058e0031ac001d00049c0031a800030005c300319200120004680031cd000900048c0031ba00120005c70031a600180007980031a5000d0005ed0031db00190006180031f90002000641003290001e00064d0031f4000f00049800320200160004e200320400100007e30032a9000300060400321e000d00062a003248001800061200333300080004f60032ea000d00061b0033b6001d001c6c0016ab000600173000127c00030018290012fc0006001c5e0012d80012001cae00130d0017001bf3001a5b00090018160015e2001b001c75001a8900020013730013d1000200183b0017f6000b001cef0017f400010019090013bb0003001cd1001826000b001c5600235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3360 : Good s t3360 := shift hs t3360 35218732876800 0x610074e5000200017d0057e4001c0000ea0057d700040001840057fa001b0000f000583a001600010300585e000d0001dd00349f00150005dc00323f000a00058e0031ac000a0005c300319200150005c70031a600180005ed0031db00050006180031f90002000641003290001300064d0031f4000900049800320200180004e200320400110007e30032a9001400060400321e000200062a003248000c00061200333300060004f60032ea000b00061b0033b6000b001c6c0016ab00070023570016fc0018001bf3001a5b001b0018160015e20013001c75001a89001400187800139a00180019f300139700110017990017b8000e0013730013d1000b00183b0017f6000b001cef0017f4001c0019090013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3361 : Good s t3361 := Bundle.recover ready fiveMask_ok wiredM24R28S3 5 (by decide) t3361 q566 (by decide +kernel) (by decide +kernel)
lemma q3362 : Good s t3362 := Bundle.recover ready fiveMask_ok wiredM24R28S3 10 (by decide) t3362 q567 (by decide +kernel) (by decide +kernel)
lemma q3363 : Good s t3363 := shift hs t3363 35218732908545 0x1080074e500030006230057d7000e00050900583a001900062600585e00130018290031a5001a0017ff003202001a001c780032040015001850003333001a00186e0032ea0001001c3f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3364 : Good s t3364 := shift hs t3364 35218732908576 0xe30074e500030006150057d7000e00060500583a001900050900585e00130017300031a5001a001c3a003202001a0017ff0032040015001c62003333001a0018500032ea000100186e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3365 : Good s t3365 := shift hs t3365 35218732908544 0x590074e500080001770057d700050000ea0057fa001c0000e300583a000900010800585e00120005ec00323f001500049c003192000a0007f9003290000f0006410031f40018000615003202000d000623003204001a00064d0032a9000700049800321e00050004e2003248000200060500333300160005090032ea000d0006260033b6000d0021270016ab00180017300012d8001700182900130d000f001c3a0017b800090017ff0013d10013001c780017f600130017990017f4001b0013730013bb001300183b0018260014001c6200235e0005001850001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3366 : Good s t3366 := shift hs t3366 35218732908544 0xc100587b00100001770057d7000a0000ea0057fa00180000e300583a001700010800585e000a0001dc00349f00070005ec00323f00120005aa0031ac001d0006840031a8000300049c00319200120004450031cd000900049f0031ba00120007410031a600180005c70031a5000d0006030031db00190006110031f900020007f9003290001e0006410031f4000f0006150032020016000623003204001000064d0032a9000300049800321e000d0004e2003248001800060500333300080005090032ea000d0006260033b6001d0021270016ab0006001c3700127c0003001c720012fc00060017300012d8001200182900130d0017001c1e001a5b00090018570015e2001b001c40001a8900020017ff0013d10002001c780017f6000b0017990017f400010013730013bb000300183b001826000b001c6200235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3367 : Good s t3367 := shift hs t3367 35218732909568 0xea0074e500030006410057d7000e00049800583a00190004e200585e0013001e0c0031a5001a001879003202001a0019b60032040015001799003333001a0013730032ea000100183b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3368 : Good s t3368 := shift hs t3368 35218732908544 0x590074e500020001790057e4001c0001770057d700040000ea0057fa001b0000e300583a001600010800585e000d0001dc00349f00150005ec00323f000a0005aa0031ac000a00049c00319200150007410031a600180006030031db00050006110031f900020007f900329000130006410031f400090006150032020018000623003204001100064d0032a9001400049800321e00020004e2003248000c00060500333300060005090032ea000b0006260033b6000b0021270016ab0007001e0c0016fc0018001c1e001a5b001b0018570015e20013001c40001a89001400187900139a00180019b60013970011001c3a0017b8000e0017ff0013d1000b001c780017f6000b0017990017f4001c0013730013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3369 : Good s t3369 := Bundle.recover ready fiveMask_ok wiredM24R28S3 15 (by decide) t3369 q574 (by decide +kernel) (by decide +kernel)
lemma q3370 : Good s t3370 := Bundle.recover ready fiveMask_ok wiredM24R28S3 20 (by decide) t3370 q575 (by decide +kernel) (by decide +kernel)
lemma q3371 : Good s t3371 := Bundle.recover ready fiveMask_ok wiredM24R28S3 25 (by decide) t3371 q577 (by decide +kernel) (by decide +kernel)
lemma q3372 : Good s t3372 := Bundle.recover ready fiveMask_ok wiredM24R28S3 30 (by decide) t3372 q578 (by decide +kernel) (by decide +kernel)
lemma q3373 : Good s t3373 := Bundle.recover ready fiveMask_ok wiredM24R28S3 35 (by decide) t3373 q579 (by decide +kernel) (by decide +kernel)
lemma q3374 : Good s t3374 := Bundle.recover ready fiveMask_ok wiredM24R28S3 40 (by decide) t3374 q580 (by decide +kernel) (by decide +kernel)
lemma q3375 : Good s t3375 := shift hs t3375 35218733924353 0x1ae0074e500030006110057d7000e00065300583a001900079100585e0013001d0f0031a5001a001857003202001a001c400032040015001cfa003333001a001d380032ea00010021260033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3376 : Good s t3376 := shift hs t3376 35218733924384 0x1a40074e500030006030057d7000e00075100583a001900065300585e0013001c880031a5001a001c1e003202001a001857003204001500213b003333001a001cfa0032ea0001001d380033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3377 : Good s t3377 := shift hs t3377 35218733924352 0xee0074e500080001790057d7000500017d0057fa001c0001a400583a00090001ae00585e001200076e00323f001500058e003192000a000741003290000f0005c70031f40018000603003202000d000611003204001a0007980032a900070005ed00321e0005000618003248000200075100333300160006530032ea000d0007910033b6000d0021f80016ab0018001c880012d80017001d0f00130d000f001c1e0017b800090018570013d10013001c400017f60013001bf30017f4001b0018160013bb0013001c75001826001400213b00235e0005001cfa001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3378 : Good s t3378 := shift hs t3378 35218733924352 0x14600587b00100001790057d7000a00017d0057fa00180001a400583a00170001ae00585e000a0002d800349f000700076e00323f00120007a40031ac001d0005aa0031a8000300058e00319200120005a20031cd00090005e40031ba001200074f0031a600180007af0031a5000d0008030031db00190007f20031f90002000741003290001e0005c70031f4000f000603003202001600061100320400100007980032a900030005ed00321e000d000618003248001800075100333300080006530032ea000d0007910033b6001d0021f80016ab0006001c0800127c0003001cb20012fc0006001c880012d80012001d0f00130d0017002284001a5b0009001e860015e2001b00211c001a8900020018570013d10002001c400017f6000b001bf30017f400010018160013bb0003001c75001826000b00213b00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3379 : Good s t3379 := shift hs t3379 35218733925376 0x17d0074e500030005c70057d7000e0005ed00583a001900061800585e00130022b10031a5001a001730003202001a0018290032040015001bf3003333001a0018160032ea0001001c750033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3380 : Good s t3380 := shift hs t3380 35218733924352 0xee0074e500020002730057e4001c0001790057d7000400017d0057fa001b0001a400583a00160001ae00585e000d0002d800349f001500076e00323f000a0007a40031ac000a00058e003192001500074f0031a600180008030031db00050007f20031f9000200074100329000130005c70031f40009000603003202001800061100320400110007980032a900140005ed00321e0002000618003248000c00075100333300060006530032ea000b0007910033b6000b0021f80016ab00070022b10016fc0018002284001a5b001b001e860015e2001300211c001a89001400173000139a00180018290013970011001c1e0017b8000e0018570013d1000b001c400017f6000b001bf30017f4001c0018160013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3381 : Good s t3381 := Bundle.recover ready fiveMask_ok wiredM24R28S3 45 (by decide) t3381 q587 (by decide +kernel) (by decide +kernel)
lemma q3382 : Good s t3382 := Bundle.recover ready fiveMask_ok wiredM24R28S3 50 (by decide) t3382 q588 (by decide +kernel) (by decide +kernel)
lemma q3383 : Good s t3383 := Bundle.recover ready fiveMask_ok wiredM24R28S3 55 (by decide) t3383 q589 (by decide +kernel) (by decide +kernel)
lemma q3384 : Good s t3384 := shift hs t3384 35218733957120 0x1790074e500030007410057d7000e00060300583a001900061100585e0013001c6c0031a5001a001c37003202001a001c720032040015001c1e003333001a0018570032ea0001001c400033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3385 : Good s t3385 := Bundle.recover ready fiveMask_ok wiredM24R28S4 0 (by decide) t3385 q596 (by decide +kernel) (by decide +kernel)
lemma q3386 : Good s t3386 := Bundle.recover ready fiveMask_ok wiredM24R28S4 5 (by decide) t3386 q591 (by decide +kernel) (by decide +kernel)
lemma q3387 : Good s t3387 := Bundle.recover ready fiveMask_ok wiredM24R28S4 10 (by decide) t3387 q592 (by decide +kernel) (by decide +kernel)
lemma q3388 : Good s t3388 := Bundle.recover ready fiveMask_ok wiredM24R28S4 15 (by decide) t3388 q593 (by decide +kernel) (by decide +kernel)
lemma q3389 : Good s t3389 := Bundle.recover ready fiveMask_ok wiredM24R28S4 20 (by decide) t3389 q594 (by decide +kernel) (by decide +kernel)
lemma q3390 : Good s t3390 := Bundle.recover ready fiveMask_ok wiredM24R28S4 25 (by decide) t3390 p99 (by decide +kernel) (by decide +kernel)
lemma q3391 : Good s t3391 := shift hs t3391 35218734972928 0x2730074e5000300074f0057d7000e00080300583a00190007f200585e00130024790031a5001a001c08003202001a001cb20032040015002284003333001a001e860032ea000100211c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q3392 : Good s t3392 := Bundle.recover ready fiveMask_ok wiredM24R28S4 30 (by decide) t3392 p100 (by decide +kernel) (by decide +kernel)
lemma p305 : Good s v305 := Short.verify (d:=stride) hs stream_ok v305 [(0x5d3924b40d257d032d73dca24f4afa3ceb42f8c0c30de63ce804e9b3d0d136a538acef50a000000,packedGroup1), (0x300060,packedGroup2), (0x201d500c0aa41101a5606801883cf10000f32d861c5e5147c18c76a6c0003000000000000000000,packedGroup3), (0xea1a98bae3201207e53206f40000e005800000000030001580d006000013000e00040000340f3012,group4), (0x932f8179922f44d5891defb1d76b17bd3bd9849b3b00c549824bb0af0001a0014e1b4a401f507797,group5), (0x90403216004400add0089400003850032999b13c975a002a1299fc91f8c169b859320a3c168c515,group6), (0xaad90562151a7d4a77883580078414020004901503285d447e,group7), (0x103c0200000001000c0c031ebea000000000000000000,group9), (0x9000000000000000000000000000000000000000000000000000000000000000000000,group10), (0xa818c4c1346a00f91000901e00006004b890000000000,group11), (0xc19efe95f147b841ae6688b59f1f5cb42585f8af8aeab6ac033840100000000000000000c0030000,group13), (0x1333af01e0f385a0b4c4523228adc19d512c586385eb3c58188b1a4a64c2cea64c8e9766af3df8ae,group14), (0xef6938e9b0e0d7b38942589f5da09293293c57d7a69e9d2f4fc87602801807000030000036000000,group15), (0x2400038000140000220081a00000e15997c9217f77ae2a50a1e60d4c0e3b791b12b4e33c7a4f602,group16), (0x7336a15224f48d08807e9af0963da434e351668553600f34ec7ec62480007d0000034000000001e0,group17), (0xde800e8009001c0076c00392bab800ed671573db2a7314ca2a26ca366bba293bdb81826f390b00dd,group18), (0x5d004ceb9290c1ea0389034007000d0794b68c00d8008042200240d0809a04ea01b66a061be00000,group19), (0x1fa5a003c00580003ec0a0320c800856492f357e8b216ab56105b0bd254b19436a71b696620e0680,group20), (0xc1800011404818c03c0e3031c0584033c0e02360b1803015e0300209e40f32d7a9ad0000000c000d,group21), (0xa8ec929ca5aae15dbf429754d7f096f580a45c00774800682007aac035a048322023603f013012e0,group22), (0x411b1c5925b677ae19b3a7902da757c0579f76d4d5e3932e74230a19c8145df7f6c683d5cacf60a,group23), (0x70000000000000000000000000000000000001004400180edb134017000,group24), (0x7db46edad4ae7a61aa7458a97386b7a0000000000000020000000000000000000900000000100000,group25), (0x5dd89ebf6571920c31b8c686e05ee050c01f541e4208fb04af68293cda512c50942b0269c0c1e788,group26), (0xe4fc8778a75c814e11074d655699dba880c83caaac64039844ee47be8b97cba94ed4e63ccfcbacc6,group27), (0x4a54413fc409cb5dec8f0468705dcc02f80f1c049d537f69d903ac024b6207782583b4ece29ec0cb,group28), (0xd64de18391d3381055a034112a8c102f8c27b4277f3861c01dc3a922b84745b92dc6dc04b5060355,group29), (0x4f95e6006d687eda8ee988fb8f88bcdd96eae016ae9ecf892d3e0eb8fb9e5104aca37d557042b5d,group30), (0x30d67ccb566e404a83728721a021aa16c66b24706f03c93323d00000001a71baf77206e08207b8f5,group31), (0x8000019432b7c0015d00000842323dd68d845b66d2a5d100d68e0c52f16779470e28229e0,group32), (0x98000000000001300000000000000000060000000001e000000800000000002980000000000,group33), (0x400002c00000000000000000500000000002800000003000000000028000000500000000000164,group34), (0xe000000000000000000038000010000000a0000000000e8000000090000070000,group35), (0x8dd63582f0000000000000000000000000000000,group36), (0x8000000000011d00000000000000000000000200000000000,group37), (0x720c0000000000000000000000000000360300005cce05087d91001d4d8723c00000000000000000,group39), (0x54b21aeaf15ca3b8a789320097d14b3f1ae31079d763d91130b2715130082d8c3766548f0654cb9c,group40), (0x21137517218233c8f874defa304e4f0b7164dd7e86040c3a43e6d50cd1e5cc13d89a99d157a39738,group41), (0x1c0000084d6d170c000000a620dc8b80000000000000000000000a34f7de0a0cd8d072a07f6536,group42), (0x206553544b62fc74da0c76a19ec6126d264a0d6be1b15ec000000180001590c85e80001800000000,group43), (0x2bc94476421a5d79f774aa2ad40d74000000000c89a0793a2f366915bbb943eae15c1b3b7a8436b6,group44), (0xc684270c476b8593929b9db9e11ae8a24eb3242756ef48a25e6bbb23eee69103db85f525d212888a,group45), (0xb863aac569f5e633faac8153c830e4bc84e47a0db9e5a2cd2a0df7b6edfef60b4a788be99ad27048,group46), (0x3f86a11c9c55f7bf0f12e348426898cf8471d93379ce46cab5e7743e5a5394aac726bb65e4289627,group47), (0x381b0180f0780f057663dc8fdc592806c920e5a2e08148baec1603a1515440ac6c9a27e6183b771,group48), (0x301c7750254e8003800e001c04000577d89180010000783b2819c00004000360cdc00008100540e,group49), (0x3a30584771dc7061a54f081720401468ae0b803a000dc3cf56d6c12a83a06aa7b0240778001008c0,group50), (0x8758a328d82f5ae2068479b1b5f48f2b1b4af9e31325b2983ad772ba5e8c9879328f42326de8947b,group51), (0x89cd1ec1a72aadaca115e13997d926bdece316f5a4b5d56dbb4237c31cc8771bb3b3572ccfda682d,group52), (0xece12a70778eb9b62939b93884b1669f578b7962cafb4122637f19cc52fb77a16f41e5f2363caddb,group53), (0x2c10fede8d1d4bb42882f5aad38aaf13262d0ee512cdeb1b785f0af6bcd3735459df95851f695e4e,group54), (0x621b6922159e477a17b489443b6b9d5c970104708aa019f5134052cf463aa72cb213a56e5f8b34e1,group55), (0xbd97895338c5d5be4329e0703433016a06b218e9b650ed9e446c1a29d8b14f0a85f93851cf5ea4b4,group56)] (Packet.join (Packet.join (Packet.add 24 q3343 (Packet.add 15 q3344 (Packet.add 6 q3345 (Packet.add 8 q3346 (Packet.add 25 q3347 (Packet.add 21 q3348 (Packet.add 12 q3349 (Packet.add 4 q3350 (Packet.add 28 q3351 (Packet.add 16 q3352 (Packet.add 23 q3353 (Packet.add 25 q3354 (Packet.add 13 q3355 (Packet.add 22 q3356 (Packet.add 30 q3357 (Packet.add 29 q3358 (partial_zero s))))))))))))))))) (Packet.add 8 q3359 (Packet.add 4 q3360 (Packet.add 20 q3361 (Packet.add 2 q3362 (Packet.add 13 q3363 (Packet.add 12 q3364 (Packet.add 13 q3365 (Packet.add 29 q3366 (Packet.add 27 q3367 (Packet.add 5 q3368 (Packet.add 11 q3369 (Packet.add 28 q3370 (Packet.add 7 q3371 (Packet.add 17 q3372 (Packet.add 17 q3373 (Packet.add 7 q3374 (partial_zero s)))))))))))))))))) (Packet.join (Packet.add 11 q3375 (Packet.add 20 q3376 (Packet.add 16 q3377 (Packet.add 28 q3378 (Packet.add 26 q3379 (Packet.add 19 q3380 (Packet.add 6 q3381 (Packet.add 3 q3382 (Packet.add 2 q3383 (Packet.add 7 q3384 (Packet.add 6 q3385 (Packet.add 11 q3386 (Packet.add 23 q3387 (Packet.add 19 q3388 (Packet.add 29 q3389 (Packet.add 3 q3390 (partial_zero s))))))))))))))))) (Packet.add 15 q3391 (Packet.add 29 q3392 (partial_zero s))))) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
