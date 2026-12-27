module
public import FirstSliceBulk019M00076
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
noncomputable def rawCell9332 : ℕ := by
  run_tac
    let w := short (thin 28 0x17c010ade015b340e2f40095b702503b2d4b78a516e94f2932b0ba12b57265d37594701028a30a50a5725b319cad92f95ad382e1b745bcad8af66e1523f82cdd58598f855b8ad1662ab550296a2b668a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7712 : ℕ := Short.expand stream stride rawCell9332
noncomputable def rawCell9333 : ℕ := by
  run_tac
    let w := short (thin 40 0x6f3020ade029b340c2f40175b7014a9a51e076595434bd9539465bc54a8c654d25cb25d79714332b55625cb8cca22dd2bc52653d7425b2e4cb06eb286020534614ac4ae4a863395b25f2f5a70530b18a328114cdba2ca56c5bac60a90d4176daa2887f0513ab0ab1f0a8315a28c556a5852d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7713 : ℕ := Short.expand stream stride rawCell9333
noncomputable def rawCell9334 : ℕ := by
  run_tac
    let w := short (thin 10 0x1b340194994e0102b230a54cbeaad4c70ba9cf16a3e156a2b4508aad41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7714 : ℕ := Short.expand stream stride rawCell9334
noncomputable def rawCell9335 : ℕ := by
  run_tac
    let w := short (thin 35 0x2f800979c0e2b78046cd036bd00596dc06aa695581d95550d2a8b78aaaebcb855894ae33288b74a99499495d0970b932c5bacaa0081421852992b92998ce55c97cab69c14e5f55616305d86a0b36d516931c2e273c58b370ae1fc156eac2ac7c2ae4568a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7715 : ℕ := Short.expand stream stride rawCell9335
noncomputable def rawCell9336 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 7923)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7716 : ℕ := Short.expand stream stride rawCell9336
noncomputable def rawCell9337 : ℕ := by
  run_tac
    let w := short (thin 10 0x15f801c7fcae52e9731832cca045d3a20ba0fdaaac662e98e050870d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7717 : ℕ := Short.expand stream stride rawCell9337
noncomputable def rawCell9338 : ℕ := by
  run_tac
    let w := short (thin 28 0x16b010d7c0155bc0e2bb00957e024c5f2d654e5531d94f2dd2b117b2b63fe5d1499475d094ab93289e5a5b2974ad8c195a14956058c5b9408af080a92e882cc3f6a9b370bb1fc166eac2d2ae852b198a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7718 : ℕ := Short.expand stream stride rawCell9338
noncomputable def rawCell9339 : ℕ := by
  run_tac
    let w := short (thin 40 0x625020d7c0295bc0c2bb01757e01445a51d8be5949c4bd1a02872a72ca27254c63cb2a16970baf2b568e5cae44a263b2bc5ba53e2f65b47fcb0293286ba12b57265c3cb4a852e95b1832f4292a33a68a374114c2c62c8a045bac10a90c3176e2a289d105107ed4b66e1423f828dd5855d5d0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7719 : ℕ := Short.expand stream stride rawCell9339
noncomputable def rawCell9340 : ℕ := by
  run_tac
    let w := short (thin 10 0x15bc0196e94e5d0972b932ce0145d4000ba83016acdc2e87f050bab0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7720 : ℕ := Short.expand stream stride rawCell9340
noncomputable def rawCell9341 : ℕ := by
  run_tac
    let w := short (thin 35 0x2d60095c00e35f00456f036aec0595f80691695562f9552712aa54e5ad0b4b85a394ab912898eca996e9498bd9711ff2c4a4caa2e84a25c9958f2d2994ba55c60cab0a4a8f00a2e16085d8618b37151690002e20c05884054e7441561fb52d9b85e0fe0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7721 : ℕ := Short.expand stream stride rawCell9341
noncomputable def rawCell9342 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 7929)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7722 : ℕ := Short.expand stream stride rawCell9342
noncomputable def rawCell9343 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5378)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7723 : ℕ := Short.expand stream stride rawCell9343
noncomputable def rawCell9344 : ℕ := by
  run_tac
    let w := short (thin 10 0x1af801b1d94e8bd9731ff2ce0d45d0f1d5a1fcaaa101569d105087ed41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7724 : ℕ := Short.expand stream stride rawCell9344
noncomputable def rawCell9345 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 7932)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7725 : ℕ := Short.expand stream stride rawCell9345
noncomputable def rawCell9346 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 7933)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7726 : ℕ := Short.expand stream stride rawCell9346
noncomputable def rawCell9347 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 7934)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7727 : ℕ := Short.expand stream stride rawCell9347
noncomputable def rawCell9348 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5385)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7728 : ℕ := Short.expand stream stride rawCell9348
noncomputable def rawCell9349 : ℕ := by
  run_tac
    let w := short (thin 10 0x195401ae44ae65b9735032ceb005d0618ba71516abc82e975c50859541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7729 : ℕ := Short.expand stream stride rawCell9349
noncomputable def rawCell9350 : ℕ := by
  run_tac
    let w := short (thin 28 0x1aa010ae001579c0e3070096550250352d6a1a5550b4af5d7970b472b57225d50cca755894ae3328a30a5b32dcada8195a7b3561f005bd600af5821521862cdc5459ac60bb0d4166daa2d2a3c52af20a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7730 : ℕ := Short.expand stream stride rawCell9350
noncomputable def rawCell9351 : ℕ := by
  run_tac
    let w := short (thin 40 0x7d0020ae002979c0c30701765501400281e06a59115a1d93894750d2ca77a548379529e99706425367b8ac822a02a1697cbaf2bd68e5b2e44b0a19946ab12b5c665c4614a865b95b5032f4f66a34610a38dd14cf802cab005b948d49011ab680150830c5138a8ab58c1421a828db5455d478a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7731 : ℕ := Short.expand stream stride rawCell9351
noncomputable def rawCell9352 : ℕ := by
  run_tac
    let w := short (thin 10 0x179c01aebcae558972e332cca26ad0b18ba28116ab182e835050b6a8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7732 : ℕ := Short.expand stream stride rawCell9352
noncomputable def rawCell9353 : ℕ := by
  run_tac
    let w := short (thin 35 0x35400a2d80e2b80045e7036c1c05995406800a1581a95445682aa1a5acf4cb89ee28a08a80a85a59aebca95a3970b912c68665a2ac4a271995918529996e55d40cab3d9a8e513560a46ad808d53400aa82c62e0a0458ac10ae0c3156e2a2ad6305e06a0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7733 : ℕ := Short.expand stream stride rawCell9353
noncomputable def rawCell9354 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5392)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7734 : ℕ := Short.expand stream stride rawCell9354
noncomputable def rawCell9355 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5394)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7735 : ℕ := Short.expand stream stride rawCell9355
noncomputable def rawCell9356 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5408)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7736 : ℕ := Short.expand stream stride rawCell9356
noncomputable def rawCell9357 : ℕ := by
  run_tac
    let w := short (thin 10 0x15c001d0b4ae5a3972b912cda705d3a68ba74116ab042e830c50b8a8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7737 : ℕ := Short.expand stream stride rawCell9357
noncomputable def rawCell9358 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5411)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7738 : ℕ := Short.expand stream stride rawCell9358
noncomputable def rawCell9359 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5413)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7739 : ℕ := Short.expand stream stride rawCell9359
noncomputable def rawCell9360 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5415)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7740 : ℕ := Short.expand stream stride rawCell9360
noncomputable def rawCell9361 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5417)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7741 : ℕ := Short.expand stream stride rawCell9361
noncomputable def rawCell9362 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5419)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7742 : ℕ := Short.expand stream stride rawCell9362
noncomputable def rawCell9363 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5431)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7743 : ℕ := Short.expand stream stride rawCell9363
noncomputable def rawCell9364 : ℕ := by
  run_tac
    let w := short (thin 10 0x22d801cf4cae9ee2b208a84e002ad4610ba8dd16a523568046a0a00541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7744 : ℕ := Short.expand stream stride rawCell9364
noncomputable def rawCell9365 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5435)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7745 : ℕ := Short.expand stream stride rawCell9365
noncomputable def rawCell9366 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5437)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7746 : ℕ := Short.expand stream stride rawCell9366
noncomputable def rawCell9367 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5439)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7747 : ℕ := Short.expand stream stride rawCell9367
noncomputable def rawCell9368 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5441)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7748 : ℕ := Short.expand stream stride rawCell9368
noncomputable def rawCell9369 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5456)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7749 : ℕ := Short.expand stream stride rawCell9369
noncomputable def rawCell9370 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5460)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7750 : ℕ := Short.expand stream stride rawCell9370
noncomputable def rawCell9371 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5464)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7751 : ℕ := Short.expand stream stride rawCell9371
noncomputable def rawCell9372 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5476)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7752 : ℕ := Short.expand stream stride rawCell9372
noncomputable def rawCell9373 : ℕ := by
  run_tac
    let w := short (thin 10 0x1b9401c63cae99a97246254d76c5d2020ba83116b0162e9fe4508d6541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7753 : ℕ := Short.expand stream stride rawCell9373
noncomputable def rawCell9374 : ℕ := by
  run_tac
    let w := short (thin 10 0x1c0001c4e4ae1f72b33352ccf885d3fc0ba40416a2e756a02c50bfc8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7754 : ℕ := Short.expand stream stride rawCell9374
noncomputable def rawCell9375 : ℕ := by
  run_tac
    let w := short (thin 28 0x1ce010c4a015bcc0e3800096e50246b45547cd050d014f9539711392b631e5d16f147a3194b4972887dcab4cd4ad23129b2fc2e0f885baed8af7f81528082ce0c459c370bb4ad16709e2d05cea2c058a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7755 : ℕ := Short.expand stream stride rawCell9375
noncomputable def rawCell9376 : ℕ := by
  run_tac
    let w := short (thin 40 0x47960c4a029bcc0c3800176e50142de81cd68a914121da8d2863e68484a5049e821293897150d2b677a5c8379421a02bd2a72be2725b463cb02de2874632b692e5c0fb94899a95a4625765f8532050a340e14c7c42c976c5bc070a944b177360289010514188ab86e14295a28e13c558b9d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7756 : ℕ := Short.expand stream stride rawCell9376
noncomputable def rawCell9377 : ℕ := by
  run_tac
    let w := short (thin 10 0x1bcc01ca9caea319734972ce6cc5d2388ba47a16b0dc2e92b450c278a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7757 : ℕ := Short.expand stream stride rawCell9377
noncomputable def rawCell9378 : ℕ := by
  run_tac
    let w := short (thin 35 0x39c009f400e3128046f3036e00059b94068b7a1535a2945048287cd0ac9c4b89de94a0de508680a9ca9ca989c97118f2c4b78aa518ca2a4b9583ee51a66a5591894b97e14f3662e20385da258b39b01688e22e11e858bfc0ae4041570622ae1b85e2568a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7758 : ℕ := Short.expand stream stride rawCell9378
noncomputable def rawCell9379 : ℕ := by
  run_tac
    let w := short (thin 10 0x1894018d014e89c97318f2cd0a85d40b0ba81816aff02e901050c188a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7759 : ℕ := Short.expand stream stride rawCell9379
noncomputable def rawCell9380 : ℕ := by
  run_tac
    let w := short (thin 10 0x1f4001c9c4ae9de9720de54c26aad2050ba40e16b01c2e912c50cd80a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7760 : ℕ := Short.expand stream stride rawCell9380
noncomputable def rawCell9381 : ℕ := by
  run_tac
    let w := short (thin 10 0x11e51d4694e1294327a084e0aaad41cd5a86faaa06786a28ea0831e01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7761 : ℕ := Short.expand stream stride rawCell9381
noncomputable def rawCell9382 : ℕ := by
  run_tac
    let w := short (thin 10 0x1bb801c80cae9d097235a54d4405d1938ba76f16ae4c2e9ba45085bd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7762 : ℕ := Short.expand stream stride rawCell9382
noncomputable def rawCell9383 : ℕ := by
  run_tac
    let w := short (thin 10 0x1c6801c4ccae2b42b33a12cccc45d3488ba32716a035569c9850b748a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7763 : ℕ := Short.expand stream stride rawCell9383
noncomputable def rawCell9384 : ℕ := by
  run_tac
    let w := short (thin 28 0x199010cc0015ab80e38d0096ee02477c5558a4a50a594f9599711332b64065d0d89479ee94b2eb288ad0ab4e84ad1ad29b03a2e0cc45ba880af69115264e2cddbc59baf8bb3ae166f562d006aa2b930a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7764 : ℕ := Short.expand stream stride rawCell9384
noncomputable def rawCell9385 : ℕ := by
  run_tac
    let w := short (thin 40 0xa42020cc0029ab80c38d0176ee01486681cef8a905ba1d4f9286c52549e94a480b21294f97132d2b4f98ac9f394214b2bd2b32be2665b480cb01b12873dd2b65d65c15a1489d095a35a576074531cf0a33b114c6622c94405bb880a93d81771da288c9c513b78ab75f14275c28deac5580d541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7765 : ℕ := Short.expand stream stride rawCell9385
noncomputable def rawCell9386 : ℕ := by
  run_tac
    let w := short (thin 10 0x1ab801caccae9ee9732eb2ce12c5d1c90ba3a916aebe2e8eb850bd58a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7766 : ℕ := Short.expand stream stride rawCell9386
noncomputable def rawCell9387 : ℕ := by
  run_tac
    let w := short (thin 35 0x332009f640e3300046ae036e34059bb806a19a153be29416e8298a4aaca7cb83e628a7ce50852ca9cacca98999712032c46c4aa4f74a297595856851a742558d694b81d14f0962e1c405d9ec0b38ed1687242e0ea458b488ae327156ede2add7c5e1d70a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7767 : ℕ := Short.expand stream stride rawCell9387
noncomputable def rawCell9388 : ℕ := by
  run_tac
    let w := short (thin 10 0x1980018a594e8999732032ccdd45d39b0ba76016ad222e8c9c50bb78a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7768 : ℕ := Short.expand stream stride rawCell9388
noncomputable def rawCell9389 : ℕ := by
  run_tac
    let w := short (thin 10 0x1f6401ca7cae3e62b27ce54e9285d1cf0ba3b116ae202e8f6050c768a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7769 : ℕ := Short.expand stream stride rawCell9389
noncomputable def rawCell9390 : ℕ := by
  run_tac
    let w := short (thin 10 0x290801a7c94e7a52b202c84ccaead1c155a39faaaccd568ef6a0b3cd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7770 : ℕ := Short.expand stream stride rawCell9390
noncomputable def rawCell9391 : ℕ := by
  run_tac
    let w := short (thin 10 0x25c00183e20e03543238484d6dead2d8d5a5beaab049569812a0c1ad41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7771 : ℕ := Short.expand stream stride rawCell9391
noncomputable def rawCell9392 : ℕ := by
  run_tac
    let w := short (thin 10 0x188401b474ae7239733b72cc28c5d4f641a3c216a7422e8e5450bec8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7772 : ℕ := Short.expand stream stride rawCell9392
noncomputable def rawCell9393 : ℕ := by
  run_tac
    let w := short (thin 10 0x17ac01b17cae9ce972e472ce6ca0d19a8ba9ec82af8e2e8e84509ca8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7773 : ℕ := Short.expand stream stride rawCell9393
noncomputable def rawCell9394 : ℕ := by
  run_tac
    let w := short (thin 28 0x18d010bd20158e80e2f5809621024f685551a0a530c14f2f12b0c5f2b5a3a5d33f94781d94afdb28a73a5b391cad9db95ab822e26ca0b8518af3351533d904cf0859a238bb0101668ea2d1f1c529d08a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7774 : ℕ := Short.expand stream stride rawCell9394
noncomputable def rawCell9395 : ℕ := by
  run_tac
    let w := short (thin 40 0x8f0020bd20298e80c2f581762101524e51ded0a925f15d3692868d0548d68a4a491527a6970ec92b606a5cc864a26182bc5e253d8be5b3474b067f28703b2b5fb65c4e74a872395b3b72f5704534d0c039e580d36504828c5b9b08a9a10836a0428a7b2011e10ab44714202028d1d455be38a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7775 : ℕ := Short.expand stream stride rawCell9395
noncomputable def rawCell9396 : ℕ := by
  run_tac
    let w := short (thin 10 0x18e80197894e81d972fdb2cdad05d0918ba12516a88e2e804050a3a8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7776 : ℕ := Short.expand stream stride rawCell9396
noncomputable def rawCell9397 : ℕ := by
  run_tac
    let w := short (thin 35 0x31a009a8c0e2f480463a036bd605988406c939557b429497c5291a0aabd34b881a94b219289860a997894962f970d1d2c59fcaa40eca27ed95939d299c8e55cedcab5c114ed682e0d845dd084135021682462e04945899a8ae9ec8167842ad11c5e0080a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7777 : ℕ := Short.expand stream stride rawCell9397
noncomputable def rawCell9398 : ℕ := by
  run_tac
    let w := short (thin 10 0x17a401b0c14e62f972d1d2cc4085d2b58ba54e16a66a2ea7b2009e10a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7778 : ℕ := Short.expand stream stride rawCell9398
noncomputable def rawCell9399 : ℕ := by
  run_tac
    let w := short (thin 10 0x1a8c01bd34ae81a9732192cda345d4d0c1a9e582a6c22ea84200a810a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7779 : ℕ := Short.expand stream stride rawCell9399
noncomputable def rawCell9400 : ℕ := by
  run_tac
    let w := short (thin 10 0x23c0019b494e35a2b292454e2705d4780ba8e116a1b956a46c5085f541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7780 : ℕ := Short.expand stream stride rawCell9400
noncomputable def rawCell9401 : ℕ := by
  run_tac
    let w := short (thin 10 0x21a801a9a14e3be2b2d3054e08c5d40c8ba83216a03b56a1a450832d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7781 : ℕ := Short.expand stream stride rawCell9401
noncomputable def rawCell9402 : ℕ := by
  run_tac
    let w := short (thin 10 0x25ac018dd20e7b42b343e54c922ad13455a292aaa86756871ea0a1fd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7782 : ℕ := Short.expand stream stride rawCell9402
noncomputable def rawCell9403 : ℕ := by
  run_tac
    let w := short (thin 10 0x25d80195394e4ab2b30a454caa6ad3258ba0cdaaa08d5680eea0abfd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7783 : ℕ := Short.expand stream stride rawCell9403
noncomputable def rawCell9404 : ℕ := by
  run_tac
    let w := short (thin 10 0x25180191694e7c82b295654dfa05d5298ba64b16a7c356811aa081dd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7784 : ℕ := Short.expand stream stride rawCell9404
noncomputable def rawCell9405 : ℕ := by
  run_tac
    let w := short (thin 28 0x4580111280166600e4a300997602524e554fd9052d014f2d32b045a534a9cad0f320754d28b0ac509f20ab25594d85229a797561fa05b954d4fa53152c962cc336a983ed5b7e0166431550f86a2823541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7785 : ℕ := Short.expand stream stride rawCell9405
noncomputable def rawCell9406 : ℕ := by
  run_tac
    let w := short (thin 40 0x3696112802a6600c4a301797601418fa9e49ca9269a1d95e2867ec8485bd049cba122762b0f925340050c92b2025a02bc5a653c8b4ab1539501e6406a9a536158ac3e41484ab29b0a4574f2ea341d8a387414cfd02c8aa6ab8d6d49a17176c1f50992c51066d4b07da82fc028c862a59f0d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7786 : ℕ := Short.expand stream stride rawCell9406
noncomputable def rawCell9407 : ℕ := by
  run_tac
    let w := short (thin 10 0x26600196994e54d2b30ac54d872ad3830ba79716a0fb569f805090c541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7787 : ℕ := Short.expand stream stride rawCell9407
noncomputable def rawCell9408 : ℕ := by
  run_tac
    let w := short (thin 10 0x225001ad014e22d2b254e54dbc05d03ad5a030aab4a62e992c50866d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7788 : ℕ := Short.expand stream stride rawCell9408
noncomputable def rawCell9409 : ℕ := by
  run_tac
    let w := short (thin 10 0x29000193b14e0014324ac84e5b6ad41d8ba87416a35b56a85c50b07d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7789 : ℕ := Short.expand stream stride rawCell9409
noncomputable def rawCell9410 : ℕ := by
  run_tac
    let w := short (thin 10 0xda51caf14e16f43272e84d72ead27fd5a52baaaf8d569516a0c26d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7790 : ℕ := Short.expand stream stride rawCell9410
noncomputable def rawCell9411 : ℕ := by
  run_tac
    let w := short (thin 10 0x325182a20e4334329d884d4cead26cd5a4a7aaaef75693dea0bf5d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7791 : ℕ := Short.expand stream stride rawCell9411
noncomputable def rawCell9412 : ℕ := by
  run_tac
    let w := short (thin 10 0x28dc01ca294e9272b220c84c5e2ad07f55a0d6aaa6d95683caa0a15541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7792 : ℕ := Short.expand stream stride rawCell9412
noncomputable def rawCell9413 : ℕ := by
  run_tac
    let w := short (thin 10 0x7d651b80a0e0c7d728abaccaaf0d49ed5a9f3aaa1f586817b00996601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7793 : ℕ := Short.expand stream stride rawCell9413
noncomputable def rawCell9414 : ℕ := by
  run_tac
    let w := short (thin 10 0x7651c4114e0404327d884e22ead44ad5a1fdc2a6a7868d4b00c47601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7794 : ℕ := Short.expand stream stride rawCell9414
noncomputable def rawCell9415 : ℕ := by
  run_tac
    let w := short (thin 10 0x27740194d14e03343208084d1e2ad46a55a895aaa6e9868d4f009a9601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7795 : ℕ := Short.expand stream stride rawCell9415
noncomputable def rawCell9416 : ℕ := by
  run_tac
    let w := short (thin 10 0x27240194694e02043206684d246ad46855a8d4aaa6eb868dd3009a9e01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7796 : ℕ := Short.expand stream stride rawCell9416
noncomputable def rawCell9417 : ℕ := by
  run_tac
    let w := short (thin 10 0x26e00193914e03143204084d0e6ad46555a8d0aaa6b1868dd7009ba601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7797 : ℕ := Short.expand stream stride rawCell9417
noncomputable def rawCell9418 : ℕ := by
  run_tac
    let w := short (thin 10 0x2a3c01ae814e3ac43206284e0e2ad0e1e1a8caaab08b868d63009bae01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7798 : ℕ := Short.expand stream stride rawCell9418
noncomputable def rawCell9419 : ℕ := by
  run_tac
    let w := short (thin 28 0x5630110ae01616c0e5478099b80254412d4430a530314f2222b0ba05349c8ad3e594766b28a50a508eb10b018a0d02041b07d5620e2aba1cd4f1c3c1319554e342a994161b968aa72cf552117029ac601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7799 : ℕ := Short.expand stream stride rawCell9419
noncomputable def rawCell9420 : ℕ := by
  run_tac
    let w := short (thin 40 0x8430210ae02a16c0c5478179b801483b29e8825904615d0ce286218549284a48a815217f2b030253617caca521426062bc44453d740ab1391507cb286cd6534a14ac1d620803141a0408760faa3433d43446a8d0715490e6ab8c8609882ab710350a32aa146854b282c032d150e59ea5c22e01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7800 : ℕ := Short.expand stream stride rawCell9420
noncomputable def rawCell9421 : ℕ := by
  run_tac
    let w := short (thin 10 0x284401a4994e2862b326a54e1eaad267d5a89daab30956a536a0936e01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7801 : ℕ := Short.expand stream stride rawCell9421
noncomputable def rawCell9422 : ℕ := by
  run_tac
    let w := short (thin 10 0x20f001cb54ae2c12b250c54d256ad24f55a4cfaab2cf56a612a0ca6d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7802 : ℕ := Short.expand stream stride rawCell9422
noncomputable def rawCell9423 : ℕ := by
  run_tac
    let w := short (thin 10 0x1c3401cb9cae2852b258254d69ead24955a49eaab2d156a59ea0cc2541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7803 : ℕ := Short.expand stream stride rawCell9423
noncomputable def rawCell9424 : ℕ := by
  run_tac
    let w := short (thin 10 0x216c0191114e66b2b250a54e606ad43f55a492aaa50586a5a2a0cb3d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7804 : ℕ := Short.expand stream stride rawCell9424
noncomputable def rawCell9425 : ℕ := by
  run_tac
    let w := short (thin 28 0x3c0010dc80163180e42d80970d024d752d504ca51cc14f3972b04445365ce5d55f9477cb28a8985099acab14294d2c129a7a5562606abad3d4f87ea9292554d27aa996261ba16aa73db550a0b02cb4541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7805 : ℕ := Short.expand stream stride rawCell9425
noncomputable def rawCell9426 : ℕ := by
  run_tac
    let w := short (thin 40 0x714020dc802a3180c42d81770d01442929daea594074bd84c946826548430a4c2b4b28339703a2534604acc6eca23982bc72e53c888ab4b9cb0abf286f96535130ac33594828529a582574f4aa321d543015a8d30354969eabc1c549439ab692350924aa124f54b2c4c0342d50e7b6a5941601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7806 : ℕ := Short.expand stream stride rawCell9426
noncomputable def rawCell9427 : ℕ := by
  run_tac
    let w := short (thin 10 0x283c01b6614e3012b32c454e77ead2d1d5a930aab3db56a58ea0939601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7807 : ℕ := Short.expand stream stride rawCell9427
noncomputable def rawCell9428 : ℕ := by
  run_tac
    let w := short (thin 10 0x20140185914e44c2b260254dafead36f55a5a3aab42d56a7b6a0cb1d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7808 : ℕ := Short.expand stream stride rawCell9428
noncomputable def rawCell9429 : ℕ := by
  run_tac
    let w := short (thin 10 0x2318019cb94e7cb2b289854e796ad517d5a6deaaa58986a85aa0cf6d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7809 : ℕ := Short.expand stream stride rawCell9429
noncomputable def rawCell9430 : ℕ := by
  run_tac
    let w := short (thin 28 0x430010ff60165fc0e4630098050255072d5bf4a536f94f72f2b072e5342c8ad191a07abf28ae1c509f2cab22614d30129aa0d562796abb5fd4fa2fa92dbd54d68ea99bb61b04ac274b3550b1302d0b541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7810 : ℕ := Short.expand stream stride rawCell9430
noncomputable def rawCell9431 : ℕ := by
  run_tac
    let w := short (thin 40 0x7c9020ff602a5fc0c4630178050148a929ea0e5943a4bd0b4286dfa54904ca489a152a879707de534744ac85f1426df2bce5e53ce5cab05915032340757e535c38ac3e594844c29a60257541aa32b9d4316ea8d3cb549afeabcc0d495a7ab692b509b7aa12d1d4b376c0209580e966a5962601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7811 : ℕ := Short.expand stream stride rawCell9431
noncomputable def rawCell9432 : ℕ := by
  run_tac
    let w := short (thin 10 0x292001d0b14e70e2b20b684eacead3c2d5a000c2a09586a966a0969601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7812 : ℕ := Short.expand stream stride rawCell9432
noncomputable def rawCell9433 : ℕ := by
  run_tac
    let w := short (thin 10 0x25fc01b9794eabf2b2e1c54eafead001e1a785aaa6ed86812b00d2cd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7813 : ℕ := Short.expand stream stride rawCell9433
noncomputable def rawCell9434 : ℕ := by
  run_tac
    let w := short (thin 28 0x63f0115000140ea5e4bf809a480243265546fd0521aa0f453430e5e536858ad38e20732340a62280aafcab38714d05b41b479562afeabd59d4f003c12f0b54c003099c061b056c26715850ddb02825601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7814 : ℕ := Short.expand stream stride rawCell9434
noncomputable def rawCell9435 : ℕ := by
  run_tac
    let w := short (thin 40 0xa4e0215000280ea5c4bf817a48014b7d29c64ca92b295d92228637e849bf4a4bce95294e2b055c834fbcacb6014243543c8a683dcbcab50b15071c406646834c450c55f94870e29a0b68768f2a3395d4375ca8d57f54aaceabcf2d496bfab73bf509e16a100060b380c020ad80ce2b059bb601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7815 : ℕ := Short.expand stream stride rawCell9435
noncomputable def rawCell9436 : ℕ := by
  run_tac
    let w := short (thin 10 0xea51a29a0e32343262284d0bf0d074e1a0e8c2a70186815b009c5601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7816 : ℕ := Short.expand stream stride rawCell9436
noncomputable def rawCell9437 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3277)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7817 : ℕ := Short.expand stream stride rawCell9437
noncomputable def rawCell9438 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5484)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7818 : ℕ := Short.expand stream stride rawCell9438
noncomputable def rawCell9439 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5485)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7819 : ℕ := Short.expand stream stride rawCell9439
noncomputable def rawCell9440 : ℕ := by
  run_tac
    let w := short (thin 10 0x278401c6314e29a2b310454d076ad45955a1acc2b1a956a256a08fee01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7820 : ℕ := Short.expand stream stride rawCell9440
noncomputable def rawCell9441 : ℕ := by
  run_tac
    let w := short (thin 10 0x20100193894e28d2b253454c08aad459d5a8b2aab1a156a352a0c4ad41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7821 : ℕ := Short.expand stream stride rawCell9441
noncomputable def rawCell9442 : ℕ := by
  run_tac
    let w := short (thin 10 0x1c200192814e2722b251a54c056ad45855a8b3aab19556a342a0c6a541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7822 : ℕ := Short.expand stream stride rawCell9442
noncomputable def rawCell9443 : ℕ := by
  run_tac
    let w := short (thin 10 0x215c01b0314e5d02b24e454d0eaad0d461a8b0aaa38786a32aa0c68541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7823 : ℕ := Short.expand stream stride rawCell9443
noncomputable def rawCell9444 : ℕ := by
  run_tac
    let w := short (thin 28 0x39101105a015b900e42b809708024d5d2d6132553c014f3982b0c0c534940ad1cb94722228b2e7289740ab13914d28d29b0875610eaab80ad4f1a8c1316154e2cea9c3f55b492aa693d55070f02c65541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7824 : ℕ := Short.expand stream stride rawCell9444
noncomputable def rawCell9445 : ℕ := by
  run_tac
    let w := short (thin 40 0x70e02105a029b900c42b8177080143df29daba59401cbd0af2870992c8338a4c3fcb21272b10672b45fcacc734a27802bc73053d818ab1281503972864445365ce5c2e814827229a51a57610ea3421543420a8c875548056abc33d49446ab68d350a2c2a1459d4b87ea8292550d27aa58e1e01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7825 : ℕ := Short.expand stream stride rawCell9445
noncomputable def rawCell9446 : ℕ := by
  run_tac
    let w := short (thin 10 0x23d001b4214e96a97292654d596ad2ced5a92daaa93d56933ea0c4ed41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7826 : ℕ := Short.expand stream stride rawCell9446
noncomputable def rawCell9447 : ℕ := by
  run_tac
    let w := short (thin 10 0x17840182b14e9739732d52cc5baad2c2d5a59daaa92556927aa0a67d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7827 : ℕ := Short.expand stream stride rawCell9447
noncomputable def rawCell9448 : ℕ := by
  run_tac
    let w := short (thin 10 0x1b90019cc14e2222b32e72cd5cead48fd5a585aab0fd56924aa0a4f541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7828 : ℕ := Short.expand stream stride rawCell9448
noncomputable def rawCell9449 : ℕ := by
  run_tac
    let w := short (thin 28 0x2e8010f50015fec0e3720095e10248152d42d0a535994f6df2b0730534158ad39794739728a164508888ab4b9cad96a95aa315615ceab8b754f91fa92b0b54d676a9d17d5b6deaa6b475521faa2a49541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7829 : ℕ := Short.expand stream stride rawCell9449
noncomputable def rawCell9450 : ℕ := by
  run_tac
    let w := short (thin 40 0x5e2020f50029fec0c3720175e10141ff29d02a592b34bd0d728616854a13254af34b2a7997150f2b60ce5cabcca26b32bcdbe53ce60ab02b15072f28672e5342c8ac11114897395b2d52f5462a32a6d43165a8cae75485baaba1d549015ab6045509616a12ced4ba2fa82dbd50d68ea5c3f541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7830 : ℕ := Short.expand stream stride rawCell9450
noncomputable def rawCell9451 : ℕ := by
  run_tac
    let w := short (thin 10 0x24c401cf614e0b22b2d9854dd72ad3b9d5aab1aaadbd56968ea0c98541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7831 : ℕ := Short.expand stream stride rawCell9451
noncomputable def rawCell9452 : ℕ := by
  run_tac
    let w := short (thin 10 0x1fec01b6f94e3972b216454dcaead002e1a773aab45f569b7aa0ad1d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7832 : ℕ := Short.expand stream stride rawCell9452
noncomputable def rawCell9453 : ℕ := by
  run_tac
    let w := short (thin 28 0x546011514016a000e3fd809931024f1f2d6488a523ca0f435430dbe5367b0ad229a0772f28b42c508e5cab05914d6cc29b46b561caeabbae54f005c12ee754eac6a9801e1b785aa60018528bea2b6f541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7833 : ℕ := Short.expand stream stride rawCell9453
noncomputable def rawCell9454 : ℕ := by
  run_tac
    let w := short (thin 40 0x97d02151402aa000c3fd81793101453d29de3e5911f15d91a2872445482d0a497c1529882b129c536a1e5c94d94247943c86a83db7cab4f6150453406e5e536858ac1cb9480b229ad985768d6a33925436fea8ce57549d72abab9d4916eab6acb509dcea1558d4b003c02f0b50c00305d17d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7834 : ℕ := Short.expand stream stride rawCell9454
noncomputable def rawCell9455 : ℕ := by
  run_tac
    let w := short (thin 10 0x2a0001a1aa0e72f2b342c54c32f0d066e1a0dec2a007869e16a0800601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7835 : ℕ := Short.expand stream stride rawCell9455
noncomputable def rawCell9456 : ℕ := by
  run_tac
    let w := short (thin 35 0xa8c00a3e80e545004a80036ff605a4c40694f4b578f95447c52a488aacc4158a8794a5365091e509a1aa096df2b13d854514d0a397942a1629872e5182c8a5b6614ba35a8e1978615cead8b7553565aa819b86037b08802e0e773a9756352c00f0e3c2d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7836 : ℕ := Short.expand stream stride rawCell9456
noncomputable def rawCell9457 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3295)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7837 : ℕ := Short.expand stream stride rawCell9457
noncomputable def rawCell9458 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5486)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7838 : ℕ := Short.expand stream stride rawCell9458
noncomputable def rawCell9459 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5487)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7839 : ℕ := Short.expand stream stride rawCell9459
noncomputable def rawCell9460 : ℕ := by
  run_tac
    let w := short (thin 10 0x276401d2414e2712b318c54d51ead4cc55a246c2b16756a2caa08d6601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7840 : ℕ := Short.expand stream stride rawCell9460
noncomputable def rawCell9461 : ℕ := by
  run_tac
    let w := short (thin 10 0x1c8001a1e94e2502b24e254c596ad4c355a998aab16156a2cea0c59541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7841 : ℕ := Short.expand stream stride rawCell9461
noncomputable def rawCell9462 : ℕ := by
  run_tac
    let w := short (thin 10 0x20b401bc014e6062b24a054d536ad11f61a986aaa35186a2c2a0c59d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7842 : ℕ := Short.expand stream stride rawCell9462
noncomputable def rawCell9463 : ℕ := by
  run_tac
    let w := short (thin 28 0x3f4011208015ea00e416809720024ccb2d435ca556314f6b32b0f005350f4ad36f94739828a0ac509818ab12814d27129b275561536ab8b2d4f23ec1330d54e662a9c8fd5b585aa6b3b5506a302c58541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7843 : ℕ := Short.expand stream stride rawCell9463
noncomputable def rawCell9464 : ℕ := by
  run_tac
    let w := short (thin 40 0x722021208029ea00c41681772001444529d996594fdcbd4282861ae5482bca4c6a4b23dd2b14f32b449cacc514a2ac62bcd6653de00ab21e9506df286730534158ac30314825029a4e25764eaa34a35435bfa8ca9b548596abc21549420ab689350a61aa14cc54b91fa82b0b50d676a58d4601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7844 : ℕ := Short.expand stream stride rawCell9464
noncomputable def rawCell9465 : ℕ := by
  run_tac
    let w := short (thin 10 0x249401ce394e0562b2d0854dbfaad3b1d5a01cc2ab0b569676a0c96d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7845 : ℕ := Short.expand stream stride rawCell9465
noncomputable def rawCell9466 : ℕ := by
  run_tac
    let w := short (thin 10 0x1ea001b5994e3982b20ac54dc92ad54fd5a763aab23f569616a0aced41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7846 : ℕ := Short.expand stream stride rawCell9466
noncomputable def rawCell9467 : ℕ := by
  run_tac
    let w := short (thin 28 0x5430114fe016a280e3d4009925024f0b2d6468a5228a0f479430d6653671cad21aa076df28b3d8508e60ab02b14d68429b439561c92abb7f54fa9fa92ec754c07309802e1b773aa756355247ea2ac2d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7847 : ℕ := Short.expand stream stride rawCell9467
noncomputable def rawCell9468 : ℕ := by
  run_tac
    let w := short (thin 40 0x9830214fe02aa280c3d40179250144e329de165913695d99928723454835ca498115293b2b13105369e65c95694245143c8f283daccab4e3950435406dbe5367b0ac1cc14805629ad08576872a337a54372aa8ce49549bfaabaa6d49165ab6a8f509d8ea100e60b005c02ee750eac6a5c8fd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7848 : ℕ := Short.expand stream stride rawCell9468
noncomputable def rawCell9469 : ℕ := by
  run_tac
    let w := short (thin 10 0x2a2801a3ca0e6df2b33d854c2470d087e1a105c2a00b869dcea0d58d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7849 : ℕ := Short.expand stream stride rawCell9469
noncomputable def rawCell9470 : ℕ := by
  run_tac
    let w := short (thin 35 0xa8600a3880e53f804a8a036f5005a49406938cb57859544da52a468aac9d958a7994a55a50914509a3ca096b32b138e5450d50a36f9429ec298730518158a5b4214ba1ca8e123861536ad8b2d53547aa821f86041708d4fd4e763a9603982c0170e3b9d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7850 : ℕ := Short.expand stream stride rawCell9470
noncomputable def rawCell9471 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3306)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7851 : ℕ := Short.expand stream stride rawCell9471
noncomputable def rawCell9472 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3307)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7852 : ℕ := Short.expand stream stride rawCell9472
noncomputable def rawCell9473 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5488)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7853 : ℕ := Short.expand stream stride rawCell9473
noncomputable def rawCell9474 : ℕ := by
  run_tac
    let w := short (thin 10 0x288c01948a0e43d2b349054dcaaad55055a37dc2b30d56a662a0923601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7854 : ℕ := Short.expand stream stride rawCell9474
noncomputable def rawCell9475 : ℕ := by
  run_tac
    let w := short (thin 10 0x241001d6314e7802b287a54dbd2ad1ad61aaa0aaa47d86a61aa0ccc541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7855 : ℕ := Short.expand stream stride rawCell9475
private noncomputable def wireM77R24S0 : ℕ × ℕ := ⟨(t6379 + ((t6385 + ((t6388 + ((t6389 + ((t6390 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t7716 + ((t7722 + ((t7725 + ((t7726 + ((t7727 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM77R24S0 : Bundle.Follows s 1099511627776 wireM77R24S0.1 wireM77R24S0.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM77R28S0 : ℕ × ℕ := ⟨(v781 + ((v782 + ((v783 + ((v784 + ((v790 + ((v791 + ((v792 + ((v793 + ((v794 + ((v795 + ((v801 + ((v802 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t7723 + ((t7728 + ((t7734 + ((t7735 + ((t7736 + ((t7738 + ((t7739 + ((t7740 + ((t7741 + ((t7742 + ((t7743 + ((t7745 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM77R28S0 : Bundle.Follows s 35184372088832 wireM77R28S0.1 wireM77R28S0.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM77R28S1 : ℕ × ℕ := ⟨(v803 + ((v804 + ((v805 + ((v811 + ((v813 + ((v815 + ((v821 + ((t2972 + ((t4662 + ((t4663 + ((t2990 + ((t4664 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t7746 + ((t7747 + ((t7748 + ((t7749 + ((t7750 + ((t7751 + ((t7752 + ((t7817 + ((t7818 + ((t7819 + ((t7837 + ((t7838 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM77R28S1 : Bundle.Follows s 35184372088832 wireM77R28S1.1 wireM77R28S1.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM77R28S2 : ℕ × ℕ := ⟨(t4665 + ((t3001 + ((t3002 + ((t4666 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t7839 + ((t7851 + ((t7852 + ((t7853 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM77R28S2 : Bundle.Follows s 35184372088832 wireM77R28S2.1 wireM77R28S2.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

lemma q7712 : Good s t7712 := shift hs t7712 38482906973184 0x17c0074e5000800056f0057d700050006cd0057fa001c0005e800583a00090005b700585e00120012e900323f0015001875003192000a001874003290000f00182a0031f4001800109c003202000d001095003204001a001c820032a900070015a700321e000500171c003248000200142800333300160010ff0032ea000d0013fb0033b6000d00522b0016ab001800526c0012d800170054ea00130d000f0051fd0017b80009004d8b0013d100130052e50017f6001300584b0017f4001b00543c0013bb00130057b0001826001400570000235e000500525c001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7713 : Good s t7713 := shift hs t7713 38482906973184 0x6f300587b001000056f0057d7000a0006cd0057fa00180005e800583a00170005b700585e000a001ae400349f00070012e900323f00120015520031ac001d00141f0031a8000300187500319200120014fd0031cd00090015170031ba00120010a30031a600180014e50031a5000d0010240031db00190011e50031f90002001874003290001e00182a0031f4000f00109c00320200160010950032040010001c820032a900030015a700321e000d00171c003248001800142800333300080010ff0032ea000d0013fb0033b6001d00522b0016ab0006004cf200127c0003004e100012fc000600526c0012d800120054ea00130d001700511b001a5b0009004c630015e2001b005264001a890002004d8b0013d100020052e50017f6000b00584b0017f4000100543c0013bb00030057b0001826000b00570000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7714 : Good s t7714 := shift hs t7714 38482906974208 0x6cd0074e5000300182a0057d7000e0015a700583a001900171c00585e00130059550031a5001a00551d003202001a00555e003204001500584b003333001a00543c0032ea00010057b00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7715 : Good s t7715 := shift hs t7715 38482906973184 0x17c0074e500020005e70057e4001c00056f0057d700040006cd0057fa001b0005e800583a00160005b700585e000d001ae400349f00150012e900323f000a0015520031ac000a00187500319200150010a30031a600180010240031db00050011e50031f90002001874003290001300182a0031f4000900109c00320200180010950032040011001c820032a900140015a700321e000200171c003248000c00142800333300060010ff0032ea000b0013fb0033b6000b00522b0016ab00070059550016fc001800511b001a5b001b004c630015e20013005264001a89001400551d00139a001800555e00139700110051fd0017b8000e004d8b0013d1000b0052e50017f6000b00584b0017f4001c00543c0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7716 : Good s t7716 := Bundle.recover ready fiveMask_ok wiredM77R24S0 0 (by decide) t7716 q6379 (by decide +kernel) (by decide +kernel)
lemma q7717 : Good s t7717 := shift hs t7717 38482907004929 0x57e0074e500030013cb0057d7000e000ffa00583a001900138d00585e0013004e100031a5001a0052d3003202001a00575800320400150051c2003333001a0051c70032ea000100573c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7718 : Good s t7718 := shift hs t7718 38482907004928 0x16b0074e500080006be0057d7000500056f0057fa001c00057600583a000900057e00585e00120010fb00323f001500141f003192000a001bd2003290000f0018740031f40018001389003202000d0013cb003204001a00182a0032a9000700109c00321e000500109500324800020012620033330016000ffa0032ea000d00138d0033b6000d0056ff0016ab0018004cf20012d80017004e1000130d000f0056db0017b800090052d30013d100130057580017f600130051fd0017f4001b004d8b0013bb00130052e5001826001400564900235e00050051c2001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7719 : Good s t7719 := shift hs t7719 38482907004928 0x62500587b00100006be0057d7000a00056f0057fa001800057600583a001700057e00585e000a0017c400349f00070010fb00323f00120014040031ac001d0017370031a8000300141f00319200120013680031cd00090013930031ba00120014e20031a600180010a30031a5000d00106f0031db00190010940031f90002001bd2003290001e0018740031f4000f00138900320200160013cb003204001000182a0032a9000300109c00321e000d00109500324800180012620033330008000ffa0032ea000d00138d0033b6001d0056ff0016ab00060052dc00127c00030052d00012fc0006004cf20012d80012004e1000130d0017005111001a5b0009004c520015e2001b0052a4001a8900020052d30013d100020057580017f6000b0051fd0017f40001004d8b0013bb00030052e5001826000b00564900235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7720 : Good s t7720 := shift hs t7720 38482907005952 0x56f0074e500030018740057d7000e00109c00583a001900109500585e00130053940031a5001a00538f003202001a0053bf00320400150051fd003333001a004d8b0032ea00010052e50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7721 : Good s t7721 := shift hs t7721 38482907004928 0x16b0074e500020005700057e4001c0006be0057d7000400056f0057fa001b00057600583a001600057e00585e000d0017c400349f00150010fb00323f000a0014040031ac000a00141f00319200150014e20031a6001800106f0031db00050010940031f90002001bd200329000130018740031f4000900138900320200180013cb003204001100182a0032a9001400109c00321e0002001095003248000c0012620033330006000ffa0032ea000b00138d0033b6000b0056ff0016ab00070053940016fc0018005111001a5b001b004c520015e200130052a4001a89001400538f00139a00180053bf00139700110056db0017b8000e0052d30013d1000b0057580017f6000b0051fd0017f4001c004d8b0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7722 : Good s t7722 := Bundle.recover ready fiveMask_ok wiredM77R24S0 5 (by decide) t7722 q6385 (by decide +kernel) (by decide +kernel)
lemma q7723 : Good s t7723 := Bundle.recover ready fiveMask_ok wiredM77R28S0 0 (by decide) t7723 p781 (by decide +kernel) (by decide +kernel)
noncomputable def cells145 : List ℕ := [rawCell9280, rawCell9281, rawCell9282, rawCell9283, rawCell9284, rawCell9285, rawCell9286, rawCell9287, rawCell9288, rawCell9289, rawCell9290, rawCell9291, rawCell9292, rawCell9293, rawCell9294, rawCell9295, rawCell9296, rawCell9297, rawCell9298, rawCell9299, rawCell9300, rawCell9301, rawCell9302, rawCell9303, rawCell9304, rawCell9305, rawCell9306, rawCell9307, rawCell9308, rawCell9309, rawCell9310, rawCell9311, rawCell9312, rawCell9313, rawCell9314, rawCell9315, rawCell9316, rawCell9317, rawCell9318, rawCell9319, rawCell9320, rawCell9321, rawCell9322, rawCell9323, rawCell9324, rawCell9325, rawCell9326, rawCell9327, rawCell9328, rawCell9329, rawCell9330, rawCell9331, rawCell9332, rawCell9333, rawCell9334, rawCell9335, rawCell9336, rawCell9337, rawCell9338, rawCell9339, rawCell9340, rawCell9341, rawCell9342, rawCell9343]
noncomputable def group145 : Short.Bucket s stream stride := ⟨cells145,by decide +kernel,directPush (x:=rawCell9280) (by decide +kernel) q7660 (directPush (x:=rawCell9281) (by decide +kernel) q7661 (directPush (x:=rawCell9282) (by decide +kernel) q7662 (directPush (x:=rawCell9283) (by decide +kernel) q7663 (directPush (x:=rawCell9284) (by decide +kernel) q7664 (directPush (x:=rawCell9285) (by decide +kernel) q7665 (directPush (x:=rawCell9286) (by decide +kernel) q7666 (directPush (x:=rawCell9287) (by decide +kernel) q7667 (directPush (x:=rawCell9288) (by decide +kernel) q7668 (directPush (x:=rawCell9289) (by decide +kernel) q7669 (directPush (x:=rawCell9290) (by decide +kernel) q7670 (directPush (x:=rawCell9291) (by decide +kernel) q7671 (directPush (x:=rawCell9292) (by decide +kernel) q7672 (directPush (x:=rawCell9293) (by decide +kernel) q7673 (directPush (x:=rawCell9294) (by decide +kernel) q7674 (directPush (x:=rawCell9295) (by decide +kernel) q7675 (directPush (x:=rawCell9296) (by decide +kernel) q7676 (directPush (x:=rawCell9297) (by decide +kernel) q7677 (directPush (x:=rawCell9298) (by decide +kernel) q7678 (directPush (x:=rawCell9299) (by decide +kernel) q7679 (directPush (x:=rawCell9300) (by decide +kernel) q7680 (directPush (x:=rawCell9301) (by decide +kernel) q7681 (directPush (x:=rawCell9302) (by decide +kernel) q7682 (directPush (x:=rawCell9303) (by decide +kernel) q7683 (directPush (x:=rawCell9304) (by decide +kernel) q7684 (directPush (x:=rawCell9305) (by decide +kernel) q7685 (directPush (x:=rawCell9306) (by decide +kernel) q7686 (directPush (x:=rawCell9307) (by decide +kernel) q7687 (directPush (x:=rawCell9308) (by decide +kernel) q7688 (directPush (x:=rawCell9309) (by decide +kernel) q7689 (directPush (x:=rawCell9310) (by decide +kernel) q7690 (directPush (x:=rawCell9311) (by decide +kernel) q7691 (directPush (x:=rawCell9312) (by decide +kernel) q7692 (directPush (x:=rawCell9313) (by decide +kernel) q7693 (directPush (x:=rawCell9314) (by decide +kernel) q7694 (directPush (x:=rawCell9315) (by decide +kernel) q7695 (directPush (x:=rawCell9316) (by decide +kernel) q7696 (directPush (x:=rawCell9317) (by decide +kernel) q7697 (directPush (x:=rawCell9318) (by decide +kernel) q7698 (directPush (x:=rawCell9319) (by decide +kernel) q7699 (directPush (x:=rawCell9320) (by decide +kernel) q7700 (directPush (x:=rawCell9321) (by decide +kernel) q7701 (directPush (x:=rawCell9322) (by decide +kernel) q7702 (directPush (x:=rawCell9323) (by decide +kernel) q7703 (directPush (x:=rawCell9324) (by decide +kernel) q7704 (directPush (x:=rawCell9325) (by decide +kernel) q7705 (directPush (x:=rawCell9326) (by decide +kernel) q7706 (directPush (x:=rawCell9327) (by decide +kernel) q7707 (directPush (x:=rawCell9328) (by decide +kernel) q7708 (directPush (x:=rawCell9329) (by decide +kernel) q7709 (directPush (x:=rawCell9330) (by decide +kernel) q7710 (directPush (x:=rawCell9331) (by decide +kernel) q7711 (directPush (x:=rawCell9332) (by decide +kernel) q7712 (directPush (x:=rawCell9333) (by decide +kernel) q7713 (directPush (x:=rawCell9334) (by decide +kernel) q7714 (directPush (x:=rawCell9335) (by decide +kernel) q7715 (directPush (x:=rawCell9336) (by decide +kernel) q7716 (directPush (x:=rawCell9337) (by decide +kernel) q7717 (directPush (x:=rawCell9338) (by decide +kernel) q7718 (directPush (x:=rawCell9339) (by decide +kernel) q7719 (directPush (x:=rawCell9340) (by decide +kernel) q7720 (directPush (x:=rawCell9341) (by decide +kernel) q7721 (directPush (x:=rawCell9342) (by decide +kernel) q7722 (directPush (x:=rawCell9343) (by decide +kernel) q7723 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q7724 : Good s t7724 := shift hs t7724 38482907037696 0x6be0074e50003001bd20057d7000e00138900583a00190013cb00585e00130053c40031a5001a00583e003202001a00585700320400150056db003333001a0052d30032ea00010057580033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7725 : Good s t7725 := Bundle.recover ready fiveMask_ok wiredM77R24S0 10 (by decide) t7725 q6388 (by decide +kernel) (by decide +kernel)
lemma q7726 : Good s t7726 := Bundle.recover ready fiveMask_ok wiredM77R24S0 15 (by decide) t7726 q6389 (by decide +kernel) (by decide +kernel)
lemma q7727 : Good s t7727 := Bundle.recover ready fiveMask_ok wiredM77R24S0 20 (by decide) t7727 q6390 (by decide +kernel) (by decide +kernel)
lemma q7728 : Good s t7728 := Bundle.recover ready fiveMask_ok wiredM77R28S0 5 (by decide) t7728 p782 (by decide +kernel) (by decide +kernel)
lemma q7729 : Good s t7729 := shift hs t7729 38482908020737 0x6550074e500030010940057d7000e00112700583a001900154d00585e001300564f0031a5001a004c52003202001a0052a40032040015005173003333001a0051660032ea000100570d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7730 : Good s t7730 := shift hs t7730 38482908020736 0x1aa0074e500080005700057d700050005e70057fa001c00060e00583a000900065500585e00120012e600323f0015001552003192000a0014e2003290000f0010a30031f4001800106f003202000d001094003204001a0014e50032a9000700102400321e00050011e5003248000200138e00333300160011270032ea000d00154d0033b6000d005a340016ab001800534f0012d8001700564f00130d000f0051110017b80009004c520013d100130052a40017f6001300511b0017f4001b004c630013bb0013005264001826001400561e00235e0005005173001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7731 : Good s t7731 := shift hs t7731 38482908020736 0x7d000587b00100005700057d7000a0005e70057fa001800060e00583a001700065500585e000a00206300349f00070012e600323f001200228d0031ac001d0014040031a8000300155200319200120014aa0031cd00090016060031ba00120014b50031a600180018b80031a5000d001f850031db00190020a70031f900020014e2003290001e0010a30031f4000f00106f003202001600109400320400100014e50032a9000300102400321e000d0011e5003248001800138e00333300080011270032ea000d00154d0033b6001d005a340016ab000600545100127c000300546c0012fc000600534f0012d8001200564f00130d00170058ec001a5b000900566c0015e2001b005a5b001a890002004c520013d100020052a40017f6000b00511b0017f40001004c630013bb0003005264001826000b00561e00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7732 : Good s t7732 := shift hs t7732 38482908021760 0x5e70074e500030010a30057d7000e00102400583a00190011e500585e00130058e40031a5001a004cf2003202001a004e10003204001500511b003333001a004c630032ea00010052640033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7733 : Good s t7733 := shift hs t7733 38482908020736 0x1aa0074e500020008b60057e4001c0005700057d700040005e70057fa001b00060e00583a001600065500585e000d00206300349f00150012e600323f000a00228d0031ac000a00155200319200150014b50031a60018001f850031db00050020a70031f900020014e200329000130010a30031f4000900106f003202001800109400320400110014e50032a9001400102400321e00020011e5003248000c00138e00333300060011270032ea000b00154d0033b6000b005a340016ab00070058e40016fc00180058ec001a5b001b00566c0015e20013005a5b001a890014004cf200139a0018004e1000139700110051110017b8000e004c520013d1000b0052a40017f6000b00511b0017f4001c004c630013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7734 : Good s t7734 := Bundle.recover ready fiveMask_ok wiredM77R28S0 10 (by decide) t7734 p783 (by decide +kernel) (by decide +kernel)
lemma q7735 : Good s t7735 := Bundle.recover ready fiveMask_ok wiredM77R28S0 15 (by decide) t7735 p784 (by decide +kernel) (by decide +kernel)
lemma q7736 : Good s t7736 := Bundle.recover ready fiveMask_ok wiredM77R28S0 20 (by decide) t7736 p790 (by decide +kernel) (by decide +kernel)
lemma q7737 : Good s t7737 := shift hs t7737 38482908053504 0x5700074e500030014e20057d7000e00106f00583a001900109400585e001300522b0031a5001a0052dc003202001a0052d00032040015005111003333001a004c520032ea00010052a40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7738 : Good s t7738 := Bundle.recover ready fiveMask_ok wiredM77R28S0 25 (by decide) t7738 p791 (by decide +kernel) (by decide +kernel)
lemma q7739 : Good s t7739 := Bundle.recover ready fiveMask_ok wiredM77R28S0 30 (by decide) t7739 p792 (by decide +kernel) (by decide +kernel)
lemma q7740 : Good s t7740 := Bundle.recover ready fiveMask_ok wiredM77R28S0 35 (by decide) t7740 p793 (by decide +kernel) (by decide +kernel)
lemma q7741 : Good s t7741 := Bundle.recover ready fiveMask_ok wiredM77R28S0 40 (by decide) t7741 p794 (by decide +kernel) (by decide +kernel)
lemma q7742 : Good s t7742 := Bundle.recover ready fiveMask_ok wiredM77R28S0 45 (by decide) t7742 p795 (by decide +kernel) (by decide +kernel)
lemma q7743 : Good s t7743 := Bundle.recover ready fiveMask_ok wiredM77R28S0 50 (by decide) t7743 p801 (by decide +kernel) (by decide +kernel)
lemma q7744 : Good s t7744 := shift hs t7744 38482909069312 0x8b60074e500030014b50057d7000e001f8500583a00190020a700585e0013005e5b0031a5001a005451003202001a00546c00320400150058ec003333001a00566c0032ea0001005a5b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7745 : Good s t7745 := Bundle.recover ready fiveMask_ok wiredM77R28S0 55 (by decide) t7745 p802 (by decide +kernel) (by decide +kernel)
lemma q7746 : Good s t7746 := Bundle.recover ready fiveMask_ok wiredM77R28S1 0 (by decide) t7746 p803 (by decide +kernel) (by decide +kernel)
lemma q7747 : Good s t7747 := Bundle.recover ready fiveMask_ok wiredM77R28S1 5 (by decide) t7747 p804 (by decide +kernel) (by decide +kernel)
lemma q7748 : Good s t7748 := Bundle.recover ready fiveMask_ok wiredM77R28S1 10 (by decide) t7748 p805 (by decide +kernel) (by decide +kernel)
lemma q7749 : Good s t7749 := Bundle.recover ready fiveMask_ok wiredM77R28S1 15 (by decide) t7749 p811 (by decide +kernel) (by decide +kernel)
lemma q7750 : Good s t7750 := Bundle.recover ready fiveMask_ok wiredM77R28S1 20 (by decide) t7750 p813 (by decide +kernel) (by decide +kernel)
lemma q7751 : Good s t7751 := Bundle.recover ready fiveMask_ok wiredM77R28S1 25 (by decide) t7751 p815 (by decide +kernel) (by decide +kernel)
lemma q7752 : Good s t7752 := Bundle.recover ready fiveMask_ok wiredM77R28S1 30 (by decide) t7752 p821 (by decide +kernel) (by decide +kernel)
lemma q7753 : Good s t7753 := shift hs t7753 38482940526593 0x6e50074e500030013930057d7000e00146600583a00190017c800585e001300516a0031a5001a004f93003202001a0053c0003204001500539a003333001a0053880032ea00010058070033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7754 : Good s t7754 := shift hs t7754 38482940526624 0x7000074e500030013680057d7000e00178e00583a001900146600585e0013004f710031a5001a005387003202001a004f9300320400150057ce003333001a00539a0032ea00010053880033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7755 : Good s t7755 := shift hs t7755 38482940526592 0x1ce0074e500080006250057d700050006f30057fa001c00070000583a00090006e500585e00120018f100323f0015002255003192000a001737003290000f00141f0031f40018001368003202000d001393003204001a0018750032a900070014fd00321e0005001517003248000200178e00333300160014660032ea000d0017c80033b6000d00550d0016ab0018004f710012d8001700516a00130d000f0053870017b80009004f930013d100130053c00017f600130053fd0017f4001b00503c0013bb00130053de00182600140057ce00235e000500539a001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7756 : Good s t7756 := shift hs t7756 38482940526592 0xb1300587b00100006250057d7000a0006f30057fa001800070000583a00170006e500585e000a0021d100349f00070018f100323f00120022e40031ac001d0020240031a80003002255003192001200218b0031cd00090024320031ba00120014040031a600180015520031a5000d0014aa0031db00190016060031f90002001737003290001e00141f0031f4000f001368003202001600139300320400100018750032a900030014fd00321e000d001517003248001800178e00333300080014660032ea000d0017c80033b6001d00550d0016ab0006004f9900127c0003004f9d0012fc0006004f710012d8001200516a00130d001700539d001a5b0009004fda0015e2001b00553f001a890002004f930013d100020053c00017f6000b0053fd0017f4000100503c0013bb00030053de001826000b0057ce00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7757 : Good s t7757 := shift hs t7757 38482940527616 0x6f30074e5000300141f0057d7000e0014fd00583a001900151700585e00130055420031a5001a005000003202001a00500900320400150053fd003333001a00503c0032ea00010053de0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7758 : Good s t7758 := shift hs t7758 38482940526592 0x1ce0074e500020007d00057e4001c0006250057d700040006f30057fa001b00070000583a00160006e500585e000d0021d100349f00150018f100323f000a0022e40031ac000a00225500319200150014040031a600180014aa0031db00050016060031f90002001737003290001300141f0031f40009001368003202001800139300320400110018750032a900140014fd00321e0002001517003248000c00178e00333300060014660032ea000b0017c80033b6000b00550d0016ab00070055420016fc001800539d001a5b001b004fda0015e2001300553f001a89001400500000139a001800500900139700110053870017b8000e004f930013d1000b0053c00017f6000b0053fd0017f4001c00503c0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7759 : Good s t7759 := shift hs t7759 38482940559360 0x6250074e500030017370057d7000e00136800583a001900139300585e0013004fb90031a5001a0053a5003202001a0053a70032040015005387003333001a004f930032ea00010053c00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7760 : Good s t7760 := shift hs t7760 38482941575168 0x7d00074e500030014040057d7000e0014aa00583a001900160600585e00130056f50031a5001a004f99003202001a004f9d003204001500539d003333001a004fda0032ea000100553f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7761 : Good s t7761 := shift hs t7761 38482974081024 0xb130074e500030020240057d7000e00218b00583a001900243200585e0013005e850031a5001a005e94003202001a005eca0032040015006159003333001a005efe0032ea00010061890033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7762 : Good s t7762 := shift hs t7762 38483980713985 0x6ee0074e500030013cd0057d7000e00149c00583a001900174400585e001300509f0031a5001a004eb6003202001a0052fe00320400150052b5003333001a0052780032ea00010057120033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7763 : Good s t7763 := shift hs t7763 38483980714016 0x71a0074e500030013650057d7000e00184b00583a001900149c00585e0013004ec00031a5001a005220003202001a004eb60032040015005675003333001a0052b50032ea00010052780033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7764 : Good s t7764 := shift hs t7764 38483980713984 0x1990074e500080006600057d700050006ae0057fa001c00071a00583a00090006ee00585e001200195500323f0015001bc0003192000a0016e2003290000f0014250031f40018001365003202000d0013cd003204001a0017480032a900070014ba00321e0005001441003248000200184b003333001600149c0032ea000d0017440033b6000d0053ac0016ab0018004ec00012d8001700509f00130d000f0052200017b80009004eb60013d100130052fe0017f600130052ee0017f4001b004f3d0013bb001300533a001826001400567500235e00050052b5001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7765 : Good s t7765 := shift hs t7765 38483980713984 0xa4200587b00100006600057d7000a0006ae0057fa001800071a00583a00170006ee00585e000a00249500349f000700195500323f00120021190031ac001d001a900031a80003001bc00031920012001d3c0031cd00090020780031ba001200141b0031a600180014620031a5000d00197d0031db001900197e0031f900020016e2003290001e0014250031f4000f00136500320200160013cd00320400100017480032a900030014ba00321e000d001441003248001800184b003333000800149c0032ea000d0017440033b6001d0053ac0016ab0006004f2d00127c0003004f400012fc0006004ec00012d8001200509f00130d001700529f001a5b0009004f670015e2001b00547c001a890002004eb60013d100020052fe0017f6000b0052ee0017f40001004f3d0013bb000300533a001826000b00567500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7766 : Good s t7766 := shift hs t7766 38483980715008 0x6ae0074e500030014250057d7000e0014ba00583a001900144100585e00130053da0031a5001a004f21003202001a004f3800320400150052ee003333001a004f3d0032ea000100533a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7767 : Good s t7767 := shift hs t7767 38483980713984 0x1990074e500020007d90057e4001c0006600057d700040006ae0057fa001b00071a00583a00160006ee00585e000d00249500349f001500195500323f000a0021190031ac000a001bc0003192001500141b0031a6001800197d0031db000500197e0031f900020016e200329000130014250031f4000900136500320200180013cd00320400110017480032a900140014ba00321e0002001441003248000c00184b003333000600149c0032ea000b0017440033b6000b0053ac0016ab00070053da0016fc001800529f001a5b001b004f670015e2001300547c001a890014004f2100139a0018004f3800139700110052200017b8000e004eb60013d1000b0052fe0017f6000b0052ee0017f4001c004f3d0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7768 : Good s t7768 := shift hs t7768 38483980746752 0x6600074e500030016e20057d7000e00136500583a00190013cd00585e0013004f040031a5001a0052c5003202001a0052ef0032040015005220003333001a004eb60032ea00010052fe0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7769 : Good s t7769 := shift hs t7769 38483981762560 0x7d90074e5000300141b0057d7000e00197d00583a001900197e00585e00130055d90031a5001a004f2d003202001a004f40003204001500529f003333001a004f670032ea000100547c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7770 : Good s t7770 := shift hs t7770 38484014268416 0xa420074e50003001a900057d7000e001d3c00583a001900207800585e00130059860031a5001a0059dd003202001a0059fa0032040015005cc1003333001a005a180032ea0001005cd40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7771 : Good s t7771 := shift hs t7771 38485054455808 0x9700074e500030020de0057d7000e00209700583a001900222400585e0013005c120031a5001a005c0c003202001a005c190032040015005e7f003333001a005c5f0032ea0001005e900033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7772 : Good s t7772 := shift hs t7772 38517266710529 0x6210074e5000300115a0057d7000e0011ef00583a00190014a700585e0013004c320031a5001a004ab0003202001a004f510032040015004f30003333001a004f240032ea00010053680033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7773 : Good s t7773 := shift hs t7773 38517266710560 0x5eb0074e500030010fb0057d7000e00149a00583a00190011ef00585e0013004a760031a5001a004ec4003202001a004ab00032040015005356003333001a004f300032ea0001004f240033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7774 : Good s t7774 := shift hs t7774 38517266710528 0x18d0074e500080005e90057d7000500063a0057fa001c0005eb00583a000900062100585e0012001d4b00323f00150019ff003192000a001baf003290000f0018880031f400180010fb003202000d00115a003204001a001c160032a900070012e900321e00050012b9003248000200149a00333300160011ef0032ea000d0014a70033b6000d0051500016ab0018004a760012d80017004c3200130d000f004ec40017b80009004ab00013d10013004f510017f60013004fd60017f4001b004b9f0013bb0013005004001826001400535600235e0005004f30001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7775 : Good s t7775 := shift hs t7775 38517266710528 0x8f000587b00100005e90057d7000a00063a0057fa00180005eb00583a001700062100585e000a001ebe00349f0007001d4b00323f0012001a550031ac001d0019000031a800030019ff00319200120018f10031cd0009001a290031ba00120012720031a600180012300031a5000d0012e60031db00190013d80031f90002001baf003290001e0018880031f4000f0010fb003202001600115a0032040010001c160032a900030012e900321e000d0012b9003248001800149a00333300080011ef0032ea000d0014a70033b6001d0051500016ab0006004a6500127c0003004aa90012fc0006004a760012d80012004c3200130d0017004ef0001a5b0009004ad40015e2001b005091001a890002004ab00013d10002004f510017f6000b004fd60017f40001004b9f0013bb0003005004001826000b00535600235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7776 : Good s t7776 := shift hs t7776 38517266711552 0x63a0074e500030018880057d7000e0012e900583a00190012b900585e00130052430031a5001a004cb2003202001a004cb40032040015004fd6003333001a004b9f0032ea00010050040033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7777 : Good s t7777 := shift hs t7777 38517266710528 0x18d0074e500020006a30057e4001c0005e90057d7000400063a0057fa001b0005eb00583a001600062100585e000d001ebe00349f0015001d4b00323f000a001a550031ac000a0019ff00319200150012720031a600180012e60031db00050013d80031f90002001baf00329000130018880031f400090010fb003202001800115a0032040011001c160032a900140012e900321e00020012b9003248000c00149a00333300060011ef0032ea000b0014a70033b6000b0051500016ab00070052430016fc0018004ef0001a5b001b004ad40015e20013005091001a890014004cb200139a0018004cb40013970011004ec40017b8000e004ab00013d1000b004f510017f6000b004fd60017f4001c004b9f0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7778 : Good s t7778 := shift hs t7778 38517266743296 0x5e90074e50003001baf0057d7000e0010fb00583a001900115a00585e0013004c910031a5001a0050fa003202001a0050dd0032040015004ec4003333001a004ab00032ea0001004f510033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7779 : Good s t7779 := shift hs t7779 38517267759104 0x6a30074e500030012720057d7000e0012e600583a00190013d800585e001300521c0031a5001a004a65003202001a004aa90032040015004ef0003333001a004ad40032ea00010050910033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7780 : Good s t7780 := shift hs t7780 38517300264960 0x8f00074e500030019000057d7000e0018f100583a0019001a2900585e001300542b0031a5001a00547f003202001a0054700032040015005737003333001a0054aa0032ea00010057190033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7781 : Good s t7781 := shift hs t7781 38518340452352 0x86a0074e50003001acb0057d7000e00195500583a0019001c2f00585e00130053b20031a5001a0053a8003202001a0053c10032040015005678003333001a0053f80032ea00010056c00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7782 : Good s t7782 := shift hs t7782 38551626448896 0x96b0074e5000300221c0057d7000e001d4b00583a0019001fb600585e00130058a30031a5001a0058c3003202001a0058ed0032040015005a8e003333001a0058220032ea0001005a9a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7783 : Good s t7783 := shift hs t7783 39582418599937 0x9760074e5000300183e0057d7000e001a4200583a0019001de900585e00130059040031a5001a0051da003202001a00572800320400150056a1003333001a0056960032ea0001005bda0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7784 : Good s t7784 := shift hs t7784 39582418599968 0x9460074e500030017c40057d7000e001d5f00583a0019001a4200585e00130053770031a5001a0055e2003202001a0051da0032040015005a3c003333001a0056a10032ea00010056960033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7785 : Good s t7785 := shift hs t7785 39582418599936 0x4580074e500080008940057d700050009980057fa001c00094600583a000900097600585e0012001ebe00323f0015002458003192000a001b37003290000f00186a0031f400180017c4003202000d00183e003204001a0022480032a90007001ae400321e0005001ded0032480002001d5f0033330016001a420032ea000d001de90033b6000d005a260016ab00180053770012d8001700590400130d000f0055e20017b800090051da0013d100130057280017f600130056d80017f4001b00536f0013bb00130058730018260014005a3c00235e00050056a1001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7786 : Good s t7786 := shift hs t7786 39582418599936 0xb0200587b00100008940057d7000a0009980057fa001800094600583a001700097600585e000a002bf500349f0007001ebe00323f00120025350031ac001d001ef50031a8000300245800319200120021d10031cd00090023f90031ba001200180d0031a60018001d600031a5000d0020630031db00190022b80031f90002001b37003290001e00186a0031f4000f0017c4003202001600183e00320400100022480032a90003001ae400321e000d001ded0032480018001d5f0033330008001a420032ea000d001de90033b6001d005a260016ab00060053ca00127c00030054030012fc00060053770012d8001200590400130d0017005808001a5b00090055a60015e2001b005c6a001a8900020051da0013d100020057280017f6000b0056d80017f4000100536f0013bb0003005873001826000b005a3c00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7787 : Good s t7787 := shift hs t7787 39582418600960 0x9980074e5000300186a0057d7000e001ae400583a0019001ded00585e0013005c770031a5001a005295003202001a00532600320400150056d8003333001a00536f0032ea00010058730033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def cells146 : List ℕ := [rawCell9344, rawCell9345, rawCell9346, rawCell9347, rawCell9348, rawCell9349, rawCell9350, rawCell9351, rawCell9352, rawCell9353, rawCell9354, rawCell9355, rawCell9356, rawCell9357, rawCell9358, rawCell9359, rawCell9360, rawCell9361, rawCell9362, rawCell9363, rawCell9364, rawCell9365, rawCell9366, rawCell9367, rawCell9368, rawCell9369, rawCell9370, rawCell9371, rawCell9372, rawCell9373, rawCell9374, rawCell9375, rawCell9376, rawCell9377, rawCell9378, rawCell9379, rawCell9380, rawCell9381, rawCell9382, rawCell9383, rawCell9384, rawCell9385, rawCell9386, rawCell9387, rawCell9388, rawCell9389, rawCell9390, rawCell9391, rawCell9392, rawCell9393, rawCell9394, rawCell9395, rawCell9396, rawCell9397, rawCell9398, rawCell9399, rawCell9400, rawCell9401, rawCell9402, rawCell9403, rawCell9404, rawCell9405, rawCell9406, rawCell9407]
noncomputable def group146 : Short.Bucket s stream stride := ⟨cells146,by decide +kernel,directPush (x:=rawCell9344) (by decide +kernel) q7724 (directPush (x:=rawCell9345) (by decide +kernel) q7725 (directPush (x:=rawCell9346) (by decide +kernel) q7726 (directPush (x:=rawCell9347) (by decide +kernel) q7727 (directPush (x:=rawCell9348) (by decide +kernel) q7728 (directPush (x:=rawCell9349) (by decide +kernel) q7729 (directPush (x:=rawCell9350) (by decide +kernel) q7730 (directPush (x:=rawCell9351) (by decide +kernel) q7731 (directPush (x:=rawCell9352) (by decide +kernel) q7732 (directPush (x:=rawCell9353) (by decide +kernel) q7733 (directPush (x:=rawCell9354) (by decide +kernel) q7734 (directPush (x:=rawCell9355) (by decide +kernel) q7735 (directPush (x:=rawCell9356) (by decide +kernel) q7736 (directPush (x:=rawCell9357) (by decide +kernel) q7737 (directPush (x:=rawCell9358) (by decide +kernel) q7738 (directPush (x:=rawCell9359) (by decide +kernel) q7739 (directPush (x:=rawCell9360) (by decide +kernel) q7740 (directPush (x:=rawCell9361) (by decide +kernel) q7741 (directPush (x:=rawCell9362) (by decide +kernel) q7742 (directPush (x:=rawCell9363) (by decide +kernel) q7743 (directPush (x:=rawCell9364) (by decide +kernel) q7744 (directPush (x:=rawCell9365) (by decide +kernel) q7745 (directPush (x:=rawCell9366) (by decide +kernel) q7746 (directPush (x:=rawCell9367) (by decide +kernel) q7747 (directPush (x:=rawCell9368) (by decide +kernel) q7748 (directPush (x:=rawCell9369) (by decide +kernel) q7749 (directPush (x:=rawCell9370) (by decide +kernel) q7750 (directPush (x:=rawCell9371) (by decide +kernel) q7751 (directPush (x:=rawCell9372) (by decide +kernel) q7752 (directPush (x:=rawCell9373) (by decide +kernel) q7753 (directPush (x:=rawCell9374) (by decide +kernel) q7754 (directPush (x:=rawCell9375) (by decide +kernel) q7755 (directPush (x:=rawCell9376) (by decide +kernel) q7756 (directPush (x:=rawCell9377) (by decide +kernel) q7757 (directPush (x:=rawCell9378) (by decide +kernel) q7758 (directPush (x:=rawCell9379) (by decide +kernel) q7759 (directPush (x:=rawCell9380) (by decide +kernel) q7760 (directPush (x:=rawCell9381) (by decide +kernel) q7761 (directPush (x:=rawCell9382) (by decide +kernel) q7762 (directPush (x:=rawCell9383) (by decide +kernel) q7763 (directPush (x:=rawCell9384) (by decide +kernel) q7764 (directPush (x:=rawCell9385) (by decide +kernel) q7765 (directPush (x:=rawCell9386) (by decide +kernel) q7766 (directPush (x:=rawCell9387) (by decide +kernel) q7767 (directPush (x:=rawCell9388) (by decide +kernel) q7768 (directPush (x:=rawCell9389) (by decide +kernel) q7769 (directPush (x:=rawCell9390) (by decide +kernel) q7770 (directPush (x:=rawCell9391) (by decide +kernel) q7771 (directPush (x:=rawCell9392) (by decide +kernel) q7772 (directPush (x:=rawCell9393) (by decide +kernel) q7773 (directPush (x:=rawCell9394) (by decide +kernel) q7774 (directPush (x:=rawCell9395) (by decide +kernel) q7775 (directPush (x:=rawCell9396) (by decide +kernel) q7776 (directPush (x:=rawCell9397) (by decide +kernel) q7777 (directPush (x:=rawCell9398) (by decide +kernel) q7778 (directPush (x:=rawCell9399) (by decide +kernel) q7779 (directPush (x:=rawCell9400) (by decide +kernel) q7780 (directPush (x:=rawCell9401) (by decide +kernel) q7781 (directPush (x:=rawCell9402) (by decide +kernel) q7782 (directPush (x:=rawCell9403) (by decide +kernel) q7783 (directPush (x:=rawCell9404) (by decide +kernel) q7784 (directPush (x:=rawCell9405) (by decide +kernel) q7785 (directPush (x:=rawCell9406) (by decide +kernel) q7786 (directPush (x:=rawCell9407) (by decide +kernel) q7787 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q7788 : Good s t7788 := shift hs t7788 39582418632704 0x8940074e50003001b370057d7000e0017c400583a001900183e00585e001300527f0031a5001a0056d0003202001a00568b00320400150055e2003333001a0051da0032ea00010057280033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7789 : Good s t7789 := shift hs t7789 39582419648512 0xa400074e5000300180d0057d7000e00206300583a00190022b800585e0013005fc80031a5001a0053ca003202001a0054030032040015005808003333001a0055a60032ea0001005c6a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7790 : Good s t7790 := shift hs t7790 39582452154368 0xb020074e50003001ef50057d7000e0021d100583a00190023f900585e0013005c260031a5001a005b5a003202001a005b860032040015005e21003333001a005ba00032ea0001005ea80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7791 : Good s t7791 := shift hs t7791 39583492341760 0xad80074e500030020b60057d7000e00249500583a001900254e00585e0013005b8e0031a5001a005b34003202001a005b020032040015005dd6003333001a005b520032ea0001005e460033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7792 : Good s t7792 := shift hs t7792 39616778338304 0xa370074e50003001edc0057d7000e001ebe00583a001900216800585e00130057d30031a5001a005759003202001a00573100320400150059c7003333001a00574d0032ea0001005a850033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7793 : Good s t7793 := shift hs t7793 40681930227712 0xcc10074e500030027630057d7000e002bf500583a0019002f8300585e00130063d10031a5001a005f98003202001a00604e0032040015006220003333001a0061840032ea00010064520033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7794 : Good s t7794 := shift hs t7794 70368744177668 0xae90074e50003001e190057d7000e0020a200583a001900244e00585e0013005ee60031a5001a005ef0003202001a0063230032040015006479003333001a0064780032ea00010069b40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7795 : Good s t7795 := shift hs t7795 70368744177699 0x9dd0074e500030018310057d7000e00209500583a00190020a200585e0013005ad30031a5001a005f2f003202001a005ef0003204001500649a003333001a0064790032ea00010064780033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7796 : Good s t7796 := shift hs t7796 70368744177730 0x9c90074e500030018240057d7000e00208200583a001900209500585e0013005aec0031a5001a005f2b003202001a005f2f003204001500649b003333001a00649a0032ea00010064790033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7797 : Good s t7797 := shift hs t7797 70368744177761 0x9b80074e500030018090057d7000e00209300583a001900208200585e0013005a940031a5001a005f25003202001a005f2b003204001500647e003333001a00649b0032ea000100649a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7798 : Good s t7798 := shift hs t7798 70368744177792 0xa8f0074e50003001b670057d7000e00240e00583a001900209300585e0013005e930031a5001a0062e9003202001a005f25003204001500696b003333001a00647e0032ea000100649b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7799 : Good s t7799 := shift hs t7799 70368744177760 0x5630074e500080008570057d7000500085b0057fa001c000a8f00583a00090009b800585e00120014ec00323f00150016a3003192000a001b9d003290000f0017b90031f40018001b67003202000d001809003204001a001d620032a90007001c0200321e000500181c003248000200240e00333300160020930032ea000d0020820033b6000d005e990016ab0018005e930012d80017005a9400130d000f0062e90017b80009005f250013d10013005f2b0017f600130063a80017f4001b005fc30013bb0013005fc2001826001400696b00235e000500647e001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7800 : Good s t7800 := shift hs t7800 70368744177760 0x84300587b00100008570057d7000a00085b0057fa0018000a8f00583a00170009b800585e000a000ee900349f00070014ec00323f00120016230031ac001d0016650031a800030016a30031920012001a380031cd00090016e70031ba00120017160031a600180017180031a5000d001df60031db0019001a3b0031f90002001b9d003290001e0017b90031f4000f001b6700320200160018090032040010001d620032a90003001c0200321e000d00181c003248001800240e00333300080020930032ea000d0020820033b6001d005e990016ab0006005ec200127c0003005aa10012fc0006005e930012d80012005a9400130d00170062b6001a5b0009005edd0015e2001b005edc001a890002005f250013d10002005f2b0017f6000b0063a80017f40001005fc30013bb0003005fc2001826000b00696b00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7801 : Good s t7801 := shift hs t7801 70368744178691 0xa110074e50003001a2a0057d7000e00181d00583a0019001ecc00585e0013005ed50031a5001a005b2a003202001a005ef80032040015005fdf003333001a005fa80032ea00010063930033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7802 : Good s t7802 := shift hs t7802 70368744178722 0x83c0074e500030014360057d7000e00185800583a001900181d00585e0013005af00031a5001a005af9003202001a005b2a0032040015005fc2003333001a005fdf0032ea0001005fa80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7803 : Good s t7803 := shift hs t7803 70368744178753 0x70d0074e5000300143f0057d7000e00181c00583a001900185800585e0013005c020031a5001a005aed003202001a005af90032040015005fc3003333001a005fc20032ea0001005fdf0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7804 : Good s t7804 := shift hs t7804 70368744178784 0x85b0074e500030017b90057d7000e001c0200583a001900181c00585e0013005fdc0031a5001a005ed9003202001a005aed00320400150063a8003333001a005fc30032ea0001005fc20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7805 : Good s t7805 := shift hs t7805 70368744178752 0x3c00074e500080006e40057d700050008c60057fa001c00085b00583a000900070d00585e001200118600323f00150019aa003192000a00192f003290000f00192e0031f400180017b9003202000d00143f003204001a0020560032a90007001d6200321e00050019e30032480002001c02003333001600181c0032ea000d0018580033b6000d005a2d0016ab0018005fdc0012d80017005c0200130d000f005ed90017b80009005aed0013d10013005af90017f600130063ea0017f4001b0060710013bb001300604800182600140063a800235e0005005fc3001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7806 : Good s t7806 := shift hs t7806 70368744178752 0x71400587b00100006e40057d7000a0008c60057fa001800085b00583a001700070d00585e000a000ce000349f000700118600323f00120012da0031ac001d0013180031a800030019aa00319200120016a30031cd00090013220031ba00120012ff0031a600180017680031a5000d0017180031db00190013a90031f9000200192f003290001e00192e0031f4000f0017b9003202001600143f00320400100020560032a90003001d6200321e000d0019e30032480018001c02003333000800181c0032ea000d0018580033b6001d005a2d0016ab0006005a9500127c00030056700012fc0006005fdc0012d80012005c0200130d0017005e93001a5b0009005a940015e2001b005aec001a890002005aed0013d10002005af90017f6000b0063ea0017f400010060710013bb0003006048001826000b0063a800235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7807 : Good s t7807 := shift hs t7807 70368744179714 0xa0f0074e50003001c630057d7000e00189800583a0019001ef900585e001300603a0031a5001a005bfe003202001a005f8b0032040015006048003333001a005fbe0032ea00010063980033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7808 : Good s t7808 := shift hs t7808 70368744179745 0x8050074e500030016490057d7000e0019e300583a001900189800585e0013005d1a0031a5001a005d39003202001a005bfe0032040015006071003333001a0060480032ea0001005fbe0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7809 : Good s t7809 := shift hs t7809 70368744179776 0x8c60074e5000300192e0057d7000e001d6200583a00190019e300585e00130060400031a5001a00608a003202001a005d3900320400150063ea003333001a0060710032ea00010060480033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7810 : Good s t7810 := shift hs t7810 70368744179744 0x4300074e500080007fb0057d7000500097f0057fa001c0008c600583a000900080500585e001200154f00323f0015001c94003192000a001c76003290000f001cc60031f4001800192e003202000d001649003204001a0023850032a9000700205600321e0005001ca50032480002001d6200333300160019e30032ea000d0018980033b6000d005b610016ab00180060400012d80017005d1a00130d000f00608a0017b80009005d390013d10013005bfe0017f6001300649c0017f4001b0061700013bb00130060b400182600140063ea00235e0005006071001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7811 : Good s t7811 := shift hs t7811 70368744179744 0x7c900587b00100007fb0057d7000a00097f0057fa00180008c600583a001700080500585e000a000f2000349f000700154f00323f00120013400031ac001d00164b0031a80003001c9400319200120019aa0031cd00090016cb0031ba00120015530031a600180019860031a5000d0017680031db00190016550031f90002001c76003290001e001cc60031f4000f00192e003202001600164900320400100023850032a9000300205600321e000d001ca50032480018001d6200333300080019e30032ea000d0018980033b6001d005b610016ab0006005bce00127c00030057c90012fc00060060400012d80012005d1a00130d0017005fdc001a5b0009005c020015e2001b005af0001a890002005d390013d10002005bfe0017f6000b00649c0017f400010061700013bb00030060b4001826000b0063ea00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7812 : Good s t7812 := shift hs t7812 70368744180737 0xa480074e50003001fad0057d7000e001ca500583a00190020bd00585e001300610e0031a5001a005de0003202001a0061260032040015006170003333001a0060b40032ea00010063f80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7813 : Good s t7813 := shift hs t7813 70368744180768 0x97f0074e50003001cc60057d7000e00205600583a0019001ca500585e001300611a0031a5001a006129003202001a005de0003204001500649c003333001a0061700032ea00010060b40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7814 : Good s t7814 := shift hs t7814 70368744180736 0x63f0074e50008000a800057d70005000b060057fa001c00097f00583a0009000a4800585e001200172a00323f0015002221003192000a002497003290000f0024b50031f40018001cc6003202000d001fad003204001a00277e0032a9000700238500321e000500237300324800020020560033330016001ca50032ea000d0020bd0033b6000d0060970016ab001800611a0012d8001700610e00130d000f0061290017b80009005de00013d100130061260017f600130064a60017f4001b00617c0013bb00130064b0001826001400649c00235e0005006170001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7815 : Good s t7815 := shift hs t7815 70368744180736 0xa4e00587b0010000a800057d7000a000b060057fa001800097f00583a0017000a4800585e000a00108a00349f000700172a00323f0012001afc0031ac001d001eb90031a800030022210031920012001c940031cd0009001d340031ba0012001ee50031a600180023100031a5000d0019860031db0019001c570031f90002002497003290001e0024b50031f4000f001cc60032020016001fad003204001000277e0032a9000300238500321e000d00237300324800180020560033330008001ca50032ea000d0020bd0033b6001d0060970016ab0006005d8600127c0003005db70012fc000600611a0012d8001200610e00130d0017006040001a5b0009005d1a0015e2001b00603a001a890002005de00013d100020061260017f6000b0064a60017f4000100617c0013bb00030064b0001826000b00649c00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7816 : Good s t7816 := shift hs t7816 70368744181760 0xb060074e500030024b50057d7000e00238500583a001900237300585e00130065550031a5001a00620f003202001a00620e00320400150064a6003333001a00617c0032ea00010064b00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7817 : Good s t7817 := Bundle.recover ready fiveMask_ok wiredM77R28S1 35 (by decide) t7817 q2972 (by decide +kernel) (by decide +kernel)
lemma q7818 : Good s t7818 := Bundle.recover ready fiveMask_ok wiredM77R28S1 40 (by decide) t7818 q4662 (by decide +kernel) (by decide +kernel)
lemma q7819 : Good s t7819 := Bundle.recover ready fiveMask_ok wiredM77R28S1 45 (by decide) t7819 q4663 (by decide +kernel) (by decide +kernel)
lemma q7820 : Good s t7820 := shift hs t7820 70368744210435 0x9e10074e50003001e5d0057d7000e00183100583a0019001e1900585e0013005a780031a5001a005f0d003202001a0062d20032040015005f2f003333001a005ef00032ea00010063230033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7821 : Good s t7821 := shift hs t7821 70368744210466 0x8040074e500030018080057d7000e00182400583a001900183100585e001300567d0031a5001a005f0e003202001a005f0d0032040015005f2b003333001a005f2f0032ea0001005ef00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7822 : Good s t7822 := shift hs t7822 70368744210497 0x7080074e500030017e70057d7000e00180900583a001900182400585e00130056700031a5001a005f0b003202001a005f0e0032040015005f25003333001a005f2b0032ea0001005f2f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7823 : Good s t7823 := shift hs t7823 70368744210528 0x8570074e50003001b9d0057d7000e001b6700583a001900180900585e0013005a950031a5001a0062ce003202001a005f0b00320400150062e9003333001a005f250032ea0001005f2b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7824 : Good s t7824 := shift hs t7824 70368744210496 0x3910074e5000800082d0057d700050006e40057fa001c00085700583a000900070800585e001200117a00323f0015001318003192000a001d17003290000f00192f0031f40018001b9d003202000d0017e7003204001a00192e0032a900070017b900321e000500143f0032480002001b6700333300160018090032ea000d0018240033b6000d005e9e0016ab0018005a950012d8001700567000130d000f0062ce0017b80009005f0b0013d10013005f0e0017f60013005ed90017f4001b005aed0013bb0013005af900182600140062e900235e0005005f25001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7825 : Good s t7825 := shift hs t7825 70368744210496 0x70e00587b001000082d0057d7000a0006e40057fa001800085700583a001700070800585e000a000cbb00349f000700117a00323f00120012cf0031ac001d0016460031a8000300131800319200120016650031cd000900134b0031ba00120016be0031a600180012ff0031a5000d0017160031db00190013b20031f90002001d17003290001e00192f0031f4000f001b9d00320200160017e7003204001000192e0032a900030017b900321e000d00143f0032480018001b6700333300080018090032ea000d0018240033b6001d005e9e0016ab0006005e9d00127c0003005a7b0012fc0006005a950012d8001200567000130d0017005ec2001a5b0009005aa10015e2001b005ac4001a890002005f0b0013d10002005f0e0017f6000b005ed90017f40001005aed0013bb0003005af9001826000b0062e900235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7826 : Good s t7826 := shift hs t7826 70368744211458 0x8f40074e50003001c1b0057d7000e00143600583a0019001a2a00585e0013005bc00031a5001a005bf8003202001a005f880032040015005af9003333001a005b2a0032ea0001005ef80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7827 : Good s t7827 := shift hs t7827 70368744211489 0x5e10074e500030015ed0057d7000e00143f00583a001900143600585e00130057c90031a5001a005be0003202001a005bf80032040015005aed003333001a005af90032ea0001005b2a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7828 : Good s t7828 := shift hs t7828 70368744211520 0x6e40074e5000300192f0057d7000e0017b900583a001900143f00585e0013005bce0031a5001a005f7a003202001a005be00032040015005ed9003333001a005aed0032ea0001005af90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7829 : Good s t7829 := shift hs t7829 70368744211488 0x2e80074e500080007a80057d700050007fb0057fa001c0006e400583a00090005e100585e0012000ed600323f001500164b003192000a001c4a003290000f001c760031f4001800192f003202000d0015ed003204001a001cc60032a9000700192e00321e000500164900324800020017b9003333001600143f0032ea000d0014360033b6000d005b730016ab0018005bce0012d800170057c900130d000f005f7a0017b80009005be00013d10013005bf80017f6001300608a0017f4001b005d390013bb0013005bfe0018260014005ed900235e0005005aed001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7830 : Good s t7830 := shift hs t7830 70368744211488 0x5e200587b00100007a80057d7000a0007fb0057fa00180006e400583a00170005e100585e000a000bcb00349f0007000ed600323f00120010320031ac001d00166e0031a8000300164b00319200120013180031cd00090010b20031ba00120015450031a600180015530031a5000d0012ff0031db00190010450031f90002001c4a003290001e001c760031f4000f00192f00320200160015ed0032040010001cc60032a9000300192e00321e000d00164900324800180017b9003333000800143f0032ea000d0014360033b6001d005b730016ab0006005ba800127c00030057c00012fc0006005bce0012d800120057c900130d0017005a95001a5b00090056700015e2001b00567d001a890002005be00013d10002005bf80017f6000b00608a0017f40001005d390013bb0003005bfe001826000b005ed900235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7831 : Good s t7831 := shift hs t7831 70368744212481 0x9310074e50003001f830057d7000e00164900583a0019001c6300585e0013005db70031a5001a005dce003202001a00610c0032040015005d39003333001a005bfe0032ea0001005f8b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7832 : Good s t7832 := shift hs t7832 70368744212512 0x7fb0074e50003001c760057d7000e00192e00583a001900164900585e0013005d860031a5001a00612b003202001a005dce003204001500608a003333001a005d390032ea0001005bfe0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7833 : Good s t7833 := shift hs t7833 70368744212480 0x5460074e50008000a8a0057d70005000a800057fa001c0007fb00583a000900093100585e001200125b00323f0015001eb9003192000a0024db003290000f0024970031f40018001c76003202000d001f83003204001a0024b50032a90007001cc600321e0005001fad003248000200192e00333300160016490032ea000d001c630033b6000d0060900016ab0018005d860012d80017005db700130d000f00612b0017b80009005dce0013d1001300610c0017f600130061290017f4001b005de00013bb0013006126001826001400608a00235e0005005d39001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7834 : Good s t7834 := shift hs t7834 70368744212480 0x97d00587b0010000a8a0057d7000a000a800057fa00180007fb00583a001700093100585e000a000d6a00349f000700125b00323f00120017d50031ac001d001eb10031a80003001eb9003192001200164b0031cd000900188f0031ba0012001f1f0031a60018001ee50031a5000d0015530031db00190018320031f900020024db003290001e0024970031f4000f001c760032020016001f8300320400100024b50032a90003001cc600321e000d001fad003248001800192e00333300080016490032ea000d001c630033b6001d0060900016ab0006005d7f00127c0003005d590012fc0006005d860012d80012005db700130d0017005bce001a5b00090057c90015e2001b005bc0001a890002005dce0013d1000200610c0017f6000b0061290017f40001005de00013bb0003006126001826000b00608a00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7835 : Good s t7835 := shift hs t7835 70368744213504 0xa800074e500030024970057d7000e001cc600583a0019001fad00585e00130061f10031a5001a0061f3003202001a0062040032040015006129003333001a005de00032ea00010061260033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7836 : Good s t7836 := shift hs t7836 70368744212480 0x5460074e500020008fa0057e4001c000a8a0057d70004000a800057fa001b0007fb00583a001600093100585e000d000d6a00349f001500125b00323f000a0017d50031ac000a001eb90031920015001f1f0031a600180015530031db00050018320031f900020024db00329000130024970031f40009001c760032020018001f8300320400110024b50032a90014001cc600321e0002001fad003248000c00192e00333300060016490032ea000b001c630033b6000b0060900016ab00070061f10016fc0018005bce001a5b001b0057c90015e20013005bc0001a8900140061f300139a0018006204001397001100612b0017b8000e005dce0013d1000b00610c0017f6000b0061290017f4001c005de00013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7837 : Good s t7837 := Bundle.recover ready fiveMask_ok wiredM77R28S1 50 (by decide) t7837 q2990 (by decide +kernel) (by decide +kernel)
lemma q7838 : Good s t7838 := Bundle.recover ready fiveMask_ok wiredM77R28S1 55 (by decide) t7838 q4664 (by decide +kernel) (by decide +kernel)
lemma q7839 : Good s t7839 := Bundle.recover ready fiveMask_ok wiredM77R28S2 0 (by decide) t7839 q4665 (by decide +kernel) (by decide +kernel)
lemma q7840 : Good s t7840 := shift hs t7840 70368744243202 0x9d90074e50003001fdf0057d7000e00180800583a0019001e5d00585e0013005ba20031a5001a005ff3003202001a00636c0032040015005f0e003333001a005f0d0032ea00010062d20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7841 : Good s t7841 := shift hs t7841 70368744243233 0x7200074e500030019d40057d7000e0017e700583a001900180800585e00130057c00031a5001a005fe1003202001a005ff30032040015005f0b003333001a005f0e0032ea0001005f0d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7842 : Good s t7842 := shift hs t7842 70368744243264 0x82d0074e50003001d170057d7000e001b9d00583a00190017e700585e0013005ba80031a5001a006364003202001a005fe100320400150062ce003333001a005f0b0032ea0001005f0e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7843 : Good s t7843 := shift hs t7843 70368744243232 0x3f40074e500080009040057d700050007a80057fa001c00082d00583a000900072000585e001200113100323f001500166e003192000a00205d003290000f001c4a0031f40018001d17003202000d0019d4003204001a001c760032a9000700192f00321e00050015ed0032480002001b9d00333300160017e70032ea000d0018080033b6000d005f950016ab0018005ba80012d800170057c000130d000f0063640017b80009005fe10013d10013005ff30017f60013005f7a0017f4001b005be00013bb0013005bf800182600140062ce00235e0005005f0b001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7844 : Good s t7844 := shift hs t7844 70368744243232 0x72200587b00100009040057d7000a0007a80057fa001800082d00583a001700072000585e000a000cee00349f000700113100323f00120014c70031ac001d0019bf0031a8000300166e00319200120016460031cd00090013a00031ba00120019740031a600180015450031a5000d0016be0031db001900136e0031f9000200205d003290001e001c4a0031f4000f001d1700320200160019d40032040010001c760032a9000300192f00321e000d0015ed0032480018001b9d00333300080017e70032ea000d0018080033b6001d005f950016ab0006005fa100127c0003005c1a0012fc0006005ba80012d800120057c000130d0017005e9d001a5b0009005a7b0015e2001b005aa4001a890002005fe10013d10002005ff30017f6000b005f7a0017f40001005be00013bb0003005bf8001826000b0062ce00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7845 : Good s t7845 := shift hs t7845 70368744244225 0x9250074e50003001f5e0057d7000e0015ed00583a0019001c1b00585e0013005d590031a5001a005dbe003202001a0061420032040015005be0003333001a005bf80032ea0001005f880033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7846 : Good s t7846 := shift hs t7846 70368744244256 0x7a80074e50003001c4a0057d7000e00192f00583a00190015ed00585e0013005d7f0031a5001a0060fa003202001a005dbe0032040015005f7a003333001a005be00032ea0001005bf80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7847 : Good s t7847 := shift hs t7847 70368744244224 0x5430074e50008000a7f0057d70005000a8a0057fa001c0007a800583a000900092500585e001200125100323f0015001eb1003192000a0024b3003290000f0024db0031f40018001c4a003202000d001f5e003204001a0024970032a90007001c7600321e0005001f83003248000200192f00333300160015ed0032ea000d001c1b0033b6000d0060770016ab0018005d7f0012d80017005d5900130d000f0060fa0017b80009005dbe0013d100130061420017f6001300612b0017f4001b005dce0013bb001300610c0018260014005f7a00235e0005005be0001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7848 : Good s t7848 := shift hs t7848 70368744244224 0x98300587b0010000a7f0057d7000a000a8a0057fa00180007a800583a001700092500585e000a000d3d00349f000700125100323f00120018040031ac001d001f300031a80003001eb1003192001200166e0031cd00090018990031ba0012001ed20031a60018001f1f0031a5000d0015450031db00190018440031f900020024b3003290001e0024db0031f4000f001c4a0032020016001f5e00320400100024970032a90003001c7600321e000d001f83003248001800192f00333300080015ed0032ea000d001c1b0033b6001d0060770016ab0006005d4f00127c0003005d850012fc0006005d7f0012d80012005d5900130d0017005ba8001a5b00090057c00015e2001b005ba2001a890002005dbe0013d100020061420017f6000b00612b0017f40001005dce0013bb000300610c001826000b005f7a00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7849 : Good s t7849 := shift hs t7849 70368744245248 0xa8a0074e500030024db0057d7000e001c7600583a0019001f8300585e00130061b70031a5001a006235003202001a00622b003204001500612b003333001a005dce0032ea000100610c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7850 : Good s t7850 := shift hs t7850 70368744244224 0x5430074e500020008e20057e4001c000a7f0057d70004000a8a0057fa001b0007a800583a001600092500585e000d000d3d00349f001500125100323f000a0018040031ac000a001eb10031920015001ed20031a600180015450031db00050018440031f900020024b300329000130024db0031f40009001c4a0032020018001f5e00320400110024970032a90014001c7600321e0002001f83003248000c00192f00333300060015ed0032ea000b001c1b0033b6000b0060770016ab00070061b70016fc0018005ba8001a5b001b0057c00015e20013005ba2001a89001400623500139a001800622b00139700110060fa0017b8000e005dbe0013d1000b0061420017f6000b00612b0017f4001c005dce0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7851 : Good s t7851 := Bundle.recover ready fiveMask_ok wiredM77R28S2 5 (by decide) t7851 q3001 (by decide +kernel) (by decide +kernel)
noncomputable def cells147 : List ℕ := [rawCell9408, rawCell9409, rawCell9410, rawCell9411, rawCell9412, rawCell9413, rawCell9414, rawCell9415, rawCell9416, rawCell9417, rawCell9418, rawCell9419, rawCell9420, rawCell9421, rawCell9422, rawCell9423, rawCell9424, rawCell9425, rawCell9426, rawCell9427, rawCell9428, rawCell9429, rawCell9430, rawCell9431, rawCell9432, rawCell9433, rawCell9434, rawCell9435, rawCell9436, rawCell9437, rawCell9438, rawCell9439, rawCell9440, rawCell9441, rawCell9442, rawCell9443, rawCell9444, rawCell9445, rawCell9446, rawCell9447, rawCell9448, rawCell9449, rawCell9450, rawCell9451, rawCell9452, rawCell9453, rawCell9454, rawCell9455, rawCell9456, rawCell9457, rawCell9458, rawCell9459, rawCell9460, rawCell9461, rawCell9462, rawCell9463, rawCell9464, rawCell9465, rawCell9466, rawCell9467, rawCell9468, rawCell9469, rawCell9470, rawCell9471]
noncomputable def group147 : Short.Bucket s stream stride := ⟨cells147,by decide +kernel,directPush (x:=rawCell9408) (by decide +kernel) q7788 (directPush (x:=rawCell9409) (by decide +kernel) q7789 (directPush (x:=rawCell9410) (by decide +kernel) q7790 (directPush (x:=rawCell9411) (by decide +kernel) q7791 (directPush (x:=rawCell9412) (by decide +kernel) q7792 (directPush (x:=rawCell9413) (by decide +kernel) q7793 (directPush (x:=rawCell9414) (by decide +kernel) q7794 (directPush (x:=rawCell9415) (by decide +kernel) q7795 (directPush (x:=rawCell9416) (by decide +kernel) q7796 (directPush (x:=rawCell9417) (by decide +kernel) q7797 (directPush (x:=rawCell9418) (by decide +kernel) q7798 (directPush (x:=rawCell9419) (by decide +kernel) q7799 (directPush (x:=rawCell9420) (by decide +kernel) q7800 (directPush (x:=rawCell9421) (by decide +kernel) q7801 (directPush (x:=rawCell9422) (by decide +kernel) q7802 (directPush (x:=rawCell9423) (by decide +kernel) q7803 (directPush (x:=rawCell9424) (by decide +kernel) q7804 (directPush (x:=rawCell9425) (by decide +kernel) q7805 (directPush (x:=rawCell9426) (by decide +kernel) q7806 (directPush (x:=rawCell9427) (by decide +kernel) q7807 (directPush (x:=rawCell9428) (by decide +kernel) q7808 (directPush (x:=rawCell9429) (by decide +kernel) q7809 (directPush (x:=rawCell9430) (by decide +kernel) q7810 (directPush (x:=rawCell9431) (by decide +kernel) q7811 (directPush (x:=rawCell9432) (by decide +kernel) q7812 (directPush (x:=rawCell9433) (by decide +kernel) q7813 (directPush (x:=rawCell9434) (by decide +kernel) q7814 (directPush (x:=rawCell9435) (by decide +kernel) q7815 (directPush (x:=rawCell9436) (by decide +kernel) q7816 (directPush (x:=rawCell9437) (by decide +kernel) q7817 (directPush (x:=rawCell9438) (by decide +kernel) q7818 (directPush (x:=rawCell9439) (by decide +kernel) q7819 (directPush (x:=rawCell9440) (by decide +kernel) q7820 (directPush (x:=rawCell9441) (by decide +kernel) q7821 (directPush (x:=rawCell9442) (by decide +kernel) q7822 (directPush (x:=rawCell9443) (by decide +kernel) q7823 (directPush (x:=rawCell9444) (by decide +kernel) q7824 (directPush (x:=rawCell9445) (by decide +kernel) q7825 (directPush (x:=rawCell9446) (by decide +kernel) q7826 (directPush (x:=rawCell9447) (by decide +kernel) q7827 (directPush (x:=rawCell9448) (by decide +kernel) q7828 (directPush (x:=rawCell9449) (by decide +kernel) q7829 (directPush (x:=rawCell9450) (by decide +kernel) q7830 (directPush (x:=rawCell9451) (by decide +kernel) q7831 (directPush (x:=rawCell9452) (by decide +kernel) q7832 (directPush (x:=rawCell9453) (by decide +kernel) q7833 (directPush (x:=rawCell9454) (by decide +kernel) q7834 (directPush (x:=rawCell9455) (by decide +kernel) q7835 (directPush (x:=rawCell9456) (by decide +kernel) q7836 (directPush (x:=rawCell9457) (by decide +kernel) q7837 (directPush (x:=rawCell9458) (by decide +kernel) q7838 (directPush (x:=rawCell9459) (by decide +kernel) q7839 (directPush (x:=rawCell9460) (by decide +kernel) q7840 (directPush (x:=rawCell9461) (by decide +kernel) q7841 (directPush (x:=rawCell9462) (by decide +kernel) q7842 (directPush (x:=rawCell9463) (by decide +kernel) q7843 (directPush (x:=rawCell9464) (by decide +kernel) q7844 (directPush (x:=rawCell9465) (by decide +kernel) q7845 (directPush (x:=rawCell9466) (by decide +kernel) q7846 (directPush (x:=rawCell9467) (by decide +kernel) q7847 (directPush (x:=rawCell9468) (by decide +kernel) q7848 (directPush (x:=rawCell9469) (by decide +kernel) q7849 (directPush (x:=rawCell9470) (by decide +kernel) q7850 (directPush (x:=rawCell9471) (by decide +kernel) q7851 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q7852 : Good s t7852 := Bundle.recover ready fiveMask_ok wiredM77R28S2 10 (by decide) t7852 q3002 (by decide +kernel) (by decide +kernel)
lemma q7853 : Good s t7853 := Bundle.recover ready fiveMask_ok wiredM77R28S2 15 (by decide) t7853 q4666 (by decide +kernel) (by decide +kernel)
lemma q7854 : Good s t7854 := shift hs t7854 70368744275969 0xa230074e500030022f30057d7000e0019d400583a0019001fdf00585e0013005d850031a5001a0060fb003202001a0064a30032040015005fe1003333001a005ff30032ea000100636c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7855 : Good s t7855 := shift hs t7855 70368744276000 0x9040074e5000300205d0057d7000e001d1700583a00190019d400585e0013005d4f0031a5001a006480003202001a0060fb0032040015006364003333001a005fe10032ea0001005ff30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
