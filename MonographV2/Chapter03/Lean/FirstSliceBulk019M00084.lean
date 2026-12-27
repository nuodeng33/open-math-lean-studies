module
public import FirstSliceBulk019M00083
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
noncomputable def rawCell10343 : ℕ := by
  run_tac
    let w := short (thin 40 0x8120211a8029f200c3030176f201421d29e69e592a295d9e7286cea549a4254cd2cb21322b10272b55e25cb31ca22ce43c00a83c030ab068150aa4286f0b2b61e25c332ca843d95b3252f4c1ea34d68a39b814c7982c96d05b9de0a9a7a836a1e28a0ac51185d4b7b714276828e7d855c090a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8720 : ℕ := Short.expand stream stride rawCell10343
noncomputable def rawCell10344 : ℕ := by
  run_tac
    let w := short (thin 10 0x1f2001802a0e7859730f12cc5aaad0dd55a1c1aaaf6e2e8ed050cfb0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8721 : ℕ := Short.expand stream stride rawCell10344
noncomputable def rawCell10345 : ℕ := by
  run_tac
    let w := short (thin 35 0x5e0009b5c0e46a0047c8036c0c059bc8068874b59a7954a8a5299d4aa89915857894acc7288b3909802a0900c2b01a0546a90aa3c2ca2878958ccb2990f655cc94ab307a8e2d5560ef05dd3d41350f168375560706a889ed4e82b15661752dedc5e1da0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8722 : ℕ := Short.expand stream stride rawCell10345
noncomputable def rawCell10346 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3650)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8723 : ℕ := Short.expand stream stride rawCell10346
noncomputable def rawCell10347 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3651)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8724 : ℕ := Short.expand stream stride rawCell10347
noncomputable def rawCell10348 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7645)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8725 : ℕ := Short.expand stream stride rawCell10348
noncomputable def rawCell10349 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7646)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8726 : ℕ := Short.expand stream stride rawCell10349
noncomputable def rawCell10350 : ℕ := by
  run_tac
    let w := short (thin 10 0x23500196720e00c2b21a054c542ad29e55a55aaaa27b56a0ac50985d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8727 : ℕ := Short.expand stream stride rawCell10350
noncomputable def rawCell10351 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5738)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8728 : ℕ := Short.expand stream stride rawCell10351
noncomputable def rawCell10352 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3653)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8729 : ℕ := Short.expand stream stride rawCell10352
noncomputable def rawCell10353 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3654)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8730 : ℕ := Short.expand stream stride rawCell10353
noncomputable def rawCell10354 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7647)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8731 : ℕ := Short.expand stream stride rawCell10354
noncomputable def rawCell10355 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7648)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8732 : ℕ := Short.expand stream stride rawCell10355
noncomputable def rawCell10356 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3655)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8733 : ℕ := Short.expand stream stride rawCell10356
noncomputable def rawCell10357 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7649)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8734 : ℕ := Short.expand stream stride rawCell10357
noncomputable def rawCell10358 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7661)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8735 : ℕ := Short.expand stream stride rawCell10358
noncomputable def rawCell10359 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7673)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8736 : ℕ := Short.expand stream stride rawCell10359
noncomputable def rawCell10360 : ℕ := by
  run_tac
    let w := short (thin 10 0x197001ac54ae43f9731192cd3245d4f341a4e416a7542e904050c980a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8737 : ℕ := Short.expand stream stride rawCell10360
noncomputable def rawCell10361 : ℕ := by
  run_tac
    let w := short (thin 10 0x12e80191d4ae42797287f2ce9c20d4e4c1a9e682a7342e8ea850a080a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8738 : ℕ := Short.expand stream stride rawCell10361
noncomputable def rawCell10362 : ℕ := by
  run_tac
    let w := short (thin 10 0x16c0019ef4ae66e97284f2cce945d1b20ba9c982afb42e8e68509d50a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8739 : ℕ := Short.expand stream stride rawCell10362
noncomputable def rawCell10363 : ℕ := by
  run_tac
    let w := short (thin 28 0x1570108f40152ac0e2d80094ba024e872d4eb6552bc4af2399707bd2b48ea5d235ca740394a46b2899ba5b213cad43f95a8222e0e945bd3840f36415339304e79a099bb0bb9bf827405051f68529cd0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8740 : ℕ := Short.expand stream stride rawCell10363
noncomputable def rawCell10364 : ℕ := by
  run_tac
    let w := short (thin 40 0x5270208f40292ac0c2d80174ba01416729dd0e5936c4bd28294675b2c93ae54966cb23af97078b2b5cf25caa94a257897c4732bcf7a5b11d4b046b9468072b48d65c3374a842795a87f2f5044531d58a3a9380c74a2ca9c20bc078a94a417692c28a726014f340b37614337f00e80a05bed0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8741 : ℕ := Short.expand stream stride rawCell10364
noncomputable def rawCell10365 : ℕ := by
  run_tac
    let w := short (thin 10 0x14f4019e54ae235972b552cd38c5d29241a09416b37f06a80a00a618a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8742 : ℕ := Short.expand stream stride rawCell10365
noncomputable def rawCell10366 : ℕ := by
  run_tac
    let w := short (thin 10 0x12ac0191ccae40397246b2ccf8c5d4af41a52482a6ec2ea6fe00d01401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8743 : ℕ := Short.expand stream stride rawCell10366
noncomputable def rawCell10367 : ℕ := by
  run_tac
    let w := short (thin 28 0x180010b4c015b640e25580953d024c4b2d64e655409caf8049704732b4f2a5d04114746b94ad3b28900e5b11acad5aa95aa302e0f8c5ba718af95e812a4904c250599ed8bbaa5826a222d0dd852cdfc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8744 : ℕ := Short.expand stream stride rawCell10367
noncomputable def rawCell10368 : ℕ := by
  run_tac
    let w := short (thin 40 0x5d7020b4c029b640c25581753d01413d29d89659352cbd67d9472732c8eb654ab6cb25c19714eb2b4f165caf64a281397d0092bc8e65b1e54b00822868d72b5a765c201ca823595ab552f5460534e540309614c7c62c938c5b9d28a9a708369922894920104a0ab3db14354b00d444559bb0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8745 : ℕ := Short.expand stream stride rawCell10368
noncomputable def rawCell10369 : ℕ := by
  run_tac
    let w := short (thin 10 0x1b6401c024ae46b972d3b2ccdeaad1bd0ba58f16a7b62eaa9600a888a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8746 : ℕ := Short.expand stream stride rawCell10369
noncomputable def rawCell10370 : ℕ := by
  run_tac
    let w := short (thin 35 0x3000098580e2d30046d90369560594f40684f4b5625954d4b2aa4e65aae0cb83c594abd928a04e59c024a92399707952c4208aa235ca269d9588072988d655ad54ab51814e6f5560e945dd384134c91686f42e163c58caf40e5248161282acf6c5e552c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8747 : ℕ := Short.expand stream stride rawCell10370
noncomputable def rawCell10371 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 6984)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8748 : ℕ := Short.expand stream stride rawCell10371
noncomputable def rawCell10372 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3667)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8749 : ℕ := Short.expand stream stride rawCell10372
noncomputable def rawCell10373 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7674)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8750 : ℕ := Short.expand stream stride rawCell10373
noncomputable def rawCell10374 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7675)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8751 : ℕ := Short.expand stream stride rawCell10374
noncomputable def rawCell10375 : ℕ := by
  run_tac
    let w := short (thin 10 0x14d401b31cae23a972b152cc2585d53d41a50f16b39306a79a00a720a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8752 : ℕ := Short.expand stream stride rawCell10375
noncomputable def rawCell10376 : ℕ := by
  run_tac
    let w := short (thin 10 0x11e801abc4ae3de9724752ce72a0d1de0baa7a82a6c82ea72600cf3401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8753 : ℕ := Short.expand stream stride rawCell10376
noncomputable def rawCell10377 : ℕ := by
  run_tac
    let w := short (thin 28 0x174010dae0156980e23d00953502497f2d59f65509914f813970af12b598e5d4024a723994a795288f7a5b11d4ad58a95b2ec2e272a0b84b0af3bc1534f504d43c59caf41b5248261282d0d9052ce4c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8754 : ℕ := Short.expand stream stride rawCell10377
noncomputable def rawCell10378 : ℕ := by
  run_tac
    let w := short (thin 40 0x5ea020dae0296980c23d01753501410d29d2fe5940a4bd545286cfb2c8a0a54a00cb28f8970b832b4ebe5cab44a21322bd0272bd5e25b331cb08049464732b4f2a5c1ef4a823a95ab152f65d8532288a34fb14d3950482585b9d58a9a9383697228a9ea012878ab95e802a4900c250559b20a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8755 : ℕ := Short.expand stream stride rawCell10378
noncomputable def rawCell10379 : ℕ := by
  run_tac
    let w := short (thin 10 0x169801c09cae2399727952ce7445d1e60ba5b416b2bd0694920084a0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8756 : ℕ := Short.expand stream stride rawCell10379
noncomputable def rawCell10380 : ℕ := by
  run_tac
    let w := short (thin 35 0x2e80098dc0e36b8045a60368f40594d4068434b54bf9550292a99f65ac7c4b83af94aad12884c8a9c09ca9578970cc72c60125a11cca23ca9587bd2988ea55ac54ab97614f3a22e0eac5dd49c134b91687982e16d0589de0aea7a816a1e2ae57a0e292401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8757 : ℕ := Short.expand stream stride rawCell10380
noncomputable def rawCell10381 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 6994)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8758 : ℕ := Short.expand stream stride rawCell10381
noncomputable def rawCell10382 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3675)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8759 : ℕ := Short.expand stream stride rawCell10382
noncomputable def rawCell10383 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7676)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8760 : ℕ := Short.expand stream stride rawCell10383
noncomputable def rawCell10384 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7677)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8761 : ℕ := Short.expand stream stride rawCell10384
noncomputable def rawCell10385 : ℕ := by
  run_tac
    let w := short (thin 10 0x1b5c0189914e578972cc72ce7145d4d68ba9b816a7782ea9ea00a878a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8762 : ℕ := Short.expand stream stride rawCell10385
noncomputable def rawCell10386 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3676)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8763 : ℕ := Short.expand stream stride rawCell10386
noncomputable def rawCell10387 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3677)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8764 : ℕ := Short.expand stream stride rawCell10387
noncomputable def rawCell10388 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3678)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8765 : ℕ := Short.expand stream stride rawCell10388
noncomputable def rawCell10389 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7678)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8766 : ℕ := Short.expand stream stride rawCell10389
noncomputable def rawCell10390 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7697)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8767 : ℕ := Short.expand stream stride rawCell10390
noncomputable def rawCell10391 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3679)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8768 : ℕ := Short.expand stream stride rawCell10391
noncomputable def rawCell10392 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7698)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8769 : ℕ := Short.expand stream stride rawCell10392
noncomputable def rawCell10393 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7710)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8770 : ℕ := Short.expand stream stride rawCell10393
noncomputable def rawCell10394 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7722)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8771 : ℕ := Short.expand stream stride rawCell10394
noncomputable def rawCell10395 : ℕ := by
  run_tac
    let w := short (thin 10 0x1a0001ab44ae5529730132cd4c05d549c1a4b916a9482e925850c630a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8772 : ℕ := Short.expand stream stride rawCell10395
noncomputable def rawCell10396 : ℕ := by
  run_tac
    let w := short (thin 10 0x177c019d7cae73c972aa52cd1705d1d58baa9382b01e2e929050a4b0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8773 : ℕ := Short.expand stream stride rawCell10396
noncomputable def rawCell10397 : ℕ := by
  run_tac
    let w := short (thin 28 0x22f010c6e0158580e2ef8096800253d12d5a965547c4af5c197075f2b55a25d53aca73c594abd9289cf25b2a94ad80995b1f62e11705ba980af3ab15352704d2e4599d28bba708269922d203c52a520a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8774 : ℕ := Short.expand stream stride rawCell10397
noncomputable def rawCell10398 : ℕ := by
  run_tac
    let w := short (thin 40 0x778020c6e0298580c2ef81768001426b29e7a25915295d814946d4b2c9b6254c774b284e9713ed2b67be5cd314a28f897cb832bcebe5b2b44b0a7594678b2b57b25c39e4a855295b0132f63ec532088a352114c8b82c94c05bcc18a95da17716228aa4e0125c8ab3a51434e100d32455c078a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8775 : ℕ := Short.expand stream stride rawCell10398
noncomputable def rawCell10399 : ℕ := by
  run_tac
    let w := short (thin 10 0x185801ae0cae3c5972bd92ccb26ad4e541a09616a74a2ea9c200a648a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8776 : ℕ := Short.expand stream stride rawCell10399
noncomputable def rawCell10400 : ℕ := by
  run_tac
    let w := short (thin 35 0x45e00a0440e31b804616036bbe059a000689acb59e895454a529a965ac274b89ef94b4c528a3e259ae0ca93af970ad12c69d65a1e2ca25ec958e7929954a55c04cab8fb14e59356260c5daed0b38b1169395060258589d58aea938169722ace945e538401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8777 : ℕ := Short.expand stream stride rawCell10400
noncomputable def rawCell10401 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3686)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8778 : ℕ := Short.expand stream stride rawCell10401
noncomputable def rawCell10402 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3687)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8779 : ℕ := Short.expand stream stride rawCell10402
noncomputable def rawCell10403 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3688)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8780 : ℕ := Short.expand stream stride rawCell10403
noncomputable def rawCell10404 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7723)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8781 : ℕ := Short.expand stream stride rawCell10404
noncomputable def rawCell10405 : ℕ := by
  run_tac
    let w := short (thin 10 0x18dc01c7c4ae3af972ad12cd4605d2288ba4fb16a7562eaa4e00a5c8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8782 : ℕ := Short.expand stream stride rawCell10405
noncomputable def rawCell10406 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3690)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8783 : ℕ := Short.expand stream stride rawCell10406
noncomputable def rawCell10407 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3691)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8784 : ℕ := Short.expand stream stride rawCell10407
noncomputable def rawCell10408 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3692)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8785 : ℕ := Short.expand stream stride rawCell10408
noncomputable def rawCell10409 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3693)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8786 : ℕ := Short.expand stream stride rawCell10409
noncomputable def rawCell10410 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7735)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8787 : ℕ := Short.expand stream stride rawCell10410
noncomputable def rawCell10411 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3694)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8788 : ℕ := Short.expand stream stride rawCell10411
noncomputable def rawCell10412 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3695)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8789 : ℕ := Short.expand stream stride rawCell10412
noncomputable def rawCell10413 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7995)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8790 : ℕ := Short.expand stream stride rawCell10413
noncomputable def rawCell10414 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8039)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8791 : ℕ := Short.expand stream stride rawCell10414
noncomputable def rawCell10415 : ℕ := by
  run_tac
    let w := short (thin 10 0x204401c274ae9ef9734c52ccdb6ad2088ba52116b3062e976850c588a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8792 : ℕ := Short.expand stream stride rawCell10415
noncomputable def rawCell10416 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3697)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8793 : ℕ := Short.expand stream stride rawCell10416
noncomputable def rawCell10417 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5740)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8794 : ℕ := Short.expand stream stride rawCell10417
noncomputable def rawCell10418 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5741)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8795 : ℕ := Short.expand stream stride rawCell10418
noncomputable def rawCell10419 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5742)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8796 : ℕ := Short.expand stream stride rawCell10419
noncomputable def rawCell10420 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8045)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8797 : ℕ := Short.expand stream stride rawCell10420
noncomputable def rawCell10421 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5743)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8798 : ℕ := Short.expand stream stride rawCell10421
noncomputable def rawCell10422 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5744)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8799 : ℕ := Short.expand stream stride rawCell10422
noncomputable def rawCell10423 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8049)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8800 : ℕ := Short.expand stream stride rawCell10423
noncomputable def rawCell10424 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5745)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8801 : ℕ := Short.expand stream stride rawCell10424
noncomputable def rawCell10425 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5746)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8802 : ℕ := Short.expand stream stride rawCell10425
noncomputable def rawCell10426 : ℕ := by
  run_tac
    let w := short (thin 10 0x1c4401c104ae69797209854cf9c5d01a8ba8b916a9622e9280508f0541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8803 : ℕ := Short.expand stream stride rawCell10426
noncomputable def rawCell10427 : ℕ := by
  run_tac
    let w := short (thin 10 0x1598019f24ae65e972d2f2cda1e0d0238ba03516a9b02e92c450a500a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8804 : ℕ := Short.expand stream stride rawCell10427
noncomputable def rawCell10428 : ℕ := by
  run_tac
    let w := short (thin 10 0x18a001b194ae96b972cbd2cea520d2650ba04716b1262e936050a588a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8805 : ℕ := Short.expand stream stride rawCell10428
noncomputable def rawCell10429 : ℕ := by
  run_tac
    let w := short (thin 28 0x1af010a4a0155100e314009566024032554d3ca53484af3ff970c652b4f925d0e414766494a87128a5ae5b32f4ad69795b4d7062a520bb43c0f4ca15208e2cc0d459a5d8bb0781660bc2d224c52a6c0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8806 : ℕ := Short.expand stream stride rawCell10429
noncomputable def rawCell10430 : ℕ := by
  run_tac
    let w := short (thin 40 0x88f020a4a0295100c3140175660142f129c064a91a415d97894669e548578a4cd9cb228297075b2b53ae5c966ca269097c7ff2bd8ca5b1f24b01c8286cc92b50e25c4b5ca865e95ad2f2f69ae034fbc035a380d529049a1e0b9ea8a9a2783746300811c5101a8ab4bb1420f028c17855c498a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8807 : ℕ := Short.expand stream stride rawCell10430
noncomputable def rawCell10431 : ℕ := by
  run_tac
    let w := short (thin 10 0x1a7c01b73cae4389730f32cd8b05d38cc1a51d16a0f02e817850c618a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8808 : ℕ := Short.expand stream stride rawCell10431
noncomputable def rawCell10432 : ℕ := by
  run_tac
    let w := short (thin 10 0x1510019ffcae6649728712cc4f45d0198ba71982a9762e81e05082f0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8809 : ℕ := Short.expand stream stride rawCell10432
noncomputable def rawCell10433 : ℕ := by
  run_tac
    let w := short (thin 28 0x250010da80160380e2a200969f0248f0554ba10533a94f6a42b07ff2b5b9e5d50d1471c828ac9e5099925b21c4ad87995a79a2e04f45bb160af033152e3304d4745989b55b9591660135512ec5283c0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8810 : ℕ := Short.expand stream stride rawCell10433
noncomputable def rawCell10434 : ℕ := by
  run_tac
    let w := short (thin 40 0x912020da802a0380c2a201769f0144f129d1e0a90d195d0114065d0848d3ca4c1815267d9712732b4eb65cab6ca26752bcd4853cffe5b373cb0a1a28639053593cac3324a843895b0f32f4f3453316403aa680c27a2c98b05bd4a4096878367ce289c660128e8ab136a832b228c026a5a5d8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8811 : ℕ := Short.expand stream stride rawCell10434
noncomputable def rawCell10435 : ℕ := by
  run_tac
    let w := short (thin 10 0x203801b5214e1c82b2c9e54c30ead4b30ba93416a26d56a56450804d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8812 : ℕ := Short.expand stream stride rawCell10435
noncomputable def rawCell10436 : ℕ := by
  run_tac
    let w := short (thin 35 0x4a000975c0e36a00480e036a88059a7c0693c4b5478294346528ba10ab3ecb83ad94aadb2899d4a9b521493ff970dcf2c6868aa0e414264f298cc92990e255c3ccab3cd14e187562a520db43c133e71692cc2e24d0588198ae719816a3a2ac4daae4ac8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8813 : ℕ := Short.expand stream stride rawCell10436
noncomputable def rawCell10437 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8065)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8814 : ℕ := Short.expand stream stride rawCell10437
noncomputable def rawCell10438 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8090)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8815 : ℕ := Short.expand stream stride rawCell10438
noncomputable def rawCell10439 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8094)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8816 : ℕ := Short.expand stream stride rawCell10439
noncomputable def rawCell10440 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8098)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8817 : ℕ := Short.expand stream stride rawCell10440
noncomputable def rawCell10441 : ℕ := by
  run_tac
    let w := short (thin 10 0x176c01cd2cae3e49730412cea9a0d0270ba97116a08e2e80d450c5c8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8818 : ℕ := Short.expand stream stride rawCell10441
noncomputable def rawCell10442 : ℕ := by
  run_tac
    let w := short (thin 10 0x149401b484ae6329727c92cd8b20d23c0ba04e16a9942e811c5081a8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8819 : ℕ := Short.expand stream stride rawCell10442
noncomputable def rawCell10443 : ℕ := by
  run_tac
    let w := short (thin 28 0x241011024015b500e2928095db024fd32d4045054f394f6752b0d212b66965d3521473ff94adcf2898ca5b1f24ad82095b4522e18b20bd5340f47815209c2ce5c4598198bb719826a3a2d1328528238a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8820 : ℕ := Short.expand stream stride rawCell10443
noncomputable def rawCell10444 : ℕ := by
  run_tac
    let w := short (thin 40 0x900021024029b500c2928175db0141b129dfa65935e15d3cc40602284a5e2548d81525452b0cfb2b4a0a5ca00ca29e72bccea53da425b4d2cb06a42867ff2b5b9e5c3194a83e495b0412f68a4532db8a356d14cc5904aa9a0bcfbc095a38366ee288138514b88ab033142e3300d47455a650a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8821 : ℕ := Short.expand stream stride rawCell10444
noncomputable def rawCell10445 : ℕ := by
  run_tac
    let w := short (thin 10 0x1b5001b3a94e3ff972dcf2cde785d3f20ba7d716a0662e9c6600a8e8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8822 : ℕ := Short.expand stream stride rawCell10445
noncomputable def rawCell10446 : ℕ := by
  run_tac
    let w := short (thin 35 0x4820097a80e4090046d4036a4a05976c0686c4b57e9954d785280450aaa295828294a80328a79ca9b3a94969097134b2c5a90aa1ffca26e7958c65298f9255c104aba2914ef3c2e27de0dad1c13377168fc82e1f5c58a3c0ae04e1572e22ac0cc5e38cc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8823 : ℕ := Short.expand stream stride rawCell10446
noncomputable def rawCell10447 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8106)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8824 : ℕ := Short.expand stream stride rawCell10447
noncomputable def rawCell10448 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8117)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8825 : ℕ := Short.expand stream stride rawCell10448
noncomputable def rawCell10449 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8121)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8826 : ℕ := Short.expand stream stride rawCell10449
noncomputable def rawCell10450 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8125)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8827 : ℕ := Short.expand stream stride rawCell10450
noncomputable def rawCell10451 : ℕ := by
  run_tac
    let w := short (thin 10 0x204801cf394e69097334b2ce4245d08755a107aaa8f02e813850cb88a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8828 : ℕ := Short.expand stream stride rawCell10451
noncomputable def rawCell10452 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8129)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8829 : ℕ := Short.expand stream stride rawCell10452
noncomputable def rawCell10453 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8131)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8830 : ℕ := Short.expand stream stride rawCell10453
noncomputable def rawCell10454 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8133)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8831 : ℕ := Short.expand stream stride rawCell10454
noncomputable def rawCell10455 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8142)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8832 : ℕ := Short.expand stream stride rawCell10455
noncomputable def rawCell10456 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8146)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8833 : ℕ := Short.expand stream stride rawCell10456
noncomputable def rawCell10457 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8150)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8834 : ℕ := Short.expand stream stride rawCell10457
noncomputable def rawCell10458 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8154)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8835 : ℕ := Short.expand stream stride rawCell10458
noncomputable def rawCell10459 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8158)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8836 : ℕ := Short.expand stream stride rawCell10459
noncomputable def rawCell10460 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8162)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8837 : ℕ := Short.expand stream stride rawCell10460
noncomputable def rawCell10461 : ℕ := by
  run_tac
    let w := short (thin 10 0x17fc01a00cae2cd972c7f2ccf505d2d1c1a37716b44f06a8c600bfa0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8838 : ℕ := Short.expand stream stride rawCell10461
noncomputable def rawCell10462 : ℕ := by
  run_tac
    let w := short (thin 10 0x149c019414ae4eb97259b2ce9ca0d4fbc1a5a382a7aa2ea89e00d18c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8839 : ℕ := Short.expand stream stride rawCell10462
noncomputable def rawCell10463 : ℕ := by
  run_tac
    let w := short (thin 28 0x23d010bd401575c0e2938095ff0243c055468ca52a294f67d9705052b50065d49cca73ad94aadb2893ae5b166cad63f95b0062e29ca0b9ea0af9f7812b4704cddc59d4a41b6878267ce2d0f5452d13c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8840 : ℕ := Short.expand stream stride rawCell10463
noncomputable def rawCell10464 : ℕ := by
  run_tac
    let w := short (thin 40 0x907020bd402975c0c2938175ff0144a129c780a9020a1d6bc286346548d20a4b3b152814970d4b2b5b625cc774a25452bccfb2bca0a5b200cb093994675b2b55b65c275ca82cd95ac7f2f600c53535c033b514d4e5048f505bbf60a9452176f9428968e011bb8aba94802d0f00cf9c559ea8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8841 : ℕ := Short.expand stream stride rawCell10464
noncomputable def rawCell10465 : ℕ := by
  run_tac
    let w := short (thin 10 0x175c01b3ecae3ad972adb2ce5045d31641aaa682b529069a1e009f38a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8842 : ℕ := Short.expand stream stride rawCell10465
noncomputable def rawCell10466 : ℕ := by
  run_tac
    let w := short (thin 35 0x47a009de00e2f50045d7036a4e0597fc069284b51e029408282868caac0a4b86d894b1dd289514a9b3eca92829708032c64e65a1d6ca256d9589d7298b3655b1fcab80314f2822e1fb05da290b37ca168c59062a9a08cfbc0e5a38166ee2aea520e343c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8843 : ℕ := Short.expand stream stride rawCell10466
noncomputable def rawCell10467 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8172)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8844 : ℕ := Short.expand stream stride rawCell10467
noncomputable def rawCell10468 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8176)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8845 : ℕ := Short.expand stream stride rawCell10468
noncomputable def rawCell10469 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8180)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8846 : ℕ := Short.expand stream stride rawCell10469
noncomputable def rawCell10470 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8187)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8847 : ℕ := Short.expand stream stride rawCell10470
noncomputable def rawCell10471 : ℕ := by
  run_tac
    let w := short (thin 10 0x17a801aa294e2829728032ccf345d2db8ba56d16b3ef06968e009bb8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8848 : ℕ := Short.expand stream stride rawCell10471
noncomputable def rawCell10472 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8188)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8849 : ℕ := Short.expand stream stride rawCell10472
noncomputable def rawCell10473 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8192)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8850 : ℕ := Short.expand stream stride rawCell10473
noncomputable def rawCell10474 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8196)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8851 : ℕ := Short.expand stream stride rawCell10474
noncomputable def rawCell10475 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8200)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8852 : ℕ := Short.expand stream stride rawCell10475
noncomputable def rawCell10476 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8853 : ℕ := Short.expand stream stride rawCell10476
noncomputable def rawCell10477 : ℕ := by
  run_tac
    let w := short (thin 10 0x1a58019ad4ae25f972cf52cc7ea0d0cfc1a60182ab530697fe0081f0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8854 : ℕ := Short.expand stream stride rawCell10477
noncomputable def rawCell10478 : ℕ := by
  run_tac
    let w := short (thin 10 0x146c0188acae2469724bf2ce191ad085c1a19f82ab550696a600affc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8855 : ℕ := Short.expand stream stride rawCell10478
noncomputable def rawCell10479 : ℕ := by
  run_tac
    let w := short (thin 10 0x132c0188c4ae24197248d2cdf21ad08fc1a10b82abb50696aa00ad4c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8856 : ℕ := Short.expand stream stride rawCell10479
noncomputable def rawCell10480 : ℕ := by
  run_tac
    let w := short (thin 10 0x16cc018f7cae41d9724832cc27e0d28dc1a11f82b4c306976a00ad5401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8857 : ℕ := Short.expand stream stride rawCell10480
noncomputable def rawCell10481 : ℕ := by
  run_tac
    let w := short (thin 28 0x19e0108be0151640e2d98094cb0243ed2d4776551114af0ff9703df2b44625d22a4a721494a2212890765b120cad24695a1d306027e0bbe434f51b81223f04c42e09aa4c1b11182623705298602aed401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8858 : ℕ := Short.expand stream stride rawCell10481
noncomputable def rawCell10482 : ℕ := by
  run_tac
    let w := short (thin 40 0x4d80208be0291640c2d98174cb01486d29c7da590a84bd1e19463bb2c8dc25490bcb20fc9701e72b47c65c883ca222297c1ff2bc7be5b08c4b04549464292b44425c20eca824195a48d2f43a6030484037da68c13f049f21aba6bc090dd8361b900847e01085c0b54980222300c46e05d30c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8859 : ℕ := Short.expand stream stride rawCell10482
noncomputable def rawCell10483 : ℕ := by
  run_tac
    let w := short (thin 10 0x1498018e4cae11d9726fb2cc88e0d443b5a25b82a23706862200b0ac01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8860 : ℕ := Short.expand stream stride rawCell10483
noncomputable def rawCell10484 : ℕ := by
  run_tac
    let w := short (thin 10 0xdd4018504ae11097223b2ce2adad41335a8876aa22306846e008c4401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8861 : ℕ := Short.expand stream stride rawCell10484
noncomputable def rawCell10485 : ℕ := by
  run_tac
    let w := short (thin 10 0x11640187fcae2149722212cc4860d07fc1a8266aaa930684460088dc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8862 : ℕ := Short.expand stream stride rawCell10485
noncomputable def rawCell10486 : ℕ := by
  run_tac
    let w := short (thin 28 0xf30106b00153d40e22c8093750242412d49aa55138caf29e9701ff2b42825d2df4a745494a4cb2888525b0884ad11d95af5cd604860bc55b4f0ff81304cd4e21da9c5041b49182647705152602888c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8863 : ℕ := Short.expand stream stride rawCell10486
private noncomputable def wireM84R28S0 : ℕ × ℕ := ⟨(t3345 + ((t3346 + ((t6138 + ((t6139 + ((t4913 + ((t3348 + ((t3349 + ((t6140 + ((t6141 + ((t3350 + ((t6142 + ((t6148 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8723 + ((t8724 + ((t8725 + ((t8726 + ((t8728 + ((t8729 + ((t8730 + ((t8731 + ((t8732 + ((t8733 + ((t8734 + ((t8735 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM84R28S0 : Bundle.Follows s 35184372088832 wireM84R28S0.1 wireM84R28S0.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM84R28S1 : ℕ × ℕ := ⟨(t6154 + ((t3362 + ((t6155 + ((t6156 + ((t3370 + ((t6157 + ((t6158 + ((t3371 + ((t3372 + ((t3373 + ((t6159 + ((t6172 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8736 + ((t8749 + ((t8750 + ((t8751 + ((t8759 + ((t8760 + ((t8761 + ((t8763 + ((t8764 + ((t8765 + ((t8766 + ((t8767 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM84R28S1 : Bundle.Follows s 35184372088832 wireM84R28S1.1 wireM84R28S1.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM84R28S2 : ℕ × ℕ := ⟨(t3374 + ((t6173 + ((t6179 + ((t6185 + ((t3381 + ((t3382 + ((t3383 + ((t6186 + ((t3385 + ((t3386 + ((t3387 + ((t3388 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8768 + ((t8769 + ((t8770 + ((t8771 + ((t8778 + ((t8779 + ((t8780 + ((t8781 + ((t8783 + ((t8784 + ((t8785 + ((t8786 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM84R28S2 : Bundle.Follows s 35184372088832 wireM84R28S2.1 wireM84R28S2.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM84R28S3 : ℕ × ℕ := ⟨(t6192 + ((t3389 + ((t3390 + ((t6450 + ((t6492 + ((t3392 + ((t4915 + ((t4916 + ((t4917 + ((t6496 + ((t4918 + ((t4919 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8787 + ((t8788 + ((t8789 + ((t8790 + ((t8791 + ((t8793 + ((t8794 + ((t8795 + ((t8796 + ((t8797 + ((t8798 + ((t8799 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM84R28S3 : Bundle.Follows s 35184372088832 wireM84R28S3.1 wireM84R28S3.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM84R28S4 : ℕ × ℕ := ⟨(t6498 + ((t4920 + ((t4921 + ((t6514 + ((t6536 + ((t6538 + ((t6540 + ((t6548 + ((t6557 + ((t6559 + ((t6561 + ((t6565 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8800 + ((t8801 + ((t8802 + ((t8814 + ((t8815 + ((t8816 + ((t8817 + ((t8824 + ((t8825 + ((t8826 + ((t8827 + ((t8829 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM84R28S4 : Bundle.Follows s 35184372088832 wireM84R28S4.1 wireM84R28S4.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM84R28S5 : ℕ × ℕ := ⟨(t6567 + ((t6569 + ((t6576 + ((t6578 + ((t6580 + ((t6582 + ((t6584 + ((t6586 + ((t6594 + ((t6596 + ((t6598 + ((t6602 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8830 + ((t8831 + ((t8832 + ((t8833 + ((t8834 + ((t8835 + ((t8836 + ((t8837 + ((t8844 + ((t8845 + ((t8846 + ((t8847 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM84R28S5 : Bundle.Follows s 35184372088832 wireM84R28S5.1 wireM84R28S5.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM84R28S6 : ℕ × ℕ := ⟨(t6603 + ((t6605 + ((t6607 + ((t6609 + ((v1591 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8849 + ((t8850 + ((t8851 + ((t8852 + ((t8853 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM84R28S6 : Bundle.Follows s 35184372088832 wireM84R28S6.1 wireM84R28S6.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM84R21S0 : ℕ × ℕ := ⟨(t5753 + ((t5763 + (0 <<< 5)) <<< 5)), (t8748 + ((t8758 + (0 <<< 5)) <<< 5))⟩

private theorem wiredM84R21S0 : Bundle.Follows s 34359738368 wireM84R21S0.1 wireM84R21S0.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

lemma q8720 : Good s t8720 := shift hs t8720 70403103981568 0x81200587b00100008d40057d7000a0007c80057fa001800060600583a00170006f200585e000a000bda00349f000700147300323f0012001adc0031ac001d001f7e0031a80003001c0c003192001200115c0031cd00090014710031ba00120016c90031a600180012df0031a5000d0010440031db001900112f0031f90002002330003290001e0020670031f4000f0015a30032020016001667003204001000203b0032a9000300125100321e000d00134400324800180011310033330008000f090032ea000d00145e0033b6001d0059620016ab000600553c00127c00030055470012fc0006004f5b0012d8001200514300130d0017004f4b001a5b0009004b3e0015e2001b00509e001a8900020053ba0013d100020059660017f6000b0053460017f40001004f430013bb0003005585001826000b0053a100235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8721 : Good s t8721 := shift hs t8721 70403103982592 0x7c80074e500030020670057d7000e00125100583a001900134400585e00130057c50031a5001a005815003202001a00581c0032040015005346003333001a004f430032ea00010055850033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8722 : Good s t8722 := shift hs t8722 70403103981568 0x2f00074e500020006d70057e4001c0008d40057d700040007c80057fa001b00060600583a00160006f200585e000d000bda00349f001500147300323f000a001adc0031ac000a001c0c00319200150016c90031a600180010440031db000500112f0031f9000200233000329000130020670031f400090015a30032020018001667003204001100203b0032a9001400125100321e0002001344003248000c0011310033330006000f090032ea000b00145e0033b6000b0059620016ab00070057c50016fc0018004f4b001a5b001b004b3e0015e2001300509e001a89001400581500139a001800581c00139700110057980017b8000e0053ba0013d1000b0059660017f6000b0053460017f4001c004f430013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8723 : Good s t8723 := Bundle.recover ready fiveMask_ok wiredM84R28S0 0 (by decide) t8723 q3345 (by decide +kernel) (by decide +kernel)
lemma q8724 : Good s t8724 := Bundle.recover ready fiveMask_ok wiredM84R28S0 5 (by decide) t8724 q3346 (by decide +kernel) (by decide +kernel)
lemma q8725 : Good s t8725 := Bundle.recover ready fiveMask_ok wiredM84R28S0 10 (by decide) t8725 q6138 (by decide +kernel) (by decide +kernel)
lemma q8726 : Good s t8726 := Bundle.recover ready fiveMask_ok wiredM84R28S0 15 (by decide) t8726 q6139 (by decide +kernel) (by decide +kernel)
lemma q8727 : Good s t8727 := shift hs t8727 70403104014336 0x8d40074e500030023300057d7000e0015a300583a001900166700585e00130057ab0031a5001a005b97003202001a005bb50032040015005798003333001a0053ba0032ea00010059660033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8728 : Good s t8728 := Bundle.recover ready fiveMask_ok wiredM84R28S0 20 (by decide) t8728 q4913 (by decide +kernel) (by decide +kernel)
lemma q8729 : Good s t8729 := Bundle.recover ready fiveMask_ok wiredM84R28S0 25 (by decide) t8729 q3348 (by decide +kernel) (by decide +kernel)
lemma q8730 : Good s t8730 := Bundle.recover ready fiveMask_ok wiredM84R28S0 30 (by decide) t8730 q3349 (by decide +kernel) (by decide +kernel)
lemma q8731 : Good s t8731 := Bundle.recover ready fiveMask_ok wiredM84R28S0 35 (by decide) t8731 q6140 (by decide +kernel) (by decide +kernel)
lemma q8732 : Good s t8732 := Bundle.recover ready fiveMask_ok wiredM84R28S0 40 (by decide) t8732 q6141 (by decide +kernel) (by decide +kernel)
lemma q8733 : Good s t8733 := Bundle.recover ready fiveMask_ok wiredM84R28S0 45 (by decide) t8733 q3350 (by decide +kernel) (by decide +kernel)
lemma q8734 : Good s t8734 := Bundle.recover ready fiveMask_ok wiredM84R28S0 50 (by decide) t8734 q6142 (by decide +kernel) (by decide +kernel)
lemma q8735 : Good s t8735 := Bundle.recover ready fiveMask_ok wiredM84R28S0 55 (by decide) t8735 q6148 (by decide +kernel) (by decide +kernel)
lemma q8736 : Good s t8736 := Bundle.recover ready fiveMask_ok wiredM84R28S1 0 (by decide) t8736 q6154 (by decide +kernel) (by decide +kernel)
lemma q8737 : Good s t8737 := shift hs t8737 70403104964610 0x65c0074e500030010560057d7000e000f0b00583a001900135800585e00130050580031a5001a004aaa003202001a0050730032040015004f39003333001a004f9f0032ea00010054bf0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8738 : Good s t8738 := shift hs t8738 70403104964641 0x4ba0074e50003000d060057d7000e000ef300583a0019000f0b00585e0013004b340031a5001a004a8d003202001a004aaa0032040015004f29003333001a004f390032ea0001004f9f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8739 : Good s t8739 := shift hs t8739 70403104964672 0x5b00074e50003000eaa0057d7000e00113a00583a0019000ef300585e0013004f340031a5001a004ef3003202001a004a8d0032040015005369003333001a004f290032ea0001004f390033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8740 : Good s t8740 := shift hs t8740 70403104964640 0x1570074e5000800047a0057d700050004ab0057fa001c0005b000583a00090004ba00585e001200120f00323f0015000e79003192000a001044003290000f000d050031f40018000eaa003202000d000d06003204001a000f370032a90007000ecf00321e0005000d01003248000200113a0033330016000ef30032ea000d000f0b0033b6000d004fa00016ab0018004f340012d80017004b3400130d000f004ef30017b80009004a8d0013d10013004aaa0017f60013004f050017f4001b004a830013bb0013004ac6001826001400536900235e0005004f29001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8741 : Good s t8741 := shift hs t8741 70403104964640 0x52700587b001000047a0057d7000a0004ab0057fa00180005b000583a00170004ba00585e000a000b7f00349f000700120f00323f00120011a40031ac001d000d4e0031a80003000e790031920012000fb70031cd0009000d990031ba0012000e7b0031a60018000e910031a5000d0012080031db001900101e0031f90002001044003290001e000d050031f4000f000eaa0032020016000d060032040010000f370032a90003000ecf00321e000d000d01003248001800113a0033330008000ef30032ea000d000f0b0033b6001d004fa00016ab0006004f3a00127c0003004b570012fc0006004f340012d80012004b3400130d001700539e001a5b00090050330015e2001b005025001a890002004a8d0013d10002004aaa0017f6000b004f050017f40001004a830013bb0003004ac6001826000b00536900235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8742 : Good s t8742 := shift hs t8742 70403104965633 0x53d0074e50003000e960057d7000e000d0100583a001900107600585e00130050720031a5001a0045e8003202001a004c230032040015004a83003333001a004ac60032ea00010050520033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8743 : Good s t8743 := shift hs t8743 70403104965664 0x4ab0074e50003000d050057d7000e000ecf00583a0019000d0100585e0013004f720031a5001a004a22003202001a0045e80032040015004f05003333001a004a830032ea0001004ac60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8744 : Good s t8744 := shift hs t8744 70403104965632 0x1800074e500080005a60057d700050006d90057fa001c0004ab00583a000900053d00585e00120010f100323f0015001405003192000a0012df003290000f0012d00031f40018000d05003202000d000e96003204001a0016190032a90007000f3700321e00050011690032480002000ecf0033330016000d010032ea000d0010760033b6000d0050a70016ab0018004f720012d8001700507200130d000f004a220017b800090045e80013d10013004c230017f60013004f6a0017f4001b004b690013bb00130050a00018260014004f0500235e0005004a83001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def cells161 : List ℕ := [rawCell10304, rawCell10305, rawCell10306, rawCell10307, rawCell10308, rawCell10309, rawCell10310, rawCell10311, rawCell10312, rawCell10313, rawCell10314, rawCell10315, rawCell10316, rawCell10317, rawCell10318, rawCell10319, rawCell10320, rawCell10321, rawCell10322, rawCell10323, rawCell10324, rawCell10325, rawCell10326, rawCell10327, rawCell10328, rawCell10329, rawCell10330, rawCell10331, rawCell10332, rawCell10333, rawCell10334, rawCell10335, rawCell10336, rawCell10337, rawCell10338, rawCell10339, rawCell10340, rawCell10341, rawCell10342, rawCell10343, rawCell10344, rawCell10345, rawCell10346, rawCell10347, rawCell10348, rawCell10349, rawCell10350, rawCell10351, rawCell10352, rawCell10353, rawCell10354, rawCell10355, rawCell10356, rawCell10357, rawCell10358, rawCell10359, rawCell10360, rawCell10361, rawCell10362, rawCell10363, rawCell10364, rawCell10365, rawCell10366, rawCell10367]
noncomputable def group161 : Short.Bucket s stream stride := ⟨cells161,by decide +kernel,directPush (x:=rawCell10304) (by decide +kernel) q8681 (directPush (x:=rawCell10305) (by decide +kernel) q8682 (directPush (x:=rawCell10306) (by decide +kernel) q8683 (directPush (x:=rawCell10307) (by decide +kernel) q8684 (directPush (x:=rawCell10308) (by decide +kernel) q8685 (directPush (x:=rawCell10309) (by decide +kernel) q8686 (directPush (x:=rawCell10310) (by decide +kernel) q8687 (directPush (x:=rawCell10311) (by decide +kernel) q8688 (directPush (x:=rawCell10312) (by decide +kernel) q8689 (directPush (x:=rawCell10313) (by decide +kernel) q8690 (directPush (x:=rawCell10314) (by decide +kernel) q8691 (directPush (x:=rawCell10315) (by decide +kernel) q8692 (directPush (x:=rawCell10316) (by decide +kernel) q8693 (directPush (x:=rawCell10317) (by decide +kernel) q8694 (directPush (x:=rawCell10318) (by decide +kernel) q8695 (directPush (x:=rawCell10319) (by decide +kernel) q8696 (directPush (x:=rawCell10320) (by decide +kernel) q8697 (directPush (x:=rawCell10321) (by decide +kernel) q8698 (directPush (x:=rawCell10322) (by decide +kernel) q8699 (directPush (x:=rawCell10323) (by decide +kernel) q8700 (directPush (x:=rawCell10324) (by decide +kernel) q8701 (directPush (x:=rawCell10325) (by decide +kernel) q8702 (directPush (x:=rawCell10326) (by decide +kernel) q8703 (directPush (x:=rawCell10327) (by decide +kernel) q8704 (directPush (x:=rawCell10328) (by decide +kernel) q8705 (directPush (x:=rawCell10329) (by decide +kernel) q8706 (directPush (x:=rawCell10330) (by decide +kernel) q8707 (directPush (x:=rawCell10331) (by decide +kernel) q8708 (directPush (x:=rawCell10332) (by decide +kernel) q8709 (directPush (x:=rawCell10333) (by decide +kernel) q8710 (directPush (x:=rawCell10334) (by decide +kernel) q8711 (directPush (x:=rawCell10335) (by decide +kernel) q8712 (directPush (x:=rawCell10336) (by decide +kernel) q8713 (directPush (x:=rawCell10337) (by decide +kernel) q8714 (directPush (x:=rawCell10338) (by decide +kernel) q8715 (directPush (x:=rawCell10339) (by decide +kernel) q8716 (directPush (x:=rawCell10340) (by decide +kernel) q8717 (directPush (x:=rawCell10341) (by decide +kernel) q8718 (directPush (x:=rawCell10342) (by decide +kernel) q8719 (directPush (x:=rawCell10343) (by decide +kernel) q8720 (directPush (x:=rawCell10344) (by decide +kernel) q8721 (directPush (x:=rawCell10345) (by decide +kernel) q8722 (directPush (x:=rawCell10346) (by decide +kernel) q8723 (directPush (x:=rawCell10347) (by decide +kernel) q8724 (directPush (x:=rawCell10348) (by decide +kernel) q8725 (directPush (x:=rawCell10349) (by decide +kernel) q8726 (directPush (x:=rawCell10350) (by decide +kernel) q8727 (directPush (x:=rawCell10351) (by decide +kernel) q8728 (directPush (x:=rawCell10352) (by decide +kernel) q8729 (directPush (x:=rawCell10353) (by decide +kernel) q8730 (directPush (x:=rawCell10354) (by decide +kernel) q8731 (directPush (x:=rawCell10355) (by decide +kernel) q8732 (directPush (x:=rawCell10356) (by decide +kernel) q8733 (directPush (x:=rawCell10357) (by decide +kernel) q8734 (directPush (x:=rawCell10358) (by decide +kernel) q8735 (directPush (x:=rawCell10359) (by decide +kernel) q8736 (directPush (x:=rawCell10360) (by decide +kernel) q8737 (directPush (x:=rawCell10361) (by decide +kernel) q8738 (directPush (x:=rawCell10362) (by decide +kernel) q8739 (directPush (x:=rawCell10363) (by decide +kernel) q8740 (directPush (x:=rawCell10364) (by decide +kernel) q8741 (directPush (x:=rawCell10365) (by decide +kernel) q8742 (directPush (x:=rawCell10366) (by decide +kernel) q8743 (directPush (x:=rawCell10367) (by decide +kernel) q8744 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q8745 : Good s t8745 := shift hs t8745 70403104965632 0x5d700587b00100005a60057d7000a0006d90057fa00180004ab00583a001700053d00585e000a000b6a00349f00070010f100323f00120011710031ac001d0011490031a800030014050031920012000e790031cd00090010390031ba001200108d0031a600180015410031a5000d000e910031db00190010b80031f900020012df003290001e0012d00031f4000f000d050032020016000e9600320400100016190032a90003000f3700321e000d0011690032480018000ecf0033330008000d010032ea000d0010760033b6001d0050a70016ab0006004a8e00127c0003004c250012fc0006004f720012d8001200507200130d0017004f34001a5b0009004b340015e2001b005058001a8900020045e80013d10002004c230017f6000b004f6a0017f40001004b690013bb00030050a0001826000b004f0500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8746 : Good s t8746 := shift hs t8746 70403104966656 0x6d90074e500030012d00057d7000e000f3700583a001900116900585e00130059d50031a5001a004f09003202001a00511e0032040015004f6a003333001a004b690032ea00010050a00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8747 : Good s t8747 := shift hs t8747 70403104965632 0x1800074e500020006160057e4001c0005a60057d700040006d90057fa001b0004ab00583a001600053d00585e000d000b6a00349f00150010f100323f000a0011710031ac000a001405003192001500108d0031a60018000e910031db00050010b80031f900020012df00329000130012d00031f40009000d050032020018000e9600320400110016190032a90014000f3700321e0002001169003248000c000ecf0033330006000d010032ea000b0010760033b6000b0050a70016ab00070059d50016fc0018004f34001a5b001b004b340015e20013005058001a890014004f0900139a001800511e0013970011004a220017b8000e0045e80013d1000b004c230017f6000b004f6a0017f4001c004b690013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8748 : Good s t8748 := Bundle.recover ready fiveMask_ok wiredM84R21S0 0 (by decide) t8748 q5753 (by decide +kernel) (by decide +kernel)
lemma q8749 : Good s t8749 := Bundle.recover ready fiveMask_ok wiredM84R28S1 5 (by decide) t8749 q3362 (by decide +kernel) (by decide +kernel)
lemma q8750 : Good s t8750 := Bundle.recover ready fiveMask_ok wiredM84R28S1 10 (by decide) t8750 q6155 (by decide +kernel) (by decide +kernel)
lemma q8751 : Good s t8751 := Bundle.recover ready fiveMask_ok wiredM84R28S1 15 (by decide) t8751 q6156 (by decide +kernel) (by decide +kernel)
lemma q8752 : Good s t8752 := shift hs t8752 70403104997377 0x5350074e5000300112f0057d7000e000d0600583a001900105600585e0013004c250031a5001a004b3e003202001a00509e0032040015004a8d003333001a004aaa0032ea00010050730033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8753 : Good s t8753 := shift hs t8753 70403104997408 0x47a0074e500030010440057d7000e000eaa00583a0019000d0600585e0013004a8e0031a5001a004f4b003202001a004b3e0032040015004ef3003333001a004a8d0032ea0001004aaa0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8754 : Good s t8754 := shift hs t8754 70403104997376 0x1740074e500080006d70057d700050005a60057fa001c00047a00583a000900053500585e0012000f8b00323f0015001149003192000a0016c9003290000f0012df0031f40018001044003202000d00112f003204001a0012d00032a90007000d0500321e0005000e960032480002000eaa0033330016000d060032ea000d0010560033b6000d0055050016ab0018004a8e0012d80017004c2500130d000f004f4b0017b80009004b3e0013d1001300509e0017f60013004a220017f4001b0045e80013bb0013004c230018260014004ef300235e0005004a8d001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8755 : Good s t8755 := shift hs t8755 70403104997376 0x5ea00587b00100006d70057d7000a0005a60057fa001800047a00583a001700053500585e000a000b5200349f0007000f8b00323f00120012e00031ac001d001adc0031a800030011490031920012000d4e0031cd0009000ecd0031ba00120013c40031a6001800108d0031a5000d000e7b0031db00190010340031f900020016c9003290001e0012df0031f4000f001044003202001600112f00320400100012d00032a90003000d0500321e000d000e960032480018000eaa0033330008000d060032ea000d0010560033b6001d0055050016ab0006004fe000127c000300508a0012fc0006004a8e0012d80012004c2500130d0017004f3a001a5b0009004b570015e2001b005048001a890002004b3e0013d1000200509e0017f6000b004a220017f400010045e80013bb0003004c23001826000b004ef300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8756 : Good s t8756 := shift hs t8756 70403104998400 0x5a60074e500030012df0057d7000e000d0500583a0019000e9600585e00130055600031a5001a004f5b003202001a0051430032040015004a22003333001a0045e80032ea0001004c230033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8757 : Good s t8757 := shift hs t8757 70403104997376 0x1740074e500020006370057e4001c0006d70057d700040005a60057fa001b00047a00583a001600053500585e000d000b5200349f0015000f8b00323f000a0012e00031ac000a00114900319200150013c40031a60018000e7b0031db00050010340031f900020016c900329000130012df0031f40009001044003202001800112f00320400110012d00032a90014000d0500321e0002000e96003248000c000eaa0033330006000d060032ea000b0010560033b6000b0055050016ab00070055600016fc0018004f3a001a5b001b004b570015e20013005048001a890014004f5b00139a00180051430013970011004f4b0017b8000e004b3e0013d1000b00509e0017f6000b004a220017f4001c0045e80013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8758 : Good s t8758 := Bundle.recover ready fiveMask_ok wiredM84R21S0 5 (by decide) t8758 q5763 (by decide +kernel) (by decide +kernel)
lemma q8759 : Good s t8759 := Bundle.recover ready fiveMask_ok wiredM84R28S1 20 (by decide) t8759 q3370 (by decide +kernel) (by decide +kernel)
lemma q8760 : Good s t8760 := Bundle.recover ready fiveMask_ok wiredM84R28S1 25 (by decide) t8760 q6157 (by decide +kernel) (by decide +kernel)
lemma q8761 : Good s t8761 := Bundle.recover ready fiveMask_ok wiredM84R28S1 30 (by decide) t8761 q6158 (by decide +kernel) (by decide +kernel)
lemma q8762 : Good s t8762 := shift hs t8762 70403105030144 0x6d70074e500030016c90057d7000e00104400583a001900112f00585e00130055540031a5001a00553c003202001a0055470032040015004f4b003333001a004b3e0032ea000100509e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8763 : Good s t8763 := Bundle.recover ready fiveMask_ok wiredM84R28S1 35 (by decide) t8763 q3371 (by decide +kernel) (by decide +kernel)
lemma q8764 : Good s t8764 := Bundle.recover ready fiveMask_ok wiredM84R28S1 40 (by decide) t8764 q3372 (by decide +kernel) (by decide +kernel)
lemma q8765 : Good s t8765 := Bundle.recover ready fiveMask_ok wiredM84R28S1 45 (by decide) t8765 q3373 (by decide +kernel) (by decide +kernel)
lemma q8766 : Good s t8766 := Bundle.recover ready fiveMask_ok wiredM84R28S1 50 (by decide) t8766 q6159 (by decide +kernel) (by decide +kernel)
lemma q8767 : Good s t8767 := Bundle.recover ready fiveMask_ok wiredM84R28S1 55 (by decide) t8767 q6172 (by decide +kernel) (by decide +kernel)
lemma q8768 : Good s t8768 := Bundle.recover ready fiveMask_ok wiredM84R28S2 0 (by decide) t8768 q3374 (by decide +kernel) (by decide +kernel)
lemma q8769 : Good s t8769 := Bundle.recover ready fiveMask_ok wiredM84R28S2 5 (by decide) t8769 q6173 (by decide +kernel) (by decide +kernel)
lemma q8770 : Good s t8770 := Bundle.recover ready fiveMask_ok wiredM84R28S2 10 (by decide) t8770 q6179 (by decide +kernel) (by decide +kernel)
lemma q8771 : Good s t8771 := Bundle.recover ready fiveMask_ok wiredM84R28S2 15 (by decide) t8771 q6185 (by decide +kernel) (by decide +kernel)
lemma q8772 : Good s t8772 := shift hs t8772 70403106013185 0x6800074e500030010340057d7000e00101e00583a00190012d500585e00130050bf0031a5001a004b57003202001a0050480032040015005033003333001a0050250032ea00010054550033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8773 : Good s t8773 := shift hs t8773 70403106013216 0x5df0074e50003000e7b0057d7000e00120800583a001900101e00585e0013004feb0031a5001a004f3a003202001a004b57003204001500539e003333001a0050330032ea00010050250033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8774 : Good s t8774 := shift hs t8774 70403106013184 0x22f0074e500080006370057d700050006160057fa001c0005df00583a000900068000585e00120014b400323f0015001171003192000a0013c4003290000f00108d0031f40018000e7b003202000d001034003204001a0015410032a90007000e9100321e00050010b80032480002001208003333001600101e0032ea000d0012d50033b6000d00548a0016ab0018004feb0012d800170050bf00130d000f004f3a0017b80009004b570013d100130050480017f60013004f340017f4001b004b340013bb0013005058001826001400539e00235e0005005033001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8775 : Good s t8775 := shift hs t8775 70403106013184 0x77800587b00100006370057d7000a0006160057fa00180005df00583a001700068000585e000a000c0100349f00070014b400323f001200183c0031ac001d0012e00031a8000300117100319200120011a40031cd00090013ba0031ba001200131a0031a600180014c20031a5000d0014bb0031db001900152e0031f900020013c4003290001e00108d0031f4000f000e7b003202001600103400320400100015410032a90003000e9100321e000d0010b80032480018001208003333000800101e0032ea000d0012d50033b6001d00548a0016ab0006004fa000127c00030050b00012fc0006004feb0012d800120050bf00130d0017005512001a5b00090051690015e2001b005440001a890002004b570013d100020050480017f6000b004f340017f40001004b340013bb0003005058001826000b00539e00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8776 : Good s t8776 := shift hs t8776 70403106014208 0x6160074e5000300108d0057d7000e000e9100583a00190010b800585e00130059240031a5001a004a8e003202001a004c250032040015004f34003333001a004b340032ea00010050580033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8777 : Good s t8777 := shift hs t8777 70403106013184 0x22f0074e500020008110057e4001c0006370057d700040006160057fa001b0005df00583a001600068000585e000d000c0100349f00150014b400323f000a00183c0031ac000a001171003192001500131a0031a600180014bb0031db000500152e0031f900020013c4003290001300108d0031f40009000e7b003202001800103400320400110015410032a90014000e9100321e00020010b8003248000c001208003333000600101e0032ea000b0012d50033b6000b00548a0016ab00070059240016fc0018005512001a5b001b0051690015e20013005440001a890014004a8e00139a0018004c250013970011004f3a0017b8000e004b570013d1000b0050480017f6000b004f340017f4001c004b340013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8778 : Good s t8778 := Bundle.recover ready fiveMask_ok wiredM84R28S2 20 (by decide) t8778 q3381 (by decide +kernel) (by decide +kernel)
lemma q8779 : Good s t8779 := Bundle.recover ready fiveMask_ok wiredM84R28S2 25 (by decide) t8779 q3382 (by decide +kernel) (by decide +kernel)
lemma q8780 : Good s t8780 := Bundle.recover ready fiveMask_ok wiredM84R28S2 30 (by decide) t8780 q3383 (by decide +kernel) (by decide +kernel)
lemma q8781 : Good s t8781 := Bundle.recover ready fiveMask_ok wiredM84R28S2 35 (by decide) t8781 q6186 (by decide +kernel) (by decide +kernel)
lemma q8782 : Good s t8782 := shift hs t8782 70403106045952 0x6370074e500030013c40057d7000e000e7b00583a001900103400585e00130050a70031a5001a004fe0003202001a00508a0032040015004f3a003333001a004b570032ea00010050480033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8783 : Good s t8783 := Bundle.recover ready fiveMask_ok wiredM84R28S2 40 (by decide) t8783 q3385 (by decide +kernel) (by decide +kernel)
lemma q8784 : Good s t8784 := Bundle.recover ready fiveMask_ok wiredM84R28S2 45 (by decide) t8784 q3386 (by decide +kernel) (by decide +kernel)
lemma q8785 : Good s t8785 := Bundle.recover ready fiveMask_ok wiredM84R28S2 50 (by decide) t8785 q3387 (by decide +kernel) (by decide +kernel)
lemma q8786 : Good s t8786 := Bundle.recover ready fiveMask_ok wiredM84R28S2 55 (by decide) t8786 q3388 (by decide +kernel) (by decide +kernel)
lemma q8787 : Good s t8787 := Bundle.recover ready fiveMask_ok wiredM84R28S3 0 (by decide) t8787 q6192 (by decide +kernel) (by decide +kernel)
lemma q8788 : Good s t8788 := Bundle.recover ready fiveMask_ok wiredM84R28S3 5 (by decide) t8788 q3389 (by decide +kernel) (by decide +kernel)
lemma q8789 : Good s t8789 := Bundle.recover ready fiveMask_ok wiredM84R28S3 10 (by decide) t8789 q3390 (by decide +kernel) (by decide +kernel)
lemma q8790 : Good s t8790 := Bundle.recover ready fiveMask_ok wiredM84R28S3 15 (by decide) t8790 q6450 (by decide +kernel) (by decide +kernel)
lemma q8791 : Good s t8791 := Bundle.recover ready fiveMask_ok wiredM84R28S3 20 (by decide) t8791 q6492 (by decide +kernel) (by decide +kernel)
lemma q8792 : Good s t8792 := shift hs t8792 70403107061760 0x8110074e5000300131a0057d7000e0014bb00583a001900152e00585e00130059c80031a5001a004fa0003202001a0050b00032040015005512003333001a0051690032ea00010054400033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8793 : Good s t8793 := Bundle.recover ready fiveMask_ok wiredM84R28S3 25 (by decide) t8793 q3392 (by decide +kernel) (by decide +kernel)
lemma q8794 : Good s t8794 := Bundle.recover ready fiveMask_ok wiredM84R28S3 30 (by decide) t8794 q4915 (by decide +kernel) (by decide +kernel)
lemma q8795 : Good s t8795 := Bundle.recover ready fiveMask_ok wiredM84R28S3 35 (by decide) t8795 q4916 (by decide +kernel) (by decide +kernel)
lemma q8796 : Good s t8796 := Bundle.recover ready fiveMask_ok wiredM84R28S3 40 (by decide) t8796 q4917 (by decide +kernel) (by decide +kernel)
lemma q8797 : Good s t8797 := Bundle.recover ready fiveMask_ok wiredM84R28S3 45 (by decide) t8797 q6496 (by decide +kernel) (by decide +kernel)
lemma q8798 : Good s t8798 := Bundle.recover ready fiveMask_ok wiredM84R28S3 50 (by decide) t8798 q4918 (by decide +kernel) (by decide +kernel)
lemma q8799 : Good s t8799 := Bundle.recover ready fiveMask_ok wiredM84R28S3 55 (by decide) t8799 q4919 (by decide +kernel) (by decide +kernel)
lemma q8800 : Good s t8800 := Bundle.recover ready fiveMask_ok wiredM84R28S4 0 (by decide) t8800 q6498 (by decide +kernel) (by decide +kernel)
lemma q8801 : Good s t8801 := Bundle.recover ready fiveMask_ok wiredM84R28S4 5 (by decide) t8801 q4920 (by decide +kernel) (by decide +kernel)
lemma q8802 : Good s t8802 := Bundle.recover ready fiveMask_ok wiredM84R28S4 10 (by decide) t8802 q4921 (by decide +kernel) (by decide +kernel)
lemma q8803 : Good s t8803 := shift hs t8803 70403137470466 0x7110074e500030012ec0057d7000e00116300583a00190015e300585e0013004f760031a5001a004bc4003202001a0054480032040015005040003333001a00502f0032ea000100583b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8804 : Good s t8804 := shift hs t8804 70403137470497 0x5660074e50003000eb00057d7000e00112a00583a001900116300585e001300474b0031a5001a004bd6003202001a004bc40032040015005067003333001a0050400032ea000100502f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8805 : Good s t8805 := shift hs t8805 70403137470528 0x6280074e500030010fe0057d7000e00143700583a001900112a00585e0013004b580031a5001a005059003202001a004bd60032040015005422003333001a0050670032ea00010050400033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8806 : Good s t8806 := shift hs t8806 70403137470496 0x1af0074e500080005250057d700050005440057fa001c00062800583a000900056600585e00120015b000323f00150018e6003192000a00115c003290000f000ecb0031f400180010fe003202000d000eb0003204001a00175f0032a9000700113000321e0005000f040032480002001437003333001600112a0032ea000d0011630033b6000d004b2f0016ab0018004b580012d8001700474b00130d000f0050590017b80009004bd60013d10013004bc40017f6001300504a0017f4001b004c070013bb0013004bed001826001400542200235e0005005067001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8807 : Good s t8807 := shift hs t8807 70403137470496 0x88f00587b00100005250057d7000a0005440057fa001800062800583a001700056600585e000a000c4400349f00070015b000323f00120018df0031ac001d0014440031a800030018e600319200120016f50031cd000900147f0031ba0012000d4e0031a60018000e790031a5000d000fb70031db0019000d990031f9000200115c003290001e000ecb0031f4000f0010fe0032020016000eb0003204001000175f0032a9000300113000321e000d000f040032480018001437003333000800112a0032ea000d0011630033b6001d004b2f0016ab0006004abb00127c00030046670012fc0006004b580012d8001200474b00130d0017004f64001a5b0009004aeb0015e2001b004af5001a890002004bd60013d10002004bc40017f6000b00504a0017f40001004c070013bb0003004bed001826000b00542200235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8808 : Good s t8808 := shift hs t8808 70403137471489 0x69f0074e500030011b30057d7000e000f0400583a001900134500585e00130051bb0031a5001a0047dd003202001a0050ac0032040015004c07003333001a004bed0032ea00010054520033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def cells162 : List ℕ := [rawCell10368, rawCell10369, rawCell10370, rawCell10371, rawCell10372, rawCell10373, rawCell10374, rawCell10375, rawCell10376, rawCell10377, rawCell10378, rawCell10379, rawCell10380, rawCell10381, rawCell10382, rawCell10383, rawCell10384, rawCell10385, rawCell10386, rawCell10387, rawCell10388, rawCell10389, rawCell10390, rawCell10391, rawCell10392, rawCell10393, rawCell10394, rawCell10395, rawCell10396, rawCell10397, rawCell10398, rawCell10399, rawCell10400, rawCell10401, rawCell10402, rawCell10403, rawCell10404, rawCell10405, rawCell10406, rawCell10407, rawCell10408, rawCell10409, rawCell10410, rawCell10411, rawCell10412, rawCell10413, rawCell10414, rawCell10415, rawCell10416, rawCell10417, rawCell10418, rawCell10419, rawCell10420, rawCell10421, rawCell10422, rawCell10423, rawCell10424, rawCell10425, rawCell10426, rawCell10427, rawCell10428, rawCell10429, rawCell10430, rawCell10431]
noncomputable def group162 : Short.Bucket s stream stride := ⟨cells162,by decide +kernel,directPush (x:=rawCell10368) (by decide +kernel) q8745 (directPush (x:=rawCell10369) (by decide +kernel) q8746 (directPush (x:=rawCell10370) (by decide +kernel) q8747 (directPush (x:=rawCell10371) (by decide +kernel) q8748 (directPush (x:=rawCell10372) (by decide +kernel) q8749 (directPush (x:=rawCell10373) (by decide +kernel) q8750 (directPush (x:=rawCell10374) (by decide +kernel) q8751 (directPush (x:=rawCell10375) (by decide +kernel) q8752 (directPush (x:=rawCell10376) (by decide +kernel) q8753 (directPush (x:=rawCell10377) (by decide +kernel) q8754 (directPush (x:=rawCell10378) (by decide +kernel) q8755 (directPush (x:=rawCell10379) (by decide +kernel) q8756 (directPush (x:=rawCell10380) (by decide +kernel) q8757 (directPush (x:=rawCell10381) (by decide +kernel) q8758 (directPush (x:=rawCell10382) (by decide +kernel) q8759 (directPush (x:=rawCell10383) (by decide +kernel) q8760 (directPush (x:=rawCell10384) (by decide +kernel) q8761 (directPush (x:=rawCell10385) (by decide +kernel) q8762 (directPush (x:=rawCell10386) (by decide +kernel) q8763 (directPush (x:=rawCell10387) (by decide +kernel) q8764 (directPush (x:=rawCell10388) (by decide +kernel) q8765 (directPush (x:=rawCell10389) (by decide +kernel) q8766 (directPush (x:=rawCell10390) (by decide +kernel) q8767 (directPush (x:=rawCell10391) (by decide +kernel) q8768 (directPush (x:=rawCell10392) (by decide +kernel) q8769 (directPush (x:=rawCell10393) (by decide +kernel) q8770 (directPush (x:=rawCell10394) (by decide +kernel) q8771 (directPush (x:=rawCell10395) (by decide +kernel) q8772 (directPush (x:=rawCell10396) (by decide +kernel) q8773 (directPush (x:=rawCell10397) (by decide +kernel) q8774 (directPush (x:=rawCell10398) (by decide +kernel) q8775 (directPush (x:=rawCell10399) (by decide +kernel) q8776 (directPush (x:=rawCell10400) (by decide +kernel) q8777 (directPush (x:=rawCell10401) (by decide +kernel) q8778 (directPush (x:=rawCell10402) (by decide +kernel) q8779 (directPush (x:=rawCell10403) (by decide +kernel) q8780 (directPush (x:=rawCell10404) (by decide +kernel) q8781 (directPush (x:=rawCell10405) (by decide +kernel) q8782 (directPush (x:=rawCell10406) (by decide +kernel) q8783 (directPush (x:=rawCell10407) (by decide +kernel) q8784 (directPush (x:=rawCell10408) (by decide +kernel) q8785 (directPush (x:=rawCell10409) (by decide +kernel) q8786 (directPush (x:=rawCell10410) (by decide +kernel) q8787 (directPush (x:=rawCell10411) (by decide +kernel) q8788 (directPush (x:=rawCell10412) (by decide +kernel) q8789 (directPush (x:=rawCell10413) (by decide +kernel) q8790 (directPush (x:=rawCell10414) (by decide +kernel) q8791 (directPush (x:=rawCell10415) (by decide +kernel) q8792 (directPush (x:=rawCell10416) (by decide +kernel) q8793 (directPush (x:=rawCell10417) (by decide +kernel) q8794 (directPush (x:=rawCell10418) (by decide +kernel) q8795 (directPush (x:=rawCell10419) (by decide +kernel) q8796 (directPush (x:=rawCell10420) (by decide +kernel) q8797 (directPush (x:=rawCell10421) (by decide +kernel) q8798 (directPush (x:=rawCell10422) (by decide +kernel) q8799 (directPush (x:=rawCell10423) (by decide +kernel) q8800 (directPush (x:=rawCell10424) (by decide +kernel) q8801 (directPush (x:=rawCell10425) (by decide +kernel) q8802 (directPush (x:=rawCell10426) (by decide +kernel) q8803 (directPush (x:=rawCell10427) (by decide +kernel) q8804 (directPush (x:=rawCell10428) (by decide +kernel) q8805 (directPush (x:=rawCell10429) (by decide +kernel) q8806 (directPush (x:=rawCell10430) (by decide +kernel) q8807 (directPush (x:=rawCell10431) (by decide +kernel) q8808 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q8809 : Good s t8809 := shift hs t8809 70403137471520 0x5440074e50003000ecb0057d7000e00113000583a0019000f0400585e0013004ccc0031a5001a004bc2003202001a0047dd003204001500504a003333001a004c070032ea0001004bed0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8810 : Good s t8810 := shift hs t8810 70403137471488 0x2500074e500080006d40057d7000500080e0057fa001c00054400583a000900069f00585e0012001a0f00323f001500234a003192000a001c0c003290000f001c3b0031f40018000ecb003202000d0011b3003204001a001fb10032a9000700175f00321e0005001be600324800020011300033330016000f040032ea000d0013450033b6000d004f5c0016ab0018004ccc0012d800170051bb00130d000f004bc20017b800090047dd0013d100130050ac0017f600130057910017f4001b0054e80013bb0013005664001826001400504a00235e0005004c07001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8811 : Good s t8811 := shift hs t8811 70403137471488 0x91200587b00100006d40057d7000a00080e0057fa001800054400583a001700069f00585e000a000d4400349f0007001a0f00323f001200173a0031ac001d0020730031a8000300234a00319200120018e60031cd0009001dc70031ba00120011490031a600180014050031a5000d000e790031db00190010390031f90002001c0c003290001e001c3b0031f4000f000ecb00320200160011b30032040010001fb10032a9000300175f00321e000d001be600324800180011300033330008000f040032ea000d0013450033b6001d004f5c0016ab00060046f000127c0003004b6a0012fc0006004ccc0012d800120051bb00130d0017004b58001a5b000900474b0015e2001b004f76001a8900020047dd0013d100020050ac0017f6000b0057910017f400010054e80013bb0003005664001826000b00504a00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8812 : Good s t8812 := shift hs t8812 70403137472512 0x80e0074e50003001c3b0057d7000e00175f00583a0019001be600585e001300571e0031a5001a0054f5003202001a0054c30032040015005791003333001a0054e80032ea00010056640033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8813 : Good s t8813 := shift hs t8813 70403137471488 0x2500074e500020005d70057e4001c0006d40057d7000400080e0057fa001b00054400583a001600069f00585e000d000d4400349f0015001a0f00323f000a00173a0031ac000a00234a00319200150011490031a60018000e790031db00050010390031f90002001c0c0032900013001c3b0031f40009000ecb00320200180011b30032040011001fb10032a9001400175f00321e0002001be6003248000c0011300033330006000f040032ea000b0013450033b6000b004f5c0016ab000700571e0016fc0018004b58001a5b001b00474b0015e20013004f76001a8900140054f500139a00180054c30013970011004bc20017b8000e0047dd0013d1000b0050ac0017f6000b0057910017f4001c0054e80013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8814 : Good s t8814 := Bundle.recover ready fiveMask_ok wiredM84R28S4 15 (by decide) t8814 q6514 (by decide +kernel) (by decide +kernel)
lemma q8815 : Good s t8815 := Bundle.recover ready fiveMask_ok wiredM84R28S4 20 (by decide) t8815 q6536 (by decide +kernel) (by decide +kernel)
lemma q8816 : Good s t8816 := Bundle.recover ready fiveMask_ok wiredM84R28S4 25 (by decide) t8816 q6538 (by decide +kernel) (by decide +kernel)
lemma q8817 : Good s t8817 := Bundle.recover ready fiveMask_ok wiredM84R28S4 30 (by decide) t8817 q6540 (by decide +kernel) (by decide +kernel)
lemma q8818 : Good s t8818 := shift hs t8818 70403137503233 0x5db0074e500030014710057d7000e000eb000583a00190012ec00585e0013004b6a0031a5001a004bdd003202001a0055000032040015004bd6003333001a004bc40032ea00010054480033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8819 : Good s t8819 := shift hs t8819 70403137503264 0x5250074e5000300115c0057d7000e0010fe00583a0019000eb000585e00130046f00031a5001a005007003202001a004bdd0032040015005059003333001a004bd60032ea0001004bc40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8820 : Good s t8820 := shift hs t8820 70403137503232 0x2410074e500080008120057d700050006d40057fa001c00052500583a00090005db00585e00120012b500323f0015002073003192000a001f7e003290000f001c0c0031f4001800115c003202000d001471003204001a001c3b0032a90007000ecb00321e00050011b300324800020010fe0033330016000eb00032ea000d0012ec0033b6000d0055b80016ab00180046f00012d80017004b6a00130d000f0050070017b80009004bdd0013d100130055000017f60013004bc20017f4001b0047dd0013bb00130050ac001826001400505900235e0005004bd6001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8821 : Good s t8821 := shift hs t8821 70403137503232 0x90000587b00100008120057d7000a0006d40057fa001800052500583a00170005db00585e000a000ba400349f00070012b500323f0012001c530031ac001d00242e0031a8000300207300319200120014440031cd00090017470031ba0012001adc0031a600180011490031a5000d000d4e0031db0019000ecd0031f90002001f7e003290001e001c0c0031f4000f00115c00320200160014710032040010001c3b0032a90003000ecb00321e000d0011b300324800180010fe0033330008000eb00032ea000d0012ec0033b6001d0055b80016ab000600514600127c00030050fc0012fc00060046f00012d80012004b6a00130d0017004abb001a5b00090046670015e2001b004f06001a890002004bdd0013d100020055000017f6000b004bc20017f400010047dd0013bb00030050ac001826000b00505900235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8822 : Good s t8822 := shift hs t8822 70403137504256 0x6d40074e50003001c0c0057d7000e000ecb00583a00190011b300585e001300532d0031a5001a005373003202001a0053660032040015004bc2003333001a0047dd0032ea00010050ac0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8823 : Good s t8823 := shift hs t8823 70403137503232 0x2410074e500020005ea0057e4001c0008120057d700040006d40057fa001b00052500583a00160005db00585e000d000ba400349f00150012b500323f000a001c530031ac000a0020730031920015001adc0031a60018000d4e0031db0005000ecd0031f90002001f7e0032900013001c0c0031f4000900115c00320200180014710032040011001c3b0032a90014000ecb00321e00020011b3003248000c0010fe0033330006000eb00032ea000b0012ec0033b6000b0055b80016ab000700532d0016fc0018004abb001a5b001b0046670015e20013004f06001a89001400537300139a001800536600139700110050070017b8000e004bdd0013d1000b0055000017f6000b004bc20017f4001c0047dd0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8824 : Good s t8824 := Bundle.recover ready fiveMask_ok wiredM84R28S4 35 (by decide) t8824 q6548 (by decide +kernel) (by decide +kernel)
lemma q8825 : Good s t8825 := Bundle.recover ready fiveMask_ok wiredM84R28S4 40 (by decide) t8825 q6557 (by decide +kernel) (by decide +kernel)
lemma q8826 : Good s t8826 := Bundle.recover ready fiveMask_ok wiredM84R28S4 45 (by decide) t8826 q6559 (by decide +kernel) (by decide +kernel)
lemma q8827 : Good s t8827 := Bundle.recover ready fiveMask_ok wiredM84R28S4 50 (by decide) t8827 q6561 (by decide +kernel) (by decide +kernel)
lemma q8828 : Good s t8828 := shift hs t8828 70403137536000 0x8120074e50003001f7e0057d7000e00115c00583a001900147100585e00130054980031a5001a005769003202001a0057620032040015005007003333001a004bdd0032ea00010055000033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8829 : Good s t8829 := Bundle.recover ready fiveMask_ok wiredM84R28S4 55 (by decide) t8829 q6565 (by decide +kernel) (by decide +kernel)
lemma q8830 : Good s t8830 := Bundle.recover ready fiveMask_ok wiredM84R28S5 0 (by decide) t8830 q6567 (by decide +kernel) (by decide +kernel)
lemma q8831 : Good s t8831 := Bundle.recover ready fiveMask_ok wiredM84R28S5 5 (by decide) t8831 q6569 (by decide +kernel) (by decide +kernel)
lemma q8832 : Good s t8832 := Bundle.recover ready fiveMask_ok wiredM84R28S5 10 (by decide) t8832 q6576 (by decide +kernel) (by decide +kernel)
lemma q8833 : Good s t8833 := Bundle.recover ready fiveMask_ok wiredM84R28S5 15 (by decide) t8833 q6578 (by decide +kernel) (by decide +kernel)
lemma q8834 : Good s t8834 := Bundle.recover ready fiveMask_ok wiredM84R28S5 20 (by decide) t8834 q6580 (by decide +kernel) (by decide +kernel)
lemma q8835 : Good s t8835 := Bundle.recover ready fiveMask_ok wiredM84R28S5 25 (by decide) t8835 q6582 (by decide +kernel) (by decide +kernel)
lemma q8836 : Good s t8836 := Bundle.recover ready fiveMask_ok wiredM84R28S5 30 (by decide) t8836 q6584 (by decide +kernel) (by decide +kernel)
lemma q8837 : Good s t8837 := Bundle.recover ready fiveMask_ok wiredM84R28S5 35 (by decide) t8837 q6586 (by decide +kernel) (by decide +kernel)
lemma q8838 : Good s t8838 := shift hs t8838 70403138519041 0x5ff0074e50003000ecd0057d7000e000d9900583a001900110b00585e0013004f630031a5001a004667003202001a004f060032040015004aeb003333001a004af50032ea00010053830033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8839 : Good s t8839 := shift hs t8839 70403138519072 0x5270074e50003000d4e0057d7000e000fb700583a0019000d9900585e0013004b360031a5001a004abb003202001a0046670032040015004f64003333001a004aeb0032ea0001004af50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8840 : Good s t8840 := shift hs t8840 70403138519040 0x23d0074e500080005ea0057d700050005d70057fa001c00052700583a00090005ff00585e001200177700323f001500173a003192000a001adc003290000f0011490031f40018000d4e003202000d000ecd003204001a0014050032a90007000e7900321e00050010390032480002000fb70033330016000d990032ea000d00110b0033b6000d0053920016ab0018004b360012d80017004f6300130d000f004abb0017b800090046670013d10013004f060017f60013004b580017f4001b00474b0013bb0013004f760018260014004f6400235e0005004aeb001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8841 : Good s t8841 := shift hs t8841 70403138519040 0x90700587b00100005ea0057d7000a0005d70057fa001800052700583a00170005ff00585e000a000d1c00349f000700177700323f00120020a30031ac001d001c530031a8000300173a00319200120018df0031cd0009001c0d0031ba00120012e00031a600180011710031a5000d0011a40031db00190013ba0031f90002001adc003290001e0011490031f4000f000d4e0032020016000ecd00320400100014050032a90003000e7900321e000d0010390032480018000fb70033330008000d990032ea000d00110b0033b6001d0053920016ab0006004b2f00127c0003004f440012fc0006004b360012d80012004f6300130d001700537b001a5b0009004fe10015e2001b005359001a8900020046670013d10002004f060017f6000b004b580017f4000100474b0013bb0003004f76001826000b004f6400235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8842 : Good s t8842 := shift hs t8842 70403138520064 0x5d70074e500030011490057d7000e000e7900583a001900103900585e00130054d00031a5001a0046f0003202001a004b6a0032040015004b58003333001a00474b0032ea0001004f760033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8843 : Good s t8843 := shift hs t8843 70403138519040 0x23d0074e500020007780057e4001c0005ea0057d700040005d70057fa001b00052700583a00160005ff00585e000d000d1c00349f001500177700323f000a0020a30031ac000a00173a00319200150012e00031a600180011a40031db00050013ba0031f90002001adc00329000130011490031f40009000d4e0032020018000ecd00320400110014050032a90014000e7900321e0002001039003248000c000fb70033330006000d990032ea000b00110b0033b6000b0053920016ab00070054d00016fc001800537b001a5b001b004fe10015e20013005359001a8900140046f000139a0018004b6a0013970011004abb0017b8000e0046670013d1000b004f060017f6000b004b580017f4001c00474b0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8844 : Good s t8844 := Bundle.recover ready fiveMask_ok wiredM84R28S5 40 (by decide) t8844 q6594 (by decide +kernel) (by decide +kernel)
lemma q8845 : Good s t8845 := Bundle.recover ready fiveMask_ok wiredM84R28S5 45 (by decide) t8845 q6596 (by decide +kernel) (by decide +kernel)
lemma q8846 : Good s t8846 := Bundle.recover ready fiveMask_ok wiredM84R28S5 50 (by decide) t8846 q6598 (by decide +kernel) (by decide +kernel)
lemma q8847 : Good s t8847 := Bundle.recover ready fiveMask_ok wiredM84R28S5 55 (by decide) t8847 q6602 (by decide +kernel) (by decide +kernel)
lemma q8848 : Good s t8848 := shift hs t8848 70403138551808 0x5ea0074e50003001adc0057d7000e000d4e00583a0019000ecd00585e0013004f5c0031a5001a005146003202001a0050fc0032040015004abb003333001a0046670032ea0001004f060033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8849 : Good s t8849 := Bundle.recover ready fiveMask_ok wiredM84R28S6 0 (by decide) t8849 q6603 (by decide +kernel) (by decide +kernel)
lemma q8850 : Good s t8850 := Bundle.recover ready fiveMask_ok wiredM84R28S6 5 (by decide) t8850 q6605 (by decide +kernel) (by decide +kernel)
lemma q8851 : Good s t8851 := Bundle.recover ready fiveMask_ok wiredM84R28S6 10 (by decide) t8851 q6607 (by decide +kernel) (by decide +kernel)
lemma q8852 : Good s t8852 := Bundle.recover ready fiveMask_ok wiredM84R28S6 15 (by decide) t8852 q6609 (by decide +kernel) (by decide +kernel)
lemma q8853 : Good s t8853 := Bundle.recover ready fiveMask_ok wiredM84R28S6 20 (by decide) t8853 p1591 (by decide +kernel) (by decide +kernel)
lemma q8854 : Good s t8854 := shift hs t8854 71468255805443 0x6960074e50003000e260057d7000e000d2b00583a001900114600585e00130042be0031a5001a004263003202001a0046c5003204001500466d003333001a0046c30032ea0001004bcd0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8855 : Good s t8855 := shift hs t8855 71468255805474 0x51b0074e50003000be10057d7000e000d1200583a0019000d2b00585e0013003e5d0031a5001a0041cf003202001a004263003204001500466e003333001a00466d0032ea00010046c30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8856 : Good s t8856 := shift hs t8856 71468255805505 0x4cb0074e50003000be40057d7000e000d0d00583a0019000d1200585e0013003dc10031a5001a0041e3003202001a0041cf003204001500469e003333001a00466e0032ea000100466d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8857 : Good s t8857 := shift hs t8857 71468255805536 0x5b30074e50003000cbb0057d7000e000ee900583a0019000d0d00585e00130041630031a5001a0045df003202001a0041e30032040015004b25003333001a00469e0032ea000100466e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8858 : Good s t8858 := shift hs t8858 71468255805504 0x19e0074e5000800045f0057d700050004590057fa001c0005b300583a00090004cb00585e0012000cc200323f0015000ca9003192000a000cee003290000f000bcb0031f40018000cbb003202000d000be4003204001a000f200032a90007000ce000321e0005000bdc0032480002000ee90033330016000d0d0032ea000d000d120033b6000d0041ad0016ab00180041630012d80017003dc100130d000f0045df0017b800090041e30013d100130041cf0017f6001300460d0017f4001b0041d50013bb00130041df0018260014004b2500235e000500469e001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8859 : Good s t8859 := shift hs t8859 71468255805504 0x4d800587b001000045f0057d7000a0004590057fa00180005b300583a00170004cb00585e000a000f0200349f0007000cc200323f0012000c1c0031ac001d000cad0031a80003000ca90031920012000e3c0031cd0009000ce30031ba0012000bc80031a60018000bbf0031a5000d000cbd0031db0019000bd30031f90002000cee003290001e000bcb0031f4000f000cbb0032020016000be40032040010000f200032a90003000ce000321e000d000bdc0032480018000ee90033330008000d0d0032ea000d000d120033b6001d0041ad0016ab000600415400127c0003003dd30012fc00060041630012d80012003dc100130d001700459b001a5b00090041a10015e2001b0041a0001a8900020041e30013d100020041cf0017f6000b00460d0017f400010041d50013bb00030041df001826000b004b2500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8860 : Good s t8860 := shift hs t8860 71468255806466 0x5260074e50003000c950057d7000e000be900583a0019000e4900585e00130042e70031a5001a003e80003202001a00431f00320400150041df003333001a00424c0032ea00010046d90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8861 : Good s t8861 := shift hs t8861 71468255806497 0x3750074e50003000b6c0057d7000e000bdc00583a0019000be900585e0013003ea40031a5001a003e1f003202001a003e8000320400150041d5003333001a0041df0032ea000100424c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8862 : Good s t8862 := shift hs t8862 71468255806528 0x4590074e50003000bcb0057d7000e000ce000583a0019000bdc00585e00130041e50031a5001a0041c3003202001a003e1f003204001500460d003333001a0041d50032ea00010041df0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8863 : Good s t8863 := shift hs t8863 71468255806496 0xf30074e500080003580057d700050004f50057fa001c00045900583a000900037500585e0012000bec00323f0015000d36003192000a000d3d003290000f000d6a0031f40018000bcb003202000d000b6c003204001a00108a0032a90007000f2000321e0005000d310032480002000ce00033330016000bdc0032ea000d000be90033b6000d003da70016ab00180041e50012d80017003ea400130d000f0041c30017b80009003e1f0013d10013003e800017f600130049640017f4001b0045550013bb00130042ff001826001400460d00235e00050041d5001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
