module
public import FirstSliceBulk019M00039
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
noncomputable def rawCell5477 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 5466)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4655 : ℕ := Short.expand stream stride rawCell5477
noncomputable def rawCell5478 : ℕ := by
  run_tac
    let w := short (thin 10 0x200a51bbf94e9d52b24bc84dee35d31beba7ffd6b0ffaea1bb50d5dea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4656 : ℕ := Short.expand stream stride rawCell5478
noncomputable def rawCell5479 : ℕ := by
  run_tac
    let w := short (thin 10 0x254a51b8a94e3134333aa54d99f5d3f46ba637d6a03cd6a1ff50c376a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4657 : ℕ := Short.expand stream stride rawCell5479
noncomputable def rawCell5480 : ℕ := by
  run_tac
    let w := short (thin 10 0x1dd651cdc94e9182b311c54e76b5d34deba6bfd6b08bae9aaf50c386a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4658 : ℕ := Short.expand stream stride rawCell5480
noncomputable def rawCell5481 : ℕ := by
  run_tac
    let w := short (thin 10 0x1baa519ada0e7152b2efe54db035d4396ba890d6afd1ae98df50bffea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4659 : ℕ := Short.expand stream stride rawCell5481
noncomputable def rawCell5482 : ℕ := by
  run_tac
    let w := short (thin 10 0x275e51bd994e9572b34c454ea235d318eba66fd6b023ae99e750c9a6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4660 : ℕ := Short.expand stream stride rawCell5482
noncomputable def rawCell5483 : ℕ := by
  run_tac
    let w := short (thin 10 0x11b001d3480ea780320412ce6f10d35121a9c142b43886a8ad008e2ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4661 : ℕ := Short.expand stream stride rawCell5483
noncomputable def rawCell5484 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1343)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4662 : ℕ := Short.expand stream stride rawCell5484
noncomputable def rawCell5485 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1344)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4663 : ℕ := Short.expand stream stride rawCell5485
noncomputable def rawCell5486 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 838)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4664 : ℕ := Short.expand stream stride rawCell5486
noncomputable def rawCell5487 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 835)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4665 : ℕ := Short.expand stream stride rawCell5487
noncomputable def rawCell5488 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 723)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4666 : ℕ := Short.expand stream stride rawCell5488
noncomputable def rawCell5489 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 712)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4667 : ℕ := Short.expand stream stride rawCell5489
noncomputable def rawCell5490 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 590)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4668 : ℕ := Short.expand stream stride rawCell5490
noncomputable def rawCell5491 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 591)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4669 : ℕ := Short.expand stream stride rawCell5491
noncomputable def rawCell5492 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 443)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4670 : ℕ := Short.expand stream stride rawCell5492
noncomputable def rawCell5493 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 445)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4671 : ℕ := Short.expand stream stride rawCell5493
noncomputable def rawCell5494 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 322)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4672 : ℕ := Short.expand stream stride rawCell5494
noncomputable def rawCell5495 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 332)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4673 : ℕ := Short.expand stream stride rawCell5495
noncomputable def rawCell5496 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 593)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4674 : ℕ := Short.expand stream stride rawCell5496
noncomputable def rawCell5497 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 714)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4675 : ℕ := Short.expand stream stride rawCell5497
noncomputable def rawCell5498 : ℕ := by
  run_tac
    let w := short (thin 10 0xe0401cb780e98e0334f604c9e90d1b121a6d442ae78869db900d5b201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4676 : ℕ := Short.expand stream stride rawCell5498
noncomputable def rawCell5499 : ℕ := by
  run_tac
    let w := short (thin 10 0xdac01ca880ea7c03330c04c8cd0d36ba1a35c42b4b2869d2500b98201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4677 : ℕ := Short.expand stream stride rawCell5499
noncomputable def rawCell5500 : ℕ := by
  run_tac
    let w := short (thin 40 0x28802031c0289540c1308171b90147a201d72c0942101d87600736a04a61404c4f012663030fb0035f800cb6580282f03d07e03e0600b36d0109a700731403621c0c4ab80883401b094075f64a34159433f828c51884a554ab919a099062b720050a678a14d594b6de40270680cdfd05b62a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4678 : ℕ := Short.expand stream stride rawCell5500
noncomputable def rawCell5501 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 725)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4679 : ℕ := Short.expand stream stride rawCell5501
noncomputable def rawCell5502 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 726)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4680 : ℕ := Short.expand stream stride rawCell5502
noncomputable def rawCell5503 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 727)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4681 : ℕ := Short.expand stream stride rawCell5503
noncomputable def rawCell5504 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 728)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4682 : ℕ := Short.expand stream stride rawCell5504
noncomputable def rawCell5505 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 729)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4683 : ℕ := Short.expand stream stride rawCell5505
noncomputable def rawCell5506 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 730)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4684 : ℕ := Short.expand stream stride rawCell5506
noncomputable def rawCell5507 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 731)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4685 : ℕ := Short.expand stream stride rawCell5507
noncomputable def rawCell5508 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 732)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4686 : ℕ := Short.expand stream stride rawCell5508
noncomputable def rawCell5509 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 733)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4687 : ℕ := Short.expand stream stride rawCell5509
noncomputable def rawCell5510 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 734)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4688 : ℕ := Short.expand stream stride rawCell5510
noncomputable def rawCell5511 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 735)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4689 : ℕ := Short.expand stream stride rawCell5511
noncomputable def rawCell5512 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 736)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4690 : ℕ := Short.expand stream stride rawCell5512
noncomputable def rawCell5513 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 737)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4691 : ℕ := Short.expand stream stride rawCell5513
noncomputable def rawCell5514 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1233)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4692 : ℕ := Short.expand stream stride rawCell5514
noncomputable def rawCell5515 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1236)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4693 : ℕ := Short.expand stream stride rawCell5515
noncomputable def rawCell5516 : ℕ := by
  run_tac
    let w := short (thin 10 0xf6801ce000e9cf03353604d6a10d31921a92442b30086a541008a46a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4694 : ℕ := Short.expand stream stride rawCell5516
noncomputable def rawCell5517 : ℕ := by
  run_tac
    let w := short (thin 10 0xa4001c4a80e9a403339e04c86d0d32f21a63242b38086a60100ca8201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4695 : ℕ := Short.expand stream stride rawCell5517
noncomputable def rawCell5518 : ℕ := by
  run_tac
    let w := short (thin 10 0xdf801cc800ea7e03334804d57d0d484a1a65e42a23faea70100cc0201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4696 : ℕ := Short.expand stream stride rawCell5518
noncomputable def rawCell5519 : ℕ := by
  run_tac
    let w := short (thin 40 0x45b0204ea028a200c1bf017290014bb001e1580955401da940075320480be54d5e0128460310840365c40cc3480298b03d0ec03e6400b44a8109b500730a0362780c53f0089a401b39e0754f10328d20320740cabe84886d0bc49a095d7436b9a8099790131920b93b402c7080d8a90588fea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4697 : ℕ := Short.expand stream stride rawCell5519
noncomputable def rawCell5520 : ℕ := by
  run_tac
    let w := short (thin 10 0xa2001c3b00e98503313c04d6710d2e5a1a27d42b2768698e100b15201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4698 : ℕ := Short.expand stream stride rawCell5520
noncomputable def rawCell5521 : ℕ := by
  run_tac
    let w := short (thin 28 0x1d20105a4014f800e1440092ef024e240541f25553880fa740310ec03658c0d0124a79b500b4d400a6140b44f00d9bd01aaba8616710bb15a0f5cb4124fa84d85909cc7a1b6d242731c8524ed02b1c201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4699 : ℕ := Short.expand stream stride rawCell5521
noncomputable def rawCell5522 : ℕ := by
  run_tac
    let w := short (thin 40 0x6520205a4028f800c1440172ef0149c801dc4809020cbd0409460f92caa640481fcb29170314680361080cc51002a7103d4e803e1d80b4b181002494736a0369a80c4c280889e01b37a075575030c7a0319540cb388498ad0baafa0921b436b508089f50130b20b98f402da480e63905c9da01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4700 : ℕ := Short.expand stream stride rawCell5522
noncomputable def rawCell5523 : ℕ := by
  run_tac
    let w := short (thin 10 0xf8001d3a00e9b50334d404e5d10d343a1a68a42b31e869b4900cc7201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4701 : ℕ := Short.expand stream stride rawCell5523
noncomputable def rawCell5524 : ℕ := by
  run_tac
    let w := short (thin 35 0x3a4008b340e1690043e0036510058bbc06a720157120140832a81f25ac8b81884200b14400a9c409d3a0098760312c60440925a4da802a6a01930a01a27805cde80b55d40f2e886157d0d90da135a8428d0e861a2908ae5a0e27d416c2c82e63d0e369201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4702 : ℕ := Short.expand stream stride rawCell5524
noncomputable def rawCell5525 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1264)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4703 : ℕ := Short.expand stream stride rawCell5525
noncomputable def rawCell5526 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1260)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4704 : ℕ := Short.expand stream stride rawCell5526
noncomputable def rawCell5527 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1265)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4705 : ℕ := Short.expand stream stride rawCell5527
noncomputable def rawCell5528 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1268)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4706 : ℕ := Short.expand stream stride rawCell5528
noncomputable def rawCell5529 : ℕ := by
  run_tac
    let w := short (thin 10 0xb5001d1e80e89503338004c6550d30c21a92142acbc8698c900c92201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4707 : ℕ := Short.expand stream stride rawCell5529
noncomputable def rawCell5530 : ℕ := by
  run_tac
    let w := short (thin 10 0x9d401cc580e99003312a04c63d0d44f21a61842b21286997900b19201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4708 : ℕ := Short.expand stream stride rawCell5530
noncomputable def rawCell5531 : ℕ := by
  run_tac
    let w := short (thin 28 0x1ca0107cc014b480e13a8092d4024e26054102550134afa710313160368f40d53a00787600b2c600a6400b44a80d9c001b12286063d0b8caa0f89e412c3084e48509ae5a1b27d426c2c85242502b2f201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4709 : ℕ := Short.expand stream stride rawCell5531
noncomputable def rawCell5532 : ℕ := by
  run_tac
    let w := short (thin 40 0x61d0207cc028b480c13a8172d401494a01dc4c0901dcbd08b9460812caa500481ecb2a3f03122e0361180cc4600202697d4e203e62c0b51e810a740070ec03658c0c4c800889501b380076245032f5a035c740c31e8486550ba8d209207436aea80986101490a0b5cb4024fa80d85905c84a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4710 : ℕ := Short.expand stream stride rawCell5532
noncomputable def rawCell5533 : ℕ := by
  run_tac
    let w := short (thin 10 0xb4801d3880e8760332c604d9310d33ea1a6a542ab968689f500b0b201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4711 : ℕ := Short.expand stream stride rawCell5533
noncomputable def rawCell5534 : ℕ := by
  run_tac
    let w := short (thin 35 0x394008ad00e1f30042d20364ea058b5006a528157130140772a81025ad1f81884600b11800809a59d3880998b03147a0469d00a43b00296301932001a25405ce000b89140ec988614690d903a13575428cfa861a9508c4f20e61841724282d72d0e13ea01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4712 : ℕ := Short.expand stream stride rawCell5534
noncomputable def rawCell5535 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1278)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4713 : ℕ := Short.expand stream stride rawCell5535
noncomputable def rawCell5536 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1279)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4714 : ℕ := Short.expand stream stride rawCell5536
noncomputable def rawCell5537 : ℕ := by
  run_tac
    let w := short (thin 10 0xf98018134ae98b03347a04d9b90d4d0a1a99442b13c86986100c90a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4715 : ℕ := Short.expand stream stride rawCell5537
noncomputable def rawCell5538 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1327)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4716 : ℕ := Short.expand stream stride rawCell5538
noncomputable def rawCell5539 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1329)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4717 : ℕ := Short.expand stream stride rawCell5539
noncomputable def rawCell5540 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1353)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4718 : ℕ := Short.expand stream stride rawCell5540
noncomputable def rawCell5541 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1330)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4719 : ℕ := Short.expand stream stride rawCell5541
noncomputable def rawCell5542 : ℕ := by
  run_tac
    let w := short (thin 10 0xb0801c4600e86903335a04d6450d103a1a57542abae86973500c5fa01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4720 : ℕ := Short.expand stream stride rawCell5542
noncomputable def rawCell5543 : ℕ := by
  run_tac
    let w := short (thin 10 0x9c001c2300e9710330d204d5590d28d21a20742b12686975d00ae6a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4721 : ℕ := Short.expand stream stride rawCell5543
noncomputable def rawCell5544 : ℕ := by
  run_tac
    let w := short (thin 28 0x1c6010568014b340e1380092c2024dec0541065551f80f91703108c0362300d51a00784200b14400a5c40b43480d9ad01b0b88615590bac8a0f51a41240e84d5d509aafa1b21b426b5085224d02aeba01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4722 : ℕ := Short.expand stream stride rawCell5544
noncomputable def rawCell5545 : ℕ := by
  run_tac
    let w := short (thin 40 0x620020568028b340c1380172c20149ae01dbd809040cbd03b9460832caaa0048194b299a03145c0366480cd21802a3f03d22e03e1180b446010a340070840362880c4b880886901b35a0761710329e20354f40caac8496450bc6aa096014370da80881d012baa0b55f40243680d6a105c49a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4723 : ℕ := Short.expand stream stride rawCell5545
noncomputable def rawCell5546 : ℕ := by
  run_tac
    let w := short (thin 10 0xb3401c8b80e84203314404e3a50d0c7a1a19542aabe86886d00ad4201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4724 : ℕ := Short.expand stream stride rawCell5546
noncomputable def rawCell5547 : ℕ := by
  run_tac
    let w := short (thin 35 0x38c0091540e15a0042cd0364e0058b0806a6b8156f60141032a81065accd01899200b48600a8fc09c8b8098460311180468d00a4210028a20192e201a1a405cd680b85c40f1d28623550db00a1386d42831e86065508a8d20e207416aea82d57d0e10da01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4725 : ℕ := Short.expand stream stride rawCell5547
noncomputable def rawCell5548 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1360)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4726 : ℕ := Short.expand stream stride rawCell5548
noncomputable def rawCell5549 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1367)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4727 : ℕ := Short.expand stream stride rawCell5549
noncomputable def rawCell5550 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1372)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4728 : ℕ := Short.expand stream stride rawCell5550
noncomputable def rawCell5551 : ℕ := by
  run_tac
    let w := short (thin 10 0xad001d1f80e84603311804d5750d2f5a1a5c742aa3486881d00abaa01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4729 : ℕ := Short.expand stream stride rawCell5551
noncomputable def rawCell5552 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1378)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4730 : ℕ := Short.expand stream stride rawCell5552
noncomputable def rawCell5553 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1380)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4731 : ℕ := Short.expand stream stride rawCell5553
noncomputable def rawCell5554 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1383)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4732 : ℕ := Short.expand stream stride rawCell5554
noncomputable def rawCell5555 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1394)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4733 : ℕ := Short.expand stream stride rawCell5555
noncomputable def rawCell5556 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1399)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4734 : ℕ := Short.expand stream stride rawCell5556
noncomputable def rawCell5557 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1404)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4735 : ℕ := Short.expand stream stride rawCell5557
noncomputable def rawCell5558 : ℕ := by
  run_tac
    let w := short (thin 10 0x115401ccd00e99203348604e2ad0d29e21a54f42b1aa86980500c36a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4736 : ℕ := Short.expand stream stride rawCell5558
noncomputable def rawCell5559 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1410)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4737 : ℕ := Short.expand stream stride rawCell5559
noncomputable def rawCell5560 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1412)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4738 : ℕ := Short.expand stream stride rawCell5560
noncomputable def rawCell5561 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1415)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4739 : ℕ := Short.expand stream stride rawCell5561
noncomputable def rawCell5562 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1418)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4740 : ℕ := Short.expand stream stride rawCell5562
noncomputable def rawCell5563 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1421)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4741 : ℕ := Short.expand stream stride rawCell5563
noncomputable def rawCell5564 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1423)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4742 : ℕ := Short.expand stream stride rawCell5564
noncomputable def rawCell5565 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1426)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4743 : ℕ := Short.expand stream stride rawCell5565
noncomputable def rawCell5566 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1439)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4744 : ℕ := Short.expand stream stride rawCell5566
noncomputable def rawCell5567 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1443)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4745 : ℕ := Short.expand stream stride rawCell5567
noncomputable def rawCell5568 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1801)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4746 : ℕ := Short.expand stream stride rawCell5568
noncomputable def rawCell5569 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1814)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4747 : ℕ := Short.expand stream stride rawCell5569
noncomputable def rawCell5570 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1811)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4748 : ℕ := Short.expand stream stride rawCell5570
noncomputable def rawCell5571 : ℕ := by
  run_tac
    let w := short (thin 10 0x19380181ecaeabc0320fd2ce60d0d487a1a126d6a299ae84f7509a06a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4749 : ℕ := Short.expand stream stride rawCell5571
noncomputable def rawCell5572 : ℕ := by
  run_tac
    let w := short (thin 10 0x116c01d4a00e02f97357804e6ad0d08e6ba90f42a691ae85335089eea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4750 : ℕ := Short.expand stream stride rawCell5572
noncomputable def rawCell5573 : ℕ := by
  run_tac
    let w := short (thin 28 0x497010c3a0159480e22d80964e02541005439e55045caf0409715280340f65d03e4a7a9900a07f2880be5b55e00d07e95a45dae26ad0bcc1a0f11cd5321e84c49b598986bb9a6426223ad0d23528a66a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4751 : ℕ := Short.expand stream stride rawCell5573
noncomputable def rawCell5574 : ℕ := by
  run_tac
    let w := short (thin 40 0x385960c3a0299480c22d81764e01510201e8200907b4bd1419461cf2c82fa548a4cb203b9700832b6aa00c8194a208b97c0812bea500b01ecb007c9475320340fe5c017ca8abc01a0fd2f48bb5348ba0393140d35684a60d0b8666a99864361b3a8a43d010936ab130d4334c80c447559a46a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4752 : ℕ := Short.expand stream stride rawCell5574
noncomputable def rawCell5575 : ℕ := by
  run_tac
    let w := short (thin 10 0x1948018204aea9903207f2cc63f5d4b3a1aa3e42a261aea69900888ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4753 : ℕ := Short.expand stream stride rawCell5575
noncomputable def rawCell5576 : ℕ := by
  run_tac
    let w := short (thin 35 0x92e0098800e30e8046520368b605993806c40815a080141ed2a839e5a81dcb8aa800a06528822e598204a9a9403007b2c41f25a54c80203f95805f29aaf00583f4ab22ed4e31fae03335dcc32130d9d692ce8628f90888e6ae90f41624daac4c35e4d3201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4754 : ℕ := Short.expand stream stride rawCell5576
noncomputable def rawCell5577 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1824)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4755 : ℕ := Short.expand stream stride rawCell5577
noncomputable def rawCell5578 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1827)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4756 : ℕ := Short.expand stream stride rawCell5578
noncomputable def rawCell5579 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1830)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4757 : ℕ := Short.expand stream stride rawCell5579
noncomputable def rawCell5580 : ℕ := by
  run_tac
    let w := short (thin 10 0x187401845caea9403207b2ce8f10d0a16ba1f0d6a239aea43d008936a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4758 : ℕ := Short.expand stream stride rawCell5580
noncomputable def rawCell5581 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1834)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4759 : ℕ := Short.expand stream stride rawCell5581
noncomputable def rawCell5582 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1838)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4760 : ℕ := Short.expand stream stride rawCell5582
noncomputable def rawCell5583 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1906)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4761 : ℕ := Short.expand stream stride rawCell5583
noncomputable def rawCell5584 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2063)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4762 : ℕ := Short.expand stream stride rawCell5584
noncomputable def rawCell5585 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2067)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4763 : ℕ := Short.expand stream stride rawCell5585
noncomputable def rawCell5586 : ℕ := by
  run_tac
    let w := short (thin 10 0x18800181dcaeaa80320652cc6375d48ba1a93142a199aea6190086cea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4764 : ℕ := Short.expand stream stride rawCell5586
noncomputable def rawCell5587 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2090)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4765 : ℕ := Short.expand stream stride rawCell5587
noncomputable def rawCell5588 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2094)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4766 : ℕ := Short.expand stream stride rawCell5588
noncomputable def rawCell5589 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1065)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4767 : ℕ := Short.expand stream stride rawCell5589
noncomputable def rawCell5590 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1066)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4768 : ℕ := Short.expand stream stride rawCell5590
noncomputable def rawCell5591 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1072)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4769 : ℕ := Short.expand stream stride rawCell5591
noncomputable def rawCell5592 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1075)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4770 : ℕ := Short.expand stream stride rawCell5592
noncomputable def rawCell5593 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1067)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4771 : ℕ := Short.expand stream stride rawCell5593
noncomputable def rawCell5594 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1068)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4772 : ℕ := Short.expand stream stride rawCell5594
noncomputable def rawCell5595 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1076)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4773 : ℕ := Short.expand stream stride rawCell5595
noncomputable def rawCell5596 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1077)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4774 : ℕ := Short.expand stream stride rawCell5596
noncomputable def rawCell5597 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1080)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4775 : ℕ := Short.expand stream stride rawCell5597
noncomputable def rawCell5598 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1081)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4776 : ℕ := Short.expand stream stride rawCell5598
noncomputable def rawCell5599 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1084)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4777 : ℕ := Short.expand stream stride rawCell5599
noncomputable def rawCell5600 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1085)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4778 : ℕ := Short.expand stream stride rawCell5600
noncomputable def rawCell5601 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1088)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4779 : ℕ := Short.expand stream stride rawCell5601
noncomputable def rawCell5602 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1091)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4780 : ℕ := Short.expand stream stride rawCell5602
noncomputable def rawCell5603 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1092)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4781 : ℕ := Short.expand stream stride rawCell5603
noncomputable def rawCell5604 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1093)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4782 : ℕ := Short.expand stream stride rawCell5604
noncomputable def rawCell5605 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1094)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4783 : ℕ := Short.expand stream stride rawCell5605
noncomputable def rawCell5606 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1095)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4784 : ℕ := Short.expand stream stride rawCell5606
noncomputable def rawCell5607 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1096)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4785 : ℕ := Short.expand stream stride rawCell5607
noncomputable def rawCell5608 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1099)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4786 : ℕ := Short.expand stream stride rawCell5608
noncomputable def rawCell5609 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1100)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4787 : ℕ := Short.expand stream stride rawCell5609
noncomputable def rawCell5610 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1535)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4788 : ℕ := Short.expand stream stride rawCell5610
noncomputable def rawCell5611 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1104)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4789 : ℕ := Short.expand stream stride rawCell5611
noncomputable def rawCell5612 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1105)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4790 : ℕ := Short.expand stream stride rawCell5612
noncomputable def rawCell5613 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1546)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4791 : ℕ := Short.expand stream stride rawCell5613
noncomputable def rawCell5614 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1549)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4792 : ℕ := Short.expand stream stride rawCell5614
noncomputable def rawCell5615 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x9834dc0da7c9aa0e97713bd63cd999611e6e278bbeda85e8137f81c0000000000000000000000000,13), (0x691914029178c066c94f2565d3f49b253af3cee03a57dd608def078db19265f62d2174d15125f4ac,14), (0x422c4f2e331ceed1f185da87776872f6c657e099d12c063f92e42e0580090540004c00002e000000,15), (0x5c000640002400003c0b83a000017474cb73d1e0e320801a2ba66044d92d6cc72beb1f538ff5040,16), (0x83122db5549e154521074b3d51fa33f674aec861f0f2b7004ee2a58280008b800002800000000060,17), (0x7800b000a0000004a0004a7be1000001987ddfe7e8443bf72d682ebd1667e5a723a9421dfcb3c36,18), (0x50004800006000000000000000000000000000000c00a8008001e002af5000c3001c0,19), (0x1c00780000000000001801dc4964a2d487005938b8bcb2b7c87154456c5e85df262c86160,20), (0x1800002c00001c00000a00165844000c000000005000000a00000001800000000000000000d0000,21), (0x54884740d0d4fd185b039a5c29d96351016048000684000200000b2001800000d0034004c0000000,22), (0x5f91df3612ba63adf8dd5807733cf3a03d2ef5a4d3000b99eaec38c9cd6174175d927835b4e3edc,23), (0x41e001a0002072af8028000280002a8000000801800e0267b72f10a016,24), (0x6ec8a11a0b595f53714ede0534ecc32800d000000000008019003c910dd504000d03800001802400,25), (0x59252887341e7c040e29400fce57003b007ebaf2ebbbd1815aea34af6328db9fca75067501a40121,26), (0xb2a90756e4e4cc7d3f929c7b9941a57db3a6607e537da8ceb42eabd5d8544a4b0e964a99acaf3293,27), (0x8828bd537babf8e585e4003510001600080028000000000124002e00277b0012570014c8a86aaed0,28), (0x92b49f56978502900314f581bc14fd369b47167aee071c2a6d8e15b26973075f511066648f082daa,29), (0x64ee91698984f2f3144cbd2f6cf9a8e91c1b60751b329848c0f1f970917bb591cf317a7f043919cb,30), (0xb29a5be1333a703458b09bbc0c0fa8bcea3ebd7225baf9b4f5b82e16dad16302f0b4966d643c34b6,31), (0xc800403c000821216754003cc0000020e5d7840b985a442dcc6cc8001f00041674384ea0a944acd7,32), (0x3a0b801b000000000c0021bf75c0e8000600e000c000101e00040b800a000000030c000c005800,33), (0xc00d036007800000480000004400d8000c820000007014007000078020014006800c580005835c,34), (0x5b4000800000000a80033779d003c0001204000307400b90010000000000c800005014002a028004,35), (0x6cb95961550024a8ceb3ab8c090048218e0a82c0,36), (0x845c14c93f1bcebe6847bf60c028080000000000008c0000b0ba293000000000002000010f29c17,37), (0x9e5a959e8804006000150681903f0b006527a164902a193d19f21e6e87109fab4901a61e33a0b4cc,38), (0x2dcb4df0b18a18cf18c4417e39c6300201ee11c295340278cd8000000000ed338c2c208020,39), (0xdf759dcf7c549d79799982c78e8c028cc70c27147f32614937bfaa829df4f424d356b12c894b0000,40), (0x517632bc5b95022476191eeadcba8a2e5e7787c20e4e9bb5a561edec8928b9f622226d0c9d40f285,41), (0x1fc7000000018455e92eb98b022a91e575e60b0027b1f13b471a6c1d430757d038260c0ba,42), (0x4236abac3903735868e7ed5c3e0f2d436dd4de55000000000000000003400000000000000017a080,43), (0xbefb58e6e4377185312cacf45e0000228aec791c616cc06319b81e1b1a03a9d37b87d550138ceccd,44), (0x8b67c7bf853bae740c46aeb31d107ea2d78d41a1a4bdd11a12ea4e50e1a842ad13ad362a7745def2,45), (0x8c3899cd5e1e00f5c5d68920846309d97dde916251044ec2a6ed10e6edb1826eb66b6869525bccd6,46), (0x4f49e33081ad68a5f24bc3fbb3b3492533c5366fd153b332cf13625ecdf0824c5e97462bcb02bd06,47), (0x480d05c1c014080667edea041de4323739d94cc891e2448dc6cf8c85353649b77ebb71d8a499b6a,48), (0x81ae6a41878e0004006800b0100016150c5800a0000a82d79162000240002007a8000000200c10,49), (0x8231b5895b5d1bdf78b0f01ec06c11506e0780b0001292b6b16a00b380a0a4b04074184000705560,50), (0xe717542413040c0b86428f1a87e738365d5f7679d691b95fdce24219159101ab47f604315a50ceec,51), (0x153b62981e174a84997309920b257d58dbbbab11178f075ecc2ccd3cef68bfb7a307da82e1d74b6e,52), (0x2be72d0166deb54a0ac23ead31c1cda22432d3260f44fdeb438b61c2291b1a55a32209db908281a9,53), (0xf05ecf7954603144631ae32b92568b7385008e9854bacca9a7a2c61079dce80483da150a340343ab,54), (0x9f1949bfa8cc06a8aaf673266db2060478a8286dd0af150aa75be280403a4d59bd0c3d58fa2a5f22,55), (0x1eb6af497c514756fa50e98ca5e0cd3b7e236e,56), (0x2cd73302e053e4000000000000000000000000000000000000000000000000000000000000000000,57), (0x700000000000000002c0000000000010000c8000000000000e9b00000ea0a1a3c,58), (0x48000000000000000000000000000000000000000000000000000000000000000000000000,59), (0x3a1acead2d6ca566e800019751c3bc0f095400c000f001e00440010000,60), (0xb00000001200000000000000002801200200002de0000200100038001000000000002e000000,61), (0x800001801400000d001a0024d0741901c1804c05000004000000000b800d00000000190000000000,62), (0x50a09f490715c503c80d832070220984af18817003a02bbb568012002208a8000036000004000a1,63), (0xdf66990f73b447d64615000000000000320000000000003cc000260000000201e000000000002c18,64), (0xf0000f02c0000000000000035040000008000000001e008280b03a0000098d40000000155fa0e8d8,65), (0x140000280200100180f010e08b04e25a5a0000005046273a3a280a2bc90981f7095c0c03c0f0400,66), (0x68000003c00000e00400a012000000c800001c1000008018000000300000181400000500b8000000,67), (0xe769c75b31c82be0580a66080203b600000001a0014a18a850d86d180330dbc9b7bc200000000100,68), (0x5c0007980b000020149041a0901c500c0c054000000000000002a0000100280e000000000007800,69), (0xc04a070040783c032c1e03c0018380b01300241306810d80a0f000b0680e02c0f0600984f0018000,70), (0x181101aed7401b00280581355001b003004d8000700502c0f06afca23801037028000581b0f3a3d,71), (0xaa9a000c0305406181600600f004000280e0180c05400059001034f0710036e1188c83182a705413,72), (0x1808052c072a20a82f903c0094b371c120b37cdb80f8a761a2b900880208c81904c0dc80005fade,73), (0x283c0a020500060010010425d8d9c0c94e249000a82204b80d000a04ec00b80c078000a200600018,74), (0x989cb002ca5bd001bd18bd9993810088840b83a0700cd0000406c1d07814002c0a00000380600c0d,75), (0x26b003c000200e7000d83190240077000a02404818700364001a07e4000001d0480f003339030e,76), (0xbfb9400000301c0700030500f283410540ab000005815009c0f00010280c0000000180002be00400,77), (0x40000101a0e0260e00000110b800162d8c622aa9c772cb926a467a00601a024006800e98340e0180,78), (0x8e6c0a013a023620601d0000d0201e05872e9f0800320128c00500d0241000e20103000000a048f1,79), (0x39400381470401005013075d4d9bc00040c28afd0000080192ab860a010701c7bb4140001aee68ea,80), (0x482c0d58e04c12fb5800e830d02005bf41001007e5f37e80000300a0345e124800740a050c08ab8c,81), (0x2001400f2b9e3a01914388000d8140a01c0d80a0d2588b6800601c0d832018320b2f85acc00981c0,82), (0x2816062cb151a00080207809058000780ed09098a000065c002c00c01402680c5011b7692ab88d3,83), (0x682405e800280803891c60400e03a0883003d00903416d90941b00005019110440829ef196500f80,84), (0x52e497d8275c45be46e97bc7143cb59c92700011bd52ed001205006048010700d3cf868840000220,85), (0x9f12b65528a9fdb448a9d0e5e5d8fdf785647321d59d3e872336422629e942e8eaabb4535c652741,86), (0x14aaa412bc5e32e547b62294686af3f886484e6e1bc5c6894332fb55989,87)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v822 : ℕ := Short.expand stream stride rawCell5615
noncomputable def rawCell5616 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 5466)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4793 : ℕ := Short.expand stream stride rawCell5616
noncomputable def rawCell5617 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x864f176b8cda2722e2eb03d0c53828a37dcac6f7b3c799c40c2e00b0000000000000000000000000,13), (0x95124f02e6d1a0530f0f8c8a94ea0620a7db69c94e70d489c20f959293a4b7481c5249ef69598554,14), (0xe90dad42e04f9c432032cec6f28b0ee6bd3b3a8351e751bcc7f6c0d800904400014000018000000,15), (0x20000500002c0000380300e00001d76a4c38006673baee81ae6e87248f807a0828ede2c6e5e08f7,16), (0x43a63c80e2a6bc325872c4ce71bf80366faa249adc86e21311558b890000c34000018000000000c0,17), (0xc00580100016005de006c343a000003cc3e269bcd092032dab2d3026e5012ec75ce671dcfdbb8a,18), (0x3c0048000058000000000000000000000000000010004001d001600673a002f600380,19), (0x3800440000000000003000f0679638b8d2ac2e2c8508788a930282ea38e33daf3e6bc6200,20), (0x4000003c0000010000000012731a0010000000005000002a0000000100000000000000000080000,21), (0x2a39ea536cf57d930e4b8a34c3f8cd288140700002d2000140001b7000200001b000400680000000,22), (0x502064d5290e6ff4a7b7e5ede74f4a6dc21dde8e8569682d5941430830ab79b7052209d0b02bdd6,23), (0x4c19003a0001a8187c058000400001c4000001403000c80a640529b1406,24), (0x2ac65a3603585fe6c739cb97df0e24400110000000000b00080028f33f8f06800300c00000302800,25), (0x498380ea90edd2090d2e3673a09e402ec0259c0ca19a55a8191ea1b11ca29ce390145edc4a5e89a3,26), (0x7e718d6c42b24daee293b3c2972aae19c65467c51218f2d96d5baf846fc210c71f52d10d4581440c,27), (0x381165c5e3952a5625ec00157000020008005400000000008b003800704c00047d000112b05dbd29,28), (0xe44361b34b58b5900075bcda4ceb141730943957a136bc2b9d54bce63b9852689ea8fad8621f0a2d,29), (0xce8b331cc6dd5d047752b43d248cd48591a0b0dd2880a006ac30f910155217b659d1b8a152bbc42,30), (0x8311217c11ac3122fdbb58cf7f2ef3647ac90ecd64f22fa7b780722bb8b090407534e9f96a8a145,31), (0xd001301c00d8349597c60039b0000038b53894b8586bca31506fac001040065c33c336f26567e3b8,32), (0x320a801d00000000160014e80c8040000b82400680007415003c05000e00000000660030006000,33), (0x6c0080040038000005100005004005000010240000040540020000880a0054005001188000400d0,34), (0xc70007000000000c001b9413940380000807801b01800de8090000010000b00000380900120c8003,35), (0xb8f0ad992900379c16f1215a0603d689fc008260,36), (0x64813b0a0f668ae428bf2fa04028000000000000024d00010de9eff00000000000040003724101d,37), (0x45daf24051028150001705e156a96e3755d618eaa29ec6617d0800c7dfcf0aa26d7942146723f2d9,38), (0x254e3d099c12f3f2cfe44dd6d294504b1895dccaabb48d804cb597dd8008d55e1030ab82c0,39), (0xa5b05bd1e11567cac70f1b48c35507691a6523b11f6420ae21c3c86d15da50dd3c621eb6c0550000,40), (0x5a01c49c91c2fd3bacc8d25302c2eef37838b39872b0433156e67d34a844c9c6280b0066e8d062a,41), (0x3dd08000000025266832c9aabb542f029ba3806574644d0cc432e636d6dc171d5ca643f43,42), (0x549aec6dd0c36b012d90d9a89f60d637504e5ec70000000000000000038000000000000000bbf38e,43), (0xcc65b21d6f637237b7d17688e700003de25cac36a5208a86e28b474b21534a9d675cc150e5ed8093,44), (0x47018018bd5d222723a5e9c7b68916f36e80d8b773b4049cd091f5e0f90ca8d294d5c3937cff5c95,45), (0xb7b981ae49212a39fbb3c69dc92403ace756a9e48efd7c41e1ac9f556ee99cb89f6b38c8849be422,46), (0x72e97d3d288c8bb3774facc5b1a57d0049551f6a145983c7db8e98e3e93761e73375be074f6461ec,47), (0x7409078160201d048e2dcf033d707389af7d637aa1b49be0843e907cbb6b11d2239bc0f50c8e2c4,48), (0x2c1b6418ef4d60054008001107800033d384400f0000d015b8e0200014000280bdc000100606010,49), (0xa86500dfab5a51cea3a7603b507409bd680d000800004aa1f13381ea01a0d576a01409b000907960,50), (0x6fa8f80fb38f60b75a730057679b500c41ca5303b83dbcf14078f7d742cde265c2524fd6c888f911,51), (0x6b3a2cd073edcc5f3132568d7801db60435daf2c22fd153c1941ac9d6a5a3659cdbc586ef02e5436,52), (0xa8401e68e195d16d3aee4c70ca8606d15d70aeea5d323a8d15705466fb8a71f3ebdb422af76878b9,53), (0x24d6243d93e441448837947a4367bc88799ee7174a2221a4971eb1409d493d56420063ed57a69f79,54), (0x8d60b31879f0ee850cd735113f7b0bda3cab6b1de27478b90299df13533a4a9baae67508e2151217,55), (0x182e0a2b03b6e6790bce929914e89a3b39622e,56), (0x6f2ef7f860f576000000000000000000000000000000000000000000000000000000000000000000,57), (0xc0000000000000000000000000000080000e00000000000005b2c000172eb91ac,58), (0x54000000000000000000000000000000000000000000000000000000000000000000000000,59), (0xba32c424e0a8be0ca000090da8ccf2b0e6c005001a002a00180070009,60), (0x120000000340000000000000000e8004001c00016100010002800200018000000000004000000,61), (0xb8000d000e00000a800d000a80300002c09060150000020000000009800800000000180000000000,62), (0x2ae0ae756bd2c706ee000340082809bfd521402000e0cceb718008002c0e7800000000000400333,63), (0xd89a73bb07ac0996b8f0000000000000360000000000005c80000c00000001408000000000004008,64), (0xd8000883000000000000000b7034000030000000000e0802007012000005a7000000002a02fb9f86,65), (0x1a0600190300105cc04f13e1d5b30000006427e2649d100e464a38838aec6e0002207ac00,66), (0xa8000001400001302c0058180000001800002c1900000008000000500000c02800000c0266000000,67), (0x1dd0c84c782816001014d6700b007b0000000360f5f6320c6c7056b71b578038f4c66000000003a0,68), (0x10000122018000302c902980103a104408060000000000000002e00001e03c00000000000002000,69), (0xc2ce04024010000998100700090240f022304c0b00405282a000013078140701b01c13365e0a0000,70), (0x200602d0f8200c002402df74e000d00160134000040f06010035c1d20a0d811348000101ed40ae9,71), (0x22a00280e0440ac822001c1a0380d0580d05c050234005020580470444094152ce0b8e81a205c0c,72), (0x6011033c0505a0583ce05800b5273331202fb0c8820df1f63574e0301546501302014c8000e8e82,73), (0x100a0a0260e81800140804417c48a07655b3cc00a83801241a000e02d80008300602a09b80e00012,74), (0x300e0002e0650a0af5abc115bc03806b44b881206839a000110781a0100103b80f000003c1107804,75), (0x3d50034000020460002813c07000aec00a8200701060039d000002400c0001803817003018021b,76), (0x5bad700000e01e0b8010048087036305807180000441006980700030180e0000000280f015b07400,77), (0x100001814070280d00000587a8e58db53307eeec5d2a3ae42a141200141000c00b001578340800e0,78), (0x925c08813a0772101c1402414060020135cb623800120012c005c1b0640707600682000001a05009,79), (0x9f00098026020000541803b7ed906000c019a6b048380e82af0a9a0981fb058f61c1c0002c131575,80), (0xb01c0e83c019e19c0000e83a1008057a407030047b6647000004c0f005f63a6000181e03dc033a45,81), (0xa001b0136aa26a4c5b6c28000481e0b8140482a014889cb80000300c00c0d80c045457f4800980a0,82), (0x640b04c274aae00300807008044040441864b43c9c0001c600200070040b5815f03dd4c61554df0,83), (0x38090000180c07eae26f40058360a82e05b40703c141faf48d8000701d7567838280ee19805860,84), (0x96a8881ebe8a86f4c2b3c65a5758e97e40c000037ca09f001c0240d0341103c1956ee6dd40000000,85), (0xcba9536a84d4dfd226546c52faae7e7bc2b23b906acf9f43911f201316f425547d15e592e7192ac8,86), (0xdeca455229566f0976a3d3114ab43579bc43a426370df26344a19b7d2acd4,87)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v823 : ℕ := Short.expand stream stride rawCell5617
noncomputable def rawCell5618 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 5466)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4794 : ℕ := Short.expand stream stride rawCell5618
noncomputable def rawCell5619 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1553)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4795 : ℕ := Short.expand stream stride rawCell5619
noncomputable def rawCell5620 : ℕ := by
  run_tac
    let w := short (thin 10 0x49c01aeb00e764032e6004d0d0ad47f95a8eb2aa546868a910093fa01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4796 : ℕ := Short.expand stream stride rawCell5620
noncomputable def rawCell5621 : ℕ := by
  run_tac
    let w := short (thin 10 0x6e001b8b00e86f032ec804e100ad101a1a8ff2aacb8868a8d00952201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4797 : ℕ := Short.expand stream stride rawCell5621
noncomputable def rawCell5622 : ℕ := by
  run_tac
    let w := short (thin 28 0x8601021c0144540e0dc009127024bc00561c40538300f5af030e2c0357580d3a580771800abe000a1bc0b3b200d73001b038562100aba1a14f2034131fe54e3aca992c21b9292a71c055197102951a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4798 : ℕ := Short.expand stream stride rawCell5622
noncomputable def wireM40R28S0 : ℕ × ℕ := by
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
    let x ← collect [1343, 1344, 838, 835, 723, 712, 590, 591, 443, 445, 322, 332]
    let y ← collect [5484, 5485, 5486, 5487, 5488, 5489, 5490, 5491, 5492, 5493, 5494, 5495]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM40R28S0 : Bundle.Follows s 35184372088832 wireM40R28S0.1 wireM40R28S0.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

noncomputable def wireM40R28S1 : ℕ × ℕ := by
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
    let x ← collect [593, 714, 725, 726, 727, 728, 729, 730, 731, 732, 733, 734]
    let y ← collect [5496, 5497, 5501, 5502, 5503, 5504, 5505, 5506, 5507, 5508, 5509, 5510]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM40R28S1 : Bundle.Follows s 35184372088832 wireM40R28S1.1 wireM40R28S1.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

noncomputable def wireM40R28S2 : ℕ × ℕ := by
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
    let x ← collect [735, 736, 737, 1233, 1236, 1264, 1260, 1265, 1268, 1278, 1279, 1327]
    let y ← collect [5511, 5512, 5513, 5514, 5515, 5525, 5526, 5527, 5528, 5535, 5536, 5538]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM40R28S2 : Bundle.Follows s 35184372088832 wireM40R28S2.1 wireM40R28S2.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

noncomputable def wireM40R28S3 : ℕ × ℕ := by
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
    let x ← collect [1329, 1353, 1330, 1360, 1367, 1372, 1378, 1380, 1383, 1394, 1399, 1404]
    let y ← collect [5539, 5540, 5541, 5548, 5549, 5550, 5552, 5553, 5554, 5555, 5556, 5557]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM40R28S3 : Bundle.Follows s 35184372088832 wireM40R28S3.1 wireM40R28S3.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

noncomputable def wireM40R28S4 : ℕ × ℕ := by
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
    let x ← collect [1410, 1412, 1415, 1418, 1421, 1423, 1426, 1439, 1443, 1801, 1814, 1811]
    let y ← collect [5559, 5560, 5561, 5562, 5563, 5564, 5565, 5566, 5567, 5568, 5569, 5570]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM40R28S4 : Bundle.Follows s 35184372088832 wireM40R28S4.1 wireM40R28S4.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

noncomputable def wireM40R28S5 : ℕ × ℕ := by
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
    let x ← collect [1824, 1827, 1830, 1834, 1838, 1906, 2063, 2067, 2090, 2094, 1065, 1066]
    let y ← collect [5577, 5578, 5579, 5581, 5582, 5583, 5584, 5585, 5587, 5588, 5589, 5590]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM40R28S5 : Bundle.Follows s 35184372088832 wireM40R28S5.1 wireM40R28S5.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

noncomputable def wireM40R28S6 : ℕ × ℕ := by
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
    let x ← collect [1072, 1075, 1067, 1068, 1076, 1077, 1080, 1081, 1084, 1085, 1088, 1091]
    let y ← collect [5591, 5592, 5593, 5594, 5595, 5596, 5597, 5598, 5599, 5600, 5601, 5602]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM40R28S6 : Bundle.Follows s 35184372088832 wireM40R28S6.1 wireM40R28S6.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

noncomputable def wireM40R28S7 : ℕ × ℕ := by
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
    let x ← collect [1092, 1093, 1094, 1095, 1096, 1099, 1100, 1535, 1104, 1105, 1546, 1549]
    let y ← collect [5603, 5604, 5605, 5606, 5607, 5608, 5609, 5610, 5611, 5612, 5613, 5614]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM40R28S7 : Bundle.Follows s 35184372088832 wireM40R28S7.1 wireM40R28S7.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

lemma q4655 : Good s t4655 := Quick.move hs ready readyGate9 t4655 p816 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4656 : Good s t4656 := shift hs t4656 3332894621697 0x12ce0074e50003001d160057d7000e001f6c00583a00190022c000585e00130032e60031a5001a003165003202001a00332d00320400150033ad003333001a00339c0032ea00010035e90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4657 : Good s t4657 := shift hs t4657 3332894621728 0x141e0074e50003001cac0057d7000e00237500583a0019001f6c00585e00130031950031a5001a003316003202001a0031650032040015003617003333001a0033ad0032ea000100339c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4658 : Good s t4658 := shift hs t4658 3332894622720 0x12410074e50003001f500057d7000e001eaf00583a0019001e2500585e00130035080031a5001a0031c9003202001a0031ed0032040015003373003333001a0031d90032ea000100339e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4659 : Good s t4659 := shift hs t4659 3332894654464 0x11b60074e500030023bd0057d7000e001cac00583a0019001d1600585e00130031ee0031a5001a0033a0003202001a0033be0032040015003316003333001a0031650032ea000100332d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4660 : Good s t4660 := shift hs t4660 3332895670272 0x14a30074e50003001d4a0057d7000e001eee00583a0019001ff900585e00130035b60031a5001a00315f003202001a00319d003204001500333f003333001a0031a70032ea00010034620033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4661 : Good s t4661 := shift hs t4661 35184372091905 0x46c0074e50003000a690057d7000e000a7800583a0019000aec00585e0013002a1e0031a5001a002704003202001a002a230032040015002a7e003333001a002a8d0032ea0001002cf30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4662 : Good s t4662 := Bundle.recover ready fiveMask_ok wiredM40R28S0 0 (by decide) t4662 q1186 (by decide +kernel) (by decide +kernel)
lemma q4663 : Good s t4663 := Bundle.recover ready fiveMask_ok wiredM40R28S0 5 (by decide) t4663 q1187 (by decide +kernel) (by decide +kernel)
lemma q4664 : Good s t4664 := Bundle.recover ready fiveMask_ok wiredM40R28S0 10 (by decide) t4664 q725 (by decide +kernel) (by decide +kernel)
lemma q4665 : Good s t4665 := Bundle.recover ready fiveMask_ok wiredM40R28S0 15 (by decide) t4665 q723 (by decide +kernel) (by decide +kernel)
lemma q4666 : Good s t4666 := Bundle.recover ready fiveMask_ok wiredM40R28S0 20 (by decide) t4666 q615 (by decide +kernel) (by decide +kernel)
lemma q4667 : Good s t4667 := Bundle.recover ready fiveMask_ok wiredM40R28S0 25 (by decide) t4667 q607 (by decide +kernel) (by decide +kernel)
lemma q4668 : Good s t4668 := Bundle.recover ready fiveMask_ok wiredM40R28S0 30 (by decide) t4668 q500 (by decide +kernel) (by decide +kernel)
lemma q4669 : Good s t4669 := Bundle.recover ready fiveMask_ok wiredM40R28S0 35 (by decide) t4669 q501 (by decide +kernel) (by decide +kernel)
lemma q4670 : Good s t4670 := Bundle.recover ready fiveMask_ok wiredM40R28S0 40 (by decide) t4670 q365 (by decide +kernel) (by decide +kernel)
lemma q4671 : Good s t4671 := Bundle.recover ready fiveMask_ok wiredM40R28S0 45 (by decide) t4671 q367 (by decide +kernel) (by decide +kernel)
lemma q4672 : Good s t4672 := Bundle.recover ready fiveMask_ok wiredM40R28S0 50 (by decide) t4672 q253 (by decide +kernel) (by decide +kernel)
lemma q4673 : Good s t4673 := Bundle.recover ready fiveMask_ok wiredM40R28S0 55 (by decide) t4673 p69 (by decide +kernel) (by decide +kernel)
lemma q4674 : Good s t4674 := Bundle.recover ready fiveMask_ok wiredM40R28S1 0 (by decide) t4674 p90 (by decide +kernel) (by decide +kernel)
lemma q4675 : Good s t4675 := Bundle.recover ready fiveMask_ok wiredM40R28S1 5 (by decide) t4675 p105 (by decide +kernel) (by decide +kernel)
lemma q4676 : Good s t4676 := shift hs t4676 35184405643267 0x3810074e5000300096f0057d7000e00098e00583a0019000a7b00585e00130022dc0031a5001a0023c4003202001a002736003204001500279e003333001a0027d00032ea0001002b180033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4677 : Good s t4677 := shift hs t4677 35184405643360 0x36b0074e500030009510057d7000e000a7c00583a001900098600585e00130022950031a5001a002739003202001a0023be0032040015002abb003333001a0027ab0032ea00010027920033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4678 : Good s t4678 := shift hs t4678 35184405644320 0x28800587b001000018e0057d7000a0002550057fa001800026100583a00170001b900585e000a0003d100349f00070005cb00323f00120008420031ac001d0008760031a800030009b500319200120009850031cd000900089e0031ba00120006630031a600180007d80031a5000d0007e00031db00190006cb0031f9000200082f003290001e00083f0031f4000f00081800320200160006da00320400100009a70032a9000300098a00321e000d000887003248001800095700333300080008340032ea000d00084a0033b6001d001d700016ab0006001dc200127c000300198f0012fc00060022ee0012d80012001eec00130d0017002295001a5b0009001e9d0015e2001b001e97001a890002001f350013d10002001f420017f6000b0027400017f400010023e50013bb00030023e1001826000b00272700235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4679 : Good s t4679 := Bundle.recover ready fiveMask_ok wiredM40R28S1 10 (by decide) t4679 q617 (by decide +kernel) (by decide +kernel)
lemma q4680 : Good s t4680 := Bundle.recover ready fiveMask_ok wiredM40R28S1 15 (by decide) t4680 q618 (by decide +kernel) (by decide +kernel)
lemma q4681 : Good s t4681 := Bundle.recover ready fiveMask_ok wiredM40R28S1 20 (by decide) t4681 q619 (by decide +kernel) (by decide +kernel)
noncomputable def cells85 : List ℕ := [rawCell5440, rawCell5441, rawCell5442, rawCell5443, rawCell5444, rawCell5445, rawCell5446, rawCell5447, rawCell5448, rawCell5449, rawCell5450, rawCell5451, rawCell5452, rawCell5453, rawCell5454, rawCell5455, rawCell5456, rawCell5457, rawCell5458, rawCell5459, rawCell5460, rawCell5461, rawCell5462, rawCell5463, rawCell5464, rawCell5465, rawCell5466, rawCell5467, rawCell5468, rawCell5469, rawCell5470, rawCell5471, rawCell5472, rawCell5473, rawCell5474, rawCell5475, rawCell5476, rawCell5477, rawCell5478, rawCell5479, rawCell5480, rawCell5481, rawCell5482, rawCell5483, rawCell5484, rawCell5485, rawCell5486, rawCell5487, rawCell5488, rawCell5489, rawCell5490, rawCell5491, rawCell5492, rawCell5493, rawCell5494, rawCell5495, rawCell5496, rawCell5497, rawCell5498, rawCell5499, rawCell5500, rawCell5501, rawCell5502, rawCell5503]
noncomputable def group85 : Short.Bucket s stream stride := ⟨cells85,by decide +kernel,directPush (x:=rawCell5440) (by decide +kernel) q4635 (directPush (x:=rawCell5441) (by decide +kernel) p805 (directPush (x:=rawCell5442) (by decide +kernel) q4636 (directPush (x:=rawCell5443) (by decide +kernel) q4637 (directPush (x:=rawCell5444) (by decide +kernel) q4638 (directPush (x:=rawCell5445) (by decide +kernel) p806 (directPush (x:=rawCell5446) (by decide +kernel) q4639 (directPush (x:=rawCell5447) (by decide +kernel) q4640 (directPush (x:=rawCell5448) (by decide +kernel) p807 (directPush (x:=rawCell5449) (by decide +kernel) q4641 (directPush (x:=rawCell5450) (by decide +kernel) p808 (directPush (x:=rawCell5451) (by decide +kernel) q4642 (directPush (x:=rawCell5452) (by decide +kernel) p809 (directPush (x:=rawCell5453) (by decide +kernel) q4643 (directPush (x:=rawCell5454) (by decide +kernel) p810 (directPush (x:=rawCell5455) (by decide +kernel) q4644 (directPush (x:=rawCell5456) (by decide +kernel) p811 (directPush (x:=rawCell5457) (by decide +kernel) q4645 (directPush (x:=rawCell5458) (by decide +kernel) p812 (directPush (x:=rawCell5459) (by decide +kernel) q4646 (directPush (x:=rawCell5460) (by decide +kernel) p813 (directPush (x:=rawCell5461) (by decide +kernel) q4647 (directPush (x:=rawCell5462) (by decide +kernel) p814 (directPush (x:=rawCell5463) (by decide +kernel) q4648 (directPush (x:=rawCell5464) (by decide +kernel) p815 (directPush (x:=rawCell5465) (by decide +kernel) q4649 (directPush (x:=rawCell5466) (by decide +kernel) p816 (directPush (x:=rawCell5467) (by decide +kernel) q4650 (directPush (x:=rawCell5468) (by decide +kernel) p817 (directPush (x:=rawCell5469) (by decide +kernel) q4651 (directPush (x:=rawCell5470) (by decide +kernel) p818 (directPush (x:=rawCell5471) (by decide +kernel) q4652 (directPush (x:=rawCell5472) (by decide +kernel) p819 (directPush (x:=rawCell5473) (by decide +kernel) q4653 (directPush (x:=rawCell5474) (by decide +kernel) p820 (directPush (x:=rawCell5475) (by decide +kernel) q4654 (directPush (x:=rawCell5476) (by decide +kernel) p821 (directPush (x:=rawCell5477) (by decide +kernel) q4655 (directPush (x:=rawCell5478) (by decide +kernel) q4656 (directPush (x:=rawCell5479) (by decide +kernel) q4657 (directPush (x:=rawCell5480) (by decide +kernel) q4658 (directPush (x:=rawCell5481) (by decide +kernel) q4659 (directPush (x:=rawCell5482) (by decide +kernel) q4660 (directPush (x:=rawCell5483) (by decide +kernel) q4661 (directPush (x:=rawCell5484) (by decide +kernel) q4662 (directPush (x:=rawCell5485) (by decide +kernel) q4663 (directPush (x:=rawCell5486) (by decide +kernel) q4664 (directPush (x:=rawCell5487) (by decide +kernel) q4665 (directPush (x:=rawCell5488) (by decide +kernel) q4666 (directPush (x:=rawCell5489) (by decide +kernel) q4667 (directPush (x:=rawCell5490) (by decide +kernel) q4668 (directPush (x:=rawCell5491) (by decide +kernel) q4669 (directPush (x:=rawCell5492) (by decide +kernel) q4670 (directPush (x:=rawCell5493) (by decide +kernel) q4671 (directPush (x:=rawCell5494) (by decide +kernel) q4672 (directPush (x:=rawCell5495) (by decide +kernel) q4673 (directPush (x:=rawCell5496) (by decide +kernel) q4674 (directPush (x:=rawCell5497) (by decide +kernel) q4675 (directPush (x:=rawCell5498) (by decide +kernel) q4676 (directPush (x:=rawCell5499) (by decide +kernel) q4677 (directPush (x:=rawCell5500) (by decide +kernel) q4678 (directPush (x:=rawCell5501) (by decide +kernel) q4679 (directPush (x:=rawCell5502) (by decide +kernel) q4680 (directPush (x:=rawCell5503) (by decide +kernel) q4681 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q4682 : Good s t4682 := Bundle.recover ready fiveMask_ok wiredM40R28S1 25 (by decide) t4682 q620 (by decide +kernel) (by decide +kernel)
lemma q4683 : Good s t4683 := Bundle.recover ready fiveMask_ok wiredM40R28S1 30 (by decide) t4683 q621 (by decide +kernel) (by decide +kernel)
lemma q4684 : Good s t4684 := Bundle.recover ready fiveMask_ok wiredM40R28S1 35 (by decide) t4684 q622 (by decide +kernel) (by decide +kernel)
lemma q4685 : Good s t4685 := Bundle.recover ready fiveMask_ok wiredM40R28S1 40 (by decide) t4685 q623 (by decide +kernel) (by decide +kernel)
lemma q4686 : Good s t4686 := Bundle.recover ready fiveMask_ok wiredM40R28S1 45 (by decide) t4686 q624 (by decide +kernel) (by decide +kernel)
lemma q4687 : Good s t4687 := Bundle.recover ready fiveMask_ok wiredM40R28S1 50 (by decide) t4687 q625 (by decide +kernel) (by decide +kernel)
lemma q4688 : Good s t4688 := Bundle.recover ready fiveMask_ok wiredM40R28S1 55 (by decide) t4688 q626 (by decide +kernel) (by decide +kernel)
lemma q4689 : Good s t4689 := Bundle.recover ready fiveMask_ok wiredM40R28S2 0 (by decide) t4689 q627 (by decide +kernel) (by decide +kernel)
lemma q4690 : Good s t4690 := Bundle.recover ready fiveMask_ok wiredM40R28S2 5 (by decide) t4690 q628 (by decide +kernel) (by decide +kernel)
lemma q4691 : Good s t4691 := Bundle.recover ready fiveMask_ok wiredM40R28S2 10 (by decide) t4691 p108 (by decide +kernel) (by decide +kernel)
lemma q4692 : Good s t4692 := Bundle.recover ready fiveMask_ok wiredM40R28S2 15 (by decide) t4692 p146 (by decide +kernel) (by decide +kernel)
lemma q4693 : Good s t4693 := Bundle.recover ready fiveMask_ok wiredM40R28S2 20 (by decide) t4693 p147 (by decide +kernel) (by decide +kernel)
lemma q4694 : Good s t4694 := shift hs t4694 35184439197698 0x3da0074e500030009c00057d7000e0009cf00583a0019000a9b00585e001300260a0031a5001a002694003202001a00298600320400150029e2003333001a0029b20032ea0001002c760033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4695 : Good s t4695 := shift hs t4695 35184439197729 0x2900074e500030008950057d7000e0009a400583a00190009cf00585e001300227d0031a5001a0026c0003202001a0026940032040015002a22003333001a0029e20032ea00010029b20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4696 : Good s t4696 := shift hs t4696 35184439197760 0x37e0074e500030009900057d7000e000a7e00583a00190009a400585e00130025c10031a5001a00296b003202001a0026c00032040015002c4d003333001a002a220032ea00010029e20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4697 : Good s t4697 := shift hs t4697 35184439197728 0x45b00587b00100002750057d7000a0002880057fa001800037e00583a001700029000585e000a0005d800349f000700085600323f0012000aa80031ac001d000a940031a80003000a990031920012000afb0031cd0009000abc0031ba00120008460031a600180008420031a5000d0009710031db00190008690031f9000200098b003290001e0008760031f4000f000990003202001600089500320400100009b50032a9000300098500321e000d00089e0032480018000a7e00333300080009a40032ea000d0009cf0033b6001d00259e0016ab000600257c00127c00030022690012fc00060025c10012d8001200227d00130d00170028f5001a5b00090026390015e2001b00262f001a8900020026c00013d100020026940017f6000b00299d0017f4000100269a0013bb000300268c001826000b002c4d00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4698 : Good s t4698 := shift hs t4698 35184439198752 0x2880074e500030008760057d7000e00098500583a001900089e00585e00130025fe0031a5001a00262d003202001a0022df003204001500299d003333001a00269a0032ea000100268c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4699 : Good s t4699 := shift hs t4699 35184439198720 0x1d20074e500080002d20057d700050003e00057fa001c00028800583a00090002ef00585e001200071200323f0015000b48003192000a000a71003290000f000a740031f40018000876003202000d000963003204001a000af00032a900070009b500321e0005000a6a0032480002000985003333001600089e0032ea000d0009bd0033b6000d0025bf0016ab00180025fe0012d8001700268d00130d000f00262d0017b800090022df0013d100130026780017f600130029f10017f4001b0027340013bb00130029f0001826001400299d00235e000500269a001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4700 : Good s t4700 := shift hs t4700 35184439198720 0x65200587b00100002d20057d7000a0003e00057fa001800028800583a00170002ef00585e000a0004e400349f000700071200323f0012000b0d0031ac001d000b0c0031a80003000b480031920012000a990031cd0009000b0b0031ba00120009170031a60018000a340031a5000d0008420031db00190008a20031f90002000a71003290001e000a740031f4000f00087600320200160009630032040010000af00032a900030009b500321e000d000a6a0032480018000985003333000800089e0032ea000d0009bd0033b6001d0025bf0016ab00060021f100127c00030021f70012fc00060025fe0012d8001200268d00130d00170025c1001a5b000900227d0015e2001b00260a001a8900020022df0013d100020026780017f6000b0029f10017f400010027340013bb00030029f0001826000b00299d00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4701 : Good s t4701 := shift hs t4701 35184439199744 0x3e00074e50003000a740057d7000e0009b500583a0019000a6a00585e00130029d60031a5001a0026e9003202001a0026ec00320400150029f1003333001a0027340032ea00010029f00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4702 : Good s t4702 := shift hs t4702 35184439198720 0x1d20074e500020002cd0057e4001c0002d20057d700040003e00057fa001b00028800583a00160002ef00585e000d0004e400349f001500071200323f000a000b0d0031ac000a000b4800319200150009170031a600180008420031db00050008a20031f90002000a710032900013000a740031f4000900087600320200180009630032040011000af00032a900140009b500321e0002000a6a003248000c000985003333000600089e0032ea000b0009bd0033b6000b0025bf0016ab00070029d60016fc00180025c1001a5b001b00227d0015e2001300260a001a8900140026e900139a00180026ec001397001100262d0017b8000e0022df0013d1000b0026780017f6000b0029f10017f4001c0027340013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4703 : Good s t4703 := Bundle.recover ready fiveMask_ok wiredM40R28S2 25 (by decide) t4703 q1115 (by decide +kernel) (by decide +kernel)
lemma q4704 : Good s t4704 := Bundle.recover ready fiveMask_ok wiredM40R28S2 30 (by decide) t4704 p148 (by decide +kernel) (by decide +kernel)
lemma q4705 : Good s t4705 := Bundle.recover ready fiveMask_ok wiredM40R28S2 35 (by decide) t4705 p149 (by decide +kernel) (by decide +kernel)
lemma q4706 : Good s t4706 := Bundle.recover ready fiveMask_ok wiredM40R28S2 40 (by decide) t4706 p150 (by decide +kernel) (by decide +kernel)
lemma q4707 : Good s t4707 := shift hs t4707 35184439230465 0x2d40074e50003000a3d0057d7000e00089500583a00190009c000585e00130021f70031a5001a00267a003202001a00298300320400150026c0003333001a0026940032ea00010029860033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4708 : Good s t4708 := shift hs t4708 35184439230496 0x2750074e5000300098b0057d7000e00099000583a001900089500585e00130021f10031a5001a002900003202001a00267a003204001500296b003333001a0026c00032ea00010026940033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4709 : Good s t4709 := shift hs t4709 35184439230464 0x1ca0074e500080003e60057d700050002d20057fa001c00027500583a00090002d400585e001200071300323f0015000b0c003192000a000af2003290000f000a710031f4001800098b003202000d000a3d003204001a000a740032a9000700087600321e0005000963003248000200099000333300160008950032ea000d0009c00033b6000d0028f30016ab00180021f10012d800170021f700130d000f0029000017b8000900267a0013d100130029830017f6001300262d0017f4001b0022df0013bb0013002678001826001400296b00235e00050026c0001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4710 : Good s t4710 := shift hs t4710 35184439230464 0x61d00587b00100003e60057d7000a0002d20057fa001800027500583a00170002d400585e000a0004a500349f000700071300323f0012000b070031ac001d000b570031a80003000b0c0031920012000a940031cd0009000b090031ba0012000a3f0031a600180009170031a5000d0008460031db001900088c0031f90002000af2003290001e000a710031f4000f00098b0032020016000a3d0032040010000a740032a9000300087600321e000d000963003248001800099000333300080008950032ea000d0009c00033b6001d0028f30016ab000600264d00127c00030026290012fc00060021f10012d800120021f700130d001700257c001a5b00090022690015e2001b0025d7001a89000200267a0013d100020029830017f6000b00262d0017f400010022df0013bb0003002678001826000b00296b00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4711 : Good s t4711 := shift hs t4711 35184439231488 0x2d20074e50003000a710057d7000e00087600583a001900096300585e00130026ae0031a5001a0026df003202001a002707003204001500262d003333001a0022df0032ea00010026780033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4712 : Good s t4712 := shift hs t4712 35184439230464 0x1ca0074e500020002b40057e4001c0003e60057d700040002d20057fa001b00027500583a00160002d400585e000d0004a500349f001500071300323f000a000b070031ac000a000b0c0031920015000a3f0031a600180008460031db000500088c0031f90002000af20032900013000a710031f4000900098b0032020018000a3d0032040011000a740032a9001400087600321e0002000963003248000c00099000333300060008950032ea000b0009c00033b6000b0028f30016ab00070026ae0016fc001800257c001a5b001b0022690015e200130025d7001a8900140026df00139a001800270700139700110029000017b8000e00267a0013d1000b0029830017f6000b00262d0017f4001c0022df0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4713 : Good s t4713 := Bundle.recover ready fiveMask_ok wiredM40R28S2 45 (by decide) t4713 q1127 (by decide +kernel) (by decide +kernel)
lemma q4714 : Good s t4714 := Bundle.recover ready fiveMask_ok wiredM40R28S2 50 (by decide) t4714 p151 (by decide +kernel) (by decide +kernel)
lemma q4715 : Good s t4715 := shift hs t4715 35184439263232 0x3e60074e50003000af20057d7000e00098b00583a0019000a3d00585e00130026d00031a5001a002a03003202001a0029f60032040015002900003333001a00267a0032ea00010029830033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4716 : Good s t4716 := Bundle.recover ready fiveMask_ok wiredM40R28S2 55 (by decide) t4716 q1174 (by decide +kernel) (by decide +kernel)
lemma q4717 : Good s t4717 := Bundle.recover ready fiveMask_ok wiredM40R28S3 0 (by decide) t4717 q1176 (by decide +kernel) (by decide +kernel)
lemma q4718 : Good s t4718 := Bundle.recover ready fiveMask_ok wiredM40R28S3 5 (by decide) t4718 q1193 (by decide +kernel) (by decide +kernel)
lemma q4719 : Good s t4719 := Bundle.recover ready fiveMask_ok wiredM40R28S3 10 (by decide) t4719 p153 (by decide +kernel) (by decide +kernel)
lemma q4720 : Good s t4720 := shift hs t4720 35184440246273 0x2c20074e5000300088c0057d7000e00086900583a00190009ad00585e00130025f30031a5001a002269003202001a0025d70032040015002639003333001a00262f0032ea00010029210033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4721 : Good s t4721 := shift hs t4721 35184440246304 0x2700074e500030008460057d7000e00097100583a001900086900585e00130025b80031a5001a00257c003202001a00226900320400150028f5003333001a0026390032ea000100262f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4722 : Good s t4722 := shift hs t4722 35184440246272 0x1c60074e500080002b40057d700050002cd0057fa001c00027000583a00090002c200585e00120006f600323f0015000b0d003192000a000a3f003290000f0009170031f40018000846003202000d00088c003204001a000a340032a9000700084200321e00050008a2003248000200097100333300160008690032ea000d0009ad0033b6000d0028be0016ab00180025b80012d800170025f300130d000f00257c0017b800090022690013d100130025d70017f600130025c10017f4001b00227d0013bb001300260a00182600140028f500235e0005002639001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4723 : Good s t4723 := shift hs t4723 35184440246272 0x62000587b00100002b40057d7000a0002cd0057fa001800027000583a00170002c200585e000a0004d700349f00070006f600323f0012000b4d0031ac001d000b070031a80003000b0d0031920012000aa80031cd0009000afe0031ba001200099a0031a60018000a2e0031a5000d0009920031db0019000a430031f90002000a3f003290001e0009170031f4000f000846003202001600088c0032040010000a340032a9000300084200321e000d0008a2003248001800097100333300080008690032ea000d0009ad0033b6001d0028be0016ab000600259e00127c00030025b10012fc00060025b80012d800120025f300130d0017002937001a5b00090026630015e2001b0028cf001a8900020022690013d100020025d70017f6000b0025c10017f4000100227d0013bb000300260a001826000b0028f500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4724 : Good s t4724 := shift hs t4724 35184440247296 0x2cd0074e500030009170057d7000e00084200583a00190008a200585e001300294b0031a5001a0021f1003202001a0021f700320400150025c1003333001a00227d0032ea000100260a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4725 : Good s t4725 := shift hs t4725 35184440246272 0x1c60074e500020004550057e4001c0002b40057d700040002cd0057fa001b00027000583a00160002c200585e000d0004d700349f00150006f600323f000a000b4d0031ac000a000b0d003192001500099a0031a600180009920031db0005000a430031f90002000a3f00329000130009170031f40009000846003202001800088c0032040011000a340032a9001400084200321e00020008a2003248000c00097100333300060008690032ea000b0009ad0033b6000b0028be0016ab000700294b0016fc0018002937001a5b001b0026630015e200130028cf001a8900140021f100139a00180021f7001397001100257c0017b8000e0022690013d1000b0025d70017f6000b0025c10017f4001c00227d0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4726 : Good s t4726 := Bundle.recover ready fiveMask_ok wiredM40R28S3 15 (by decide) t4726 p160 (by decide +kernel) (by decide +kernel)
lemma q4727 : Good s t4727 := Bundle.recover ready fiveMask_ok wiredM40R28S3 20 (by decide) t4727 p163 (by decide +kernel) (by decide +kernel)
lemma q4728 : Good s t4728 := Bundle.recover ready fiveMask_ok wiredM40R28S3 25 (by decide) t4728 p165 (by decide +kernel) (by decide +kernel)
lemma q4729 : Good s t4729 := shift hs t4729 35184440279040 0x2b40074e50003000a3f0057d7000e00084600583a001900088c00585e00130025bf0031a5001a00264d003202001a002629003204001500257c003333001a0022690032ea00010025d70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4730 : Good s t4730 := Bundle.recover ready fiveMask_ok wiredM40R28S3 30 (by decide) t4730 p167 (by decide +kernel) (by decide +kernel)
lemma q4731 : Good s t4731 := Bundle.recover ready fiveMask_ok wiredM40R28S3 35 (by decide) t4731 p168 (by decide +kernel) (by decide +kernel)
lemma q4732 : Good s t4732 := Bundle.recover ready fiveMask_ok wiredM40R28S3 40 (by decide) t4732 p169 (by decide +kernel) (by decide +kernel)
lemma q4733 : Good s t4733 := Bundle.recover ready fiveMask_ok wiredM40R28S3 45 (by decide) t4733 p172 (by decide +kernel) (by decide +kernel)
lemma q4734 : Good s t4734 := Bundle.recover ready fiveMask_ok wiredM40R28S3 50 (by decide) t4734 p174 (by decide +kernel) (by decide +kernel)
lemma q4735 : Good s t4735 := Bundle.recover ready fiveMask_ok wiredM40R28S3 55 (by decide) t4735 p176 (by decide +kernel) (by decide +kernel)
lemma q4736 : Good s t4736 := shift hs t4736 35184441294848 0x4550074e5000300099a0057d7000e00099200583a0019000a4300585e001300290d0031a5001a00259e003202001a0025b10032040015002937003333001a0026630032ea00010028cf0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4737 : Good s t4737 := Bundle.recover ready fiveMask_ok wiredM40R28S4 0 (by decide) t4737 p178 (by decide +kernel) (by decide +kernel)
lemma q4738 : Good s t4738 := Bundle.recover ready fiveMask_ok wiredM40R28S4 5 (by decide) t4738 p179 (by decide +kernel) (by decide +kernel)
lemma q4739 : Good s t4739 := Bundle.recover ready fiveMask_ok wiredM40R28S4 10 (by decide) t4739 p180 (by decide +kernel) (by decide +kernel)
lemma q4740 : Good s t4740 := Bundle.recover ready fiveMask_ok wiredM40R28S4 15 (by decide) t4740 p181 (by decide +kernel) (by decide +kernel)
lemma q4741 : Good s t4741 := Bundle.recover ready fiveMask_ok wiredM40R28S4 20 (by decide) t4741 p182 (by decide +kernel) (by decide +kernel)
lemma q4742 : Good s t4742 := Bundle.recover ready fiveMask_ok wiredM40R28S4 25 (by decide) t4742 p183 (by decide +kernel) (by decide +kernel)
lemma q4743 : Good s t4743 := Bundle.recover ready fiveMask_ok wiredM40R28S4 30 (by decide) t4743 p184 (by decide +kernel) (by decide +kernel)
lemma q4744 : Good s t4744 := Bundle.recover ready fiveMask_ok wiredM40R28S4 35 (by decide) t4744 p187 (by decide +kernel) (by decide +kernel)
lemma q4745 : Good s t4745 := Bundle.recover ready fiveMask_ok wiredM40R28S4 40 (by decide) t4745 p188 (by decide +kernel) (by decide +kernel)
noncomputable def cells86 : List ℕ := [rawCell5504, rawCell5505, rawCell5506, rawCell5507, rawCell5508, rawCell5509, rawCell5510, rawCell5511, rawCell5512, rawCell5513, rawCell5514, rawCell5515, rawCell5516, rawCell5517, rawCell5518, rawCell5519, rawCell5520, rawCell5521, rawCell5522, rawCell5523, rawCell5524, rawCell5525, rawCell5526, rawCell5527, rawCell5528, rawCell5529, rawCell5530, rawCell5531, rawCell5532, rawCell5533, rawCell5534, rawCell5535, rawCell5536, rawCell5537, rawCell5538, rawCell5539, rawCell5540, rawCell5541, rawCell5542, rawCell5543, rawCell5544, rawCell5545, rawCell5546, rawCell5547, rawCell5548, rawCell5549, rawCell5550, rawCell5551, rawCell5552, rawCell5553, rawCell5554, rawCell5555, rawCell5556, rawCell5557, rawCell5558, rawCell5559, rawCell5560, rawCell5561, rawCell5562, rawCell5563, rawCell5564, rawCell5565, rawCell5566, rawCell5567]
noncomputable def group86 : Short.Bucket s stream stride := ⟨cells86,by decide +kernel,directPush (x:=rawCell5504) (by decide +kernel) q4682 (directPush (x:=rawCell5505) (by decide +kernel) q4683 (directPush (x:=rawCell5506) (by decide +kernel) q4684 (directPush (x:=rawCell5507) (by decide +kernel) q4685 (directPush (x:=rawCell5508) (by decide +kernel) q4686 (directPush (x:=rawCell5509) (by decide +kernel) q4687 (directPush (x:=rawCell5510) (by decide +kernel) q4688 (directPush (x:=rawCell5511) (by decide +kernel) q4689 (directPush (x:=rawCell5512) (by decide +kernel) q4690 (directPush (x:=rawCell5513) (by decide +kernel) q4691 (directPush (x:=rawCell5514) (by decide +kernel) q4692 (directPush (x:=rawCell5515) (by decide +kernel) q4693 (directPush (x:=rawCell5516) (by decide +kernel) q4694 (directPush (x:=rawCell5517) (by decide +kernel) q4695 (directPush (x:=rawCell5518) (by decide +kernel) q4696 (directPush (x:=rawCell5519) (by decide +kernel) q4697 (directPush (x:=rawCell5520) (by decide +kernel) q4698 (directPush (x:=rawCell5521) (by decide +kernel) q4699 (directPush (x:=rawCell5522) (by decide +kernel) q4700 (directPush (x:=rawCell5523) (by decide +kernel) q4701 (directPush (x:=rawCell5524) (by decide +kernel) q4702 (directPush (x:=rawCell5525) (by decide +kernel) q4703 (directPush (x:=rawCell5526) (by decide +kernel) q4704 (directPush (x:=rawCell5527) (by decide +kernel) q4705 (directPush (x:=rawCell5528) (by decide +kernel) q4706 (directPush (x:=rawCell5529) (by decide +kernel) q4707 (directPush (x:=rawCell5530) (by decide +kernel) q4708 (directPush (x:=rawCell5531) (by decide +kernel) q4709 (directPush (x:=rawCell5532) (by decide +kernel) q4710 (directPush (x:=rawCell5533) (by decide +kernel) q4711 (directPush (x:=rawCell5534) (by decide +kernel) q4712 (directPush (x:=rawCell5535) (by decide +kernel) q4713 (directPush (x:=rawCell5536) (by decide +kernel) q4714 (directPush (x:=rawCell5537) (by decide +kernel) q4715 (directPush (x:=rawCell5538) (by decide +kernel) q4716 (directPush (x:=rawCell5539) (by decide +kernel) q4717 (directPush (x:=rawCell5540) (by decide +kernel) q4718 (directPush (x:=rawCell5541) (by decide +kernel) q4719 (directPush (x:=rawCell5542) (by decide +kernel) q4720 (directPush (x:=rawCell5543) (by decide +kernel) q4721 (directPush (x:=rawCell5544) (by decide +kernel) q4722 (directPush (x:=rawCell5545) (by decide +kernel) q4723 (directPush (x:=rawCell5546) (by decide +kernel) q4724 (directPush (x:=rawCell5547) (by decide +kernel) q4725 (directPush (x:=rawCell5548) (by decide +kernel) q4726 (directPush (x:=rawCell5549) (by decide +kernel) q4727 (directPush (x:=rawCell5550) (by decide +kernel) q4728 (directPush (x:=rawCell5551) (by decide +kernel) q4729 (directPush (x:=rawCell5552) (by decide +kernel) q4730 (directPush (x:=rawCell5553) (by decide +kernel) q4731 (directPush (x:=rawCell5554) (by decide +kernel) q4732 (directPush (x:=rawCell5555) (by decide +kernel) q4733 (directPush (x:=rawCell5556) (by decide +kernel) q4734 (directPush (x:=rawCell5557) (by decide +kernel) q4735 (directPush (x:=rawCell5558) (by decide +kernel) q4736 (directPush (x:=rawCell5559) (by decide +kernel) q4737 (directPush (x:=rawCell5560) (by decide +kernel) q4738 (directPush (x:=rawCell5561) (by decide +kernel) q4739 (directPush (x:=rawCell5562) (by decide +kernel) q4740 (directPush (x:=rawCell5563) (by decide +kernel) q4741 (directPush (x:=rawCell5564) (by decide +kernel) q4742 (directPush (x:=rawCell5565) (by decide +kernel) q4743 (directPush (x:=rawCell5566) (by decide +kernel) q4744 (directPush (x:=rawCell5567) (by decide +kernel) q4745 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q4746 : Good s t4746 := Bundle.recover ready fiveMask_ok wiredM40R28S4 45 (by decide) t4746 p204 (by decide +kernel) (by decide +kernel)
lemma q4747 : Good s t4747 := Bundle.recover ready fiveMask_ok wiredM40R28S4 50 (by decide) t4747 p207 (by decide +kernel) (by decide +kernel)
lemma q4748 : Good s t4748 := Bundle.recover ready fiveMask_ok wiredM40R28S4 55 (by decide) t4748 p206 (by decide +kernel) (by decide +kernel)
lemma q4749 : Good s t4749 := shift hs t4749 35184472752129 0x64e0074e50003000b090057d7000e000abc00583a0019000b4a00585e00130029e50031a5001a002971003202001a002c540032040015002c7a003333001a002c6b0032ea0001002e6e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4750 : Good s t4750 := shift hs t4750 35184472752160 0x45b0074e50003000a940057d7000e000afb00583a0019000abc00585e0013002a0d0031a5001a002c4a003202001a0029710032040015002e76003333001a002c7a0032ea0001002c6b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4751 : Good s t4751 := shift hs t4751 35184472752128 0x4970074e5000800061d0057d700050006520057fa001c00045b00583a000900064e00585e0012000a0800323f0015000bb3003192000a000b57003290000f000b0c0031f40018000a94003202000d000b09003204001a000b480032a90007000a9900321e0005000b0b0032480002000afb0033330016000abc0032ea000d000b4a0033b6000d002d5c0016ab0018002a0d0012d800170029e500130d000f002c4a0017b800090029710013d10013002c540017f60013002c5e0017f4001b002a080013bb0013002c3f0018260014002e7600235e0005002c7a001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4752 : Good s t4752 := shift hs t4752 35184472752128 0xe5100587b001000061d0057d7000a0006520057fa001800045b00583a001700064e00585e000a00088100349f0007000a0800323f0012000bc20031ac001d000c0d0031a80003000bb30031920012000b8a0031cd0009000c150031ba0012000b070031a60018000b0d0031a5000d000aa80031db0019000afe0031f90002000b57003290001e000b0c0031f4000f000a940032020016000b090032040010000b480032a90003000a9900321e000d000b0b0032480018000afb0033330008000abc0032ea000d000b4a0033b6001d002d5c0016ab000600297900127c00030029930012fc0006002a0d0012d800120029e500130d0017002bfa001a5b00090029e80015e2001b002c07001a8900020029710013d10002002c540017f6000b002c5e0017f40001002a080013bb0003002c3f001826000b002e7600235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4753 : Good s t4753 := shift hs t4753 35184472753152 0x6520074e50003000b0c0057d7000e000a9900583a0019000b0b00585e0013002cbd0031a5001a0029c9003202001a002aa00032040015002c5e003333001a002a080032ea0001002c3f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4754 : Good s t4754 := shift hs t4754 35184472752128 0x4970074e500020006200057e4001c00061d0057d700040006520057fa001b00045b00583a001600064e00585e000d00088100349f0015000a0800323f000a000bc20031ac000a000bb30031920015000b070031a60018000aa80031db0005000afe0031f90002000b570032900013000b0c0031f40009000a940032020018000b090032040011000b480032a90014000a9900321e0002000b0b003248000c000afb0033330006000abc0032ea000b000b4a0033b6000b002d5c0016ab0007002cbd0016fc0018002bfa001a5b001b0029e80015e20013002c07001a8900140029c900139a0018002aa00013970011002c4a0017b8000e0029710013d1000b002c540017f6000b002c5e0017f4001c002a080013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4755 : Good s t4755 := Bundle.recover ready fiveMask_ok wiredM40R28S5 0 (by decide) t4755 p208 (by decide +kernel) (by decide +kernel)
lemma q4756 : Good s t4756 := Bundle.recover ready fiveMask_ok wiredM40R28S5 5 (by decide) t4756 p209 (by decide +kernel) (by decide +kernel)
lemma q4757 : Good s t4757 := Bundle.recover ready fiveMask_ok wiredM40R28S5 10 (by decide) t4757 p210 (by decide +kernel) (by decide +kernel)
lemma q4758 : Good s t4758 := shift hs t4758 35184472784896 0x61d0074e50003000b570057d7000e000a9400583a0019000b0900585e0013002a9e0031a5001a002c70003202001a002d1e0032040015002c4a003333001a0029710032ea0001002c540033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4759 : Good s t4759 := Bundle.recover ready fiveMask_ok wiredM40R28S5 15 (by decide) t4759 p211 (by decide +kernel) (by decide +kernel)
lemma q4760 : Good s t4760 := Bundle.recover ready fiveMask_ok wiredM40R28S5 20 (by decide) t4760 p212 (by decide +kernel) (by decide +kernel)
lemma q4761 : Good s t4761 := Bundle.recover ready fiveMask_ok wiredM40R28S5 25 (by decide) t4761 p213 (by decide +kernel) (by decide +kernel)
lemma q4762 : Good s t4762 := Bundle.recover ready fiveMask_ok wiredM40R28S5 30 (by decide) t4762 p215 (by decide +kernel) (by decide +kernel)
lemma q4763 : Good s t4763 := Bundle.recover ready fiveMask_ok wiredM40R28S5 35 (by decide) t4763 p216 (by decide +kernel) (by decide +kernel)
lemma q4764 : Good s t4764 := shift hs t4764 35184473800704 0x6200074e50003000b070057d7000e000aa800583a0019000afe00585e0013002cbb0031a5001a002979003202001a0029930032040015002bfa003333001a0029e80032ea0001002c070033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4765 : Good s t4765 := Bundle.recover ready fiveMask_ok wiredM40R28S5 40 (by decide) t4765 p217 (by decide +kernel) (by decide +kernel)
lemma q4766 : Good s t4766 := Bundle.recover ready fiveMask_ok wiredM40R28S5 45 (by decide) t4766 p218 (by decide +kernel) (by decide +kernel)
lemma q4767 : Good s t4767 := Bundle.recover ready fiveMask_ok wiredM40R28S5 50 (by decide) t4767 q939 (by decide +kernel) (by decide +kernel)
lemma q4768 : Good s t4768 := Bundle.recover ready fiveMask_ok wiredM40R28S5 55 (by decide) t4768 q940 (by decide +kernel) (by decide +kernel)
lemma q4769 : Good s t4769 := Bundle.recover ready fiveMask_ok wiredM40R28S6 0 (by decide) t4769 p127 (by decide +kernel) (by decide +kernel)
lemma q4770 : Good s t4770 := Bundle.recover ready fiveMask_ok wiredM40R28S6 5 (by decide) t4770 q947 (by decide +kernel) (by decide +kernel)
lemma q4771 : Good s t4771 := Bundle.recover ready fiveMask_ok wiredM40R28S6 10 (by decide) t4771 q941 (by decide +kernel) (by decide +kernel)
lemma q4772 : Good s t4772 := Bundle.recover ready fiveMask_ok wiredM40R28S6 15 (by decide) t4772 p126 (by decide +kernel) (by decide +kernel)
lemma q4773 : Good s t4773 := Bundle.recover ready fiveMask_ok wiredM40R28S6 20 (by decide) t4773 q948 (by decide +kernel) (by decide +kernel)
lemma q4774 : Good s t4774 := Bundle.recover ready fiveMask_ok wiredM40R28S6 25 (by decide) t4774 p128 (by decide +kernel) (by decide +kernel)
lemma q4775 : Good s t4775 := Bundle.recover ready fiveMask_ok wiredM40R28S6 30 (by decide) t4775 q951 (by decide +kernel) (by decide +kernel)
lemma q4776 : Good s t4776 := Bundle.recover ready fiveMask_ok wiredM40R28S6 35 (by decide) t4776 p129 (by decide +kernel) (by decide +kernel)
lemma q4777 : Good s t4777 := Bundle.recover ready fiveMask_ok wiredM40R28S6 40 (by decide) t4777 q954 (by decide +kernel) (by decide +kernel)
lemma q4778 : Good s t4778 := Bundle.recover ready fiveMask_ok wiredM40R28S6 45 (by decide) t4778 p130 (by decide +kernel) (by decide +kernel)
lemma q4779 : Good s t4779 := Bundle.recover ready fiveMask_ok wiredM40R28S6 50 (by decide) t4779 p131 (by decide +kernel) (by decide +kernel)
lemma q4780 : Good s t4780 := Bundle.recover ready fiveMask_ok wiredM40R28S6 55 (by decide) t4780 q959 (by decide +kernel) (by decide +kernel)
lemma q4781 : Good s t4781 := Bundle.recover ready fiveMask_ok wiredM40R28S7 0 (by decide) t4781 q960 (by decide +kernel) (by decide +kernel)
lemma q4782 : Good s t4782 := Bundle.recover ready fiveMask_ok wiredM40R28S7 5 (by decide) t4782 q961 (by decide +kernel) (by decide +kernel)
lemma q4783 : Good s t4783 := Bundle.recover ready fiveMask_ok wiredM40R28S7 10 (by decide) t4783 q962 (by decide +kernel) (by decide +kernel)
lemma q4784 : Good s t4784 := Bundle.recover ready fiveMask_ok wiredM40R28S7 15 (by decide) t4784 q963 (by decide +kernel) (by decide +kernel)
lemma q4785 : Good s t4785 := Bundle.recover ready fiveMask_ok wiredM40R28S7 20 (by decide) t4785 p132 (by decide +kernel) (by decide +kernel)
lemma q4786 : Good s t4786 := Bundle.recover ready fiveMask_ok wiredM40R28S7 25 (by decide) t4786 q966 (by decide +kernel) (by decide +kernel)
lemma q4787 : Good s t4787 := Bundle.recover ready fiveMask_ok wiredM40R28S7 30 (by decide) t4787 p133 (by decide +kernel) (by decide +kernel)
lemma q4788 : Good s t4788 := Bundle.recover ready fiveMask_ok wiredM40R28S7 35 (by decide) t4788 p189 (by decide +kernel) (by decide +kernel)
lemma q4789 : Good s t4789 := Bundle.recover ready fiveMask_ok wiredM40R28S7 40 (by decide) t4789 q970 (by decide +kernel) (by decide +kernel)
lemma q4790 : Good s t4790 := Bundle.recover ready fiveMask_ok wiredM40R28S7 45 (by decide) t4790 p134 (by decide +kernel) (by decide +kernel)
lemma q4791 : Good s t4791 := Bundle.recover ready fiveMask_ok wiredM40R28S7 50 (by decide) t4791 p190 (by decide +kernel) (by decide +kernel)
lemma q4792 : Good s t4792 := Bundle.recover ready fiveMask_ok wiredM40R28S7 55 (by decide) t4792 p191 (by decide +kernel) (by decide +kernel)
lemma p822 : Good s v822 := Short.verify (d:=stride) hs stream_ok v822 [(0x9834dc0da7c9aa0e97713bd63cd999611e6e278bbeda85e8137f81c0000000000000000000000000,group13), (0x691914029178c066c94f2565d3f49b253af3cee03a57dd608def078db19265f62d2174d15125f4ac,group14), (0x422c4f2e331ceed1f185da87776872f6c657e099d12c063f92e42e0580090540004c00002e000000,group15), (0x5c000640002400003c0b83a000017474cb73d1e0e320801a2ba66044d92d6cc72beb1f538ff5040,group16), (0x83122db5549e154521074b3d51fa33f674aec861f0f2b7004ee2a58280008b800002800000000060,group17), (0x7800b000a0000004a0004a7be1000001987ddfe7e8443bf72d682ebd1667e5a723a9421dfcb3c36,group18), (0x50004800006000000000000000000000000000000c00a8008001e002af5000c3001c0,group19), (0x1c00780000000000001801dc4964a2d487005938b8bcb2b7c87154456c5e85df262c86160,group20), (0x1800002c00001c00000a00165844000c000000005000000a00000001800000000000000000d0000,group21), (0x54884740d0d4fd185b039a5c29d96351016048000684000200000b2001800000d0034004c0000000,group22), (0x5f91df3612ba63adf8dd5807733cf3a03d2ef5a4d3000b99eaec38c9cd6174175d927835b4e3edc,group23), (0x41e001a0002072af8028000280002a8000000801800e0267b72f10a016,group24), (0x6ec8a11a0b595f53714ede0534ecc32800d000000000008019003c910dd504000d03800001802400,group25), (0x59252887341e7c040e29400fce57003b007ebaf2ebbbd1815aea34af6328db9fca75067501a40121,group26), (0xb2a90756e4e4cc7d3f929c7b9941a57db3a6607e537da8ceb42eabd5d8544a4b0e964a99acaf3293,group27), (0x8828bd537babf8e585e4003510001600080028000000000124002e00277b0012570014c8a86aaed0,group28), (0x92b49f56978502900314f581bc14fd369b47167aee071c2a6d8e15b26973075f511066648f082daa,group29), (0x64ee91698984f2f3144cbd2f6cf9a8e91c1b60751b329848c0f1f970917bb591cf317a7f043919cb,group30), (0xb29a5be1333a703458b09bbc0c0fa8bcea3ebd7225baf9b4f5b82e16dad16302f0b4966d643c34b6,group31), (0xc800403c000821216754003cc0000020e5d7840b985a442dcc6cc8001f00041674384ea0a944acd7,group32), (0x3a0b801b000000000c0021bf75c0e8000600e000c000101e00040b800a000000030c000c005800,group33), (0xc00d036007800000480000004400d8000c820000007014007000078020014006800c580005835c,group34), (0x5b4000800000000a80033779d003c0001204000307400b90010000000000c800005014002a028004,group35), (0x6cb95961550024a8ceb3ab8c090048218e0a82c0,group36), (0x845c14c93f1bcebe6847bf60c028080000000000008c0000b0ba293000000000002000010f29c17,group37), (0x9e5a959e8804006000150681903f0b006527a164902a193d19f21e6e87109fab4901a61e33a0b4cc,group38), (0x2dcb4df0b18a18cf18c4417e39c6300201ee11c295340278cd8000000000ed338c2c208020,group39), (0xdf759dcf7c549d79799982c78e8c028cc70c27147f32614937bfaa829df4f424d356b12c894b0000,group40), (0x517632bc5b95022476191eeadcba8a2e5e7787c20e4e9bb5a561edec8928b9f622226d0c9d40f285,group41), (0x1fc7000000018455e92eb98b022a91e575e60b0027b1f13b471a6c1d430757d038260c0ba,group42), (0x4236abac3903735868e7ed5c3e0f2d436dd4de55000000000000000003400000000000000017a080,group43), (0xbefb58e6e4377185312cacf45e0000228aec791c616cc06319b81e1b1a03a9d37b87d550138ceccd,group44), (0x8b67c7bf853bae740c46aeb31d107ea2d78d41a1a4bdd11a12ea4e50e1a842ad13ad362a7745def2,group45), (0x8c3899cd5e1e00f5c5d68920846309d97dde916251044ec2a6ed10e6edb1826eb66b6869525bccd6,group46), (0x4f49e33081ad68a5f24bc3fbb3b3492533c5366fd153b332cf13625ecdf0824c5e97462bcb02bd06,group47), (0x480d05c1c014080667edea041de4323739d94cc891e2448dc6cf8c85353649b77ebb71d8a499b6a,group48), (0x81ae6a41878e0004006800b0100016150c5800a0000a82d79162000240002007a8000000200c10,group49), (0x8231b5895b5d1bdf78b0f01ec06c11506e0780b0001292b6b16a00b380a0a4b04074184000705560,group50), (0xe717542413040c0b86428f1a87e738365d5f7679d691b95fdce24219159101ab47f604315a50ceec,group51), (0x153b62981e174a84997309920b257d58dbbbab11178f075ecc2ccd3cef68bfb7a307da82e1d74b6e,group52), (0x2be72d0166deb54a0ac23ead31c1cda22432d3260f44fdeb438b61c2291b1a55a32209db908281a9,group53), (0xf05ecf7954603144631ae32b92568b7385008e9854bacca9a7a2c61079dce80483da150a340343ab,group54), (0x9f1949bfa8cc06a8aaf673266db2060478a8286dd0af150aa75be280403a4d59bd0c3d58fa2a5f22,group55), (0x1eb6af497c514756fa50e98ca5e0cd3b7e236e,group56), (0x2cd73302e053e4000000000000000000000000000000000000000000000000000000000000000000,group57), (0x700000000000000002c0000000000010000c8000000000000e9b00000ea0a1a3c,group58), (0x48000000000000000000000000000000000000000000000000000000000000000000000000,group59), (0x3a1acead2d6ca566e800019751c3bc0f095400c000f001e00440010000,group60), (0xb00000001200000000000000002801200200002de0000200100038001000000000002e000000,group61), (0x800001801400000d001a0024d0741901c1804c05000004000000000b800d00000000190000000000,group62), (0x50a09f490715c503c80d832070220984af18817003a02bbb568012002208a8000036000004000a1,group63), (0xdf66990f73b447d64615000000000000320000000000003cc000260000000201e000000000002c18,group64), (0xf0000f02c0000000000000035040000008000000001e008280b03a0000098d40000000155fa0e8d8,group65), (0x140000280200100180f010e08b04e25a5a0000005046273a3a280a2bc90981f7095c0c03c0f0400,group66), (0x68000003c00000e00400a012000000c800001c1000008018000000300000181400000500b8000000,group67), (0xe769c75b31c82be0580a66080203b600000001a0014a18a850d86d180330dbc9b7bc200000000100,group68), (0x5c0007980b000020149041a0901c500c0c054000000000000002a0000100280e000000000007800,group69), (0xc04a070040783c032c1e03c0018380b01300241306810d80a0f000b0680e02c0f0600984f0018000,group70), (0x181101aed7401b00280581355001b003004d8000700502c0f06afca23801037028000581b0f3a3d,group71), (0xaa9a000c0305406181600600f004000280e0180c05400059001034f0710036e1188c83182a705413,group72), (0x1808052c072a20a82f903c0094b371c120b37cdb80f8a761a2b900880208c81904c0dc80005fade,group73), (0x283c0a020500060010010425d8d9c0c94e249000a82204b80d000a04ec00b80c078000a200600018,group74), (0x989cb002ca5bd001bd18bd9993810088840b83a0700cd0000406c1d07814002c0a00000380600c0d,group75), (0x26b003c000200e7000d83190240077000a02404818700364001a07e4000001d0480f003339030e,group76), (0xbfb9400000301c0700030500f283410540ab000005815009c0f00010280c0000000180002be00400,group77), (0x40000101a0e0260e00000110b800162d8c622aa9c772cb926a467a00601a024006800e98340e0180,group78), (0x8e6c0a013a023620601d0000d0201e05872e9f0800320128c00500d0241000e20103000000a048f1,group79), (0x39400381470401005013075d4d9bc00040c28afd0000080192ab860a010701c7bb4140001aee68ea,group80), (0x482c0d58e04c12fb5800e830d02005bf41001007e5f37e80000300a0345e124800740a050c08ab8c,group81), (0x2001400f2b9e3a01914388000d8140a01c0d80a0d2588b6800601c0d832018320b2f85acc00981c0,group82), (0x2816062cb151a00080207809058000780ed09098a000065c002c00c01402680c5011b7692ab88d3,group83), (0x682405e800280803891c60400e03a0883003d00903416d90941b00005019110440829ef196500f80,group84), (0x52e497d8275c45be46e97bc7143cb59c92700011bd52ed001205006048010700d3cf868840000220,group85), (0x9f12b65528a9fdb448a9d0e5e5d8fdf785647321d59d3e872336422629e942e8eaabb4535c652741,group86)] (Packet.join (Packet.add 9 q4746 (Packet.add 12 q4747 (Packet.add 22 q4748 (Packet.add 10 q4749 (Packet.add 27 q4750 (Packet.add 23 q4751 (Packet.add 12 q4752 (Packet.add 6 q4753 (Packet.add 20 q4754 (Packet.add 4 q4755 (Packet.add 26 q4756 (Packet.add 24 q4757 (Packet.add 5 q4758 (Packet.add 30 q4759 (Packet.add 6 q4760 (Packet.add 28 q4761 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 6 q4762 (Packet.add 7 q4763 (Packet.add 1 q4764 (Packet.add 9 q4765 (Packet.add 6 q4766 (Packet.add 4 q4767 (Packet.add 30 q4768 (Packet.add 7 q4769 (Packet.add 15 q4770 (Packet.add 21 q4771 (Packet.add 1 q4772 (Packet.add 13 q4773 (Packet.add 20 q4774 (Packet.add 20 q4775 (Packet.add 8 q4776 (Packet.add 12 q4777 (partial_zero s))))))))))))))))) (Packet.add 27 q4778 (Packet.add 3 q4779 (Packet.add 21 q4780 (Packet.add 28 q4781 (Packet.add 18 q4782 (Packet.add 17 q4783 (Packet.add 23 q4784 (Packet.add 24 q4785 (Packet.add 11 q4786 (Packet.add 9 q4787 (Packet.add 16 q4788 (Packet.add 20 q4789 (Packet.add 10 q4790 (Packet.add 5 q4791 (Packet.add 5 q4792 (partial_zero s)))))))))))))))))) (by decide +kernel)
lemma q4793 : Good s t4793 := Quick.move hs ready readyGate6 t4793 p816 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p823 : Good s v823 := Short.verify (d:=stride) hs stream_ok v823 [(0x864f176b8cda2722e2eb03d0c53828a37dcac6f7b3c799c40c2e00b0000000000000000000000000,group13), (0x95124f02e6d1a0530f0f8c8a94ea0620a7db69c94e70d489c20f959293a4b7481c5249ef69598554,group14), (0xe90dad42e04f9c432032cec6f28b0ee6bd3b3a8351e751bcc7f6c0d800904400014000018000000,group15), (0x20000500002c0000380300e00001d76a4c38006673baee81ae6e87248f807a0828ede2c6e5e08f7,group16), (0x43a63c80e2a6bc325872c4ce71bf80366faa249adc86e21311558b890000c34000018000000000c0,group17), (0xc00580100016005de006c343a000003cc3e269bcd092032dab2d3026e5012ec75ce671dcfdbb8a,group18), (0x3c0048000058000000000000000000000000000010004001d001600673a002f600380,group19), (0x3800440000000000003000f0679638b8d2ac2e2c8508788a930282ea38e33daf3e6bc6200,group20), (0x4000003c0000010000000012731a0010000000005000002a0000000100000000000000000080000,group21), (0x2a39ea536cf57d930e4b8a34c3f8cd288140700002d2000140001b7000200001b000400680000000,group22), (0x502064d5290e6ff4a7b7e5ede74f4a6dc21dde8e8569682d5941430830ab79b7052209d0b02bdd6,group23), (0x4c19003a0001a8187c058000400001c4000001403000c80a640529b1406,group24), (0x2ac65a3603585fe6c739cb97df0e24400110000000000b00080028f33f8f06800300c00000302800,group25), (0x498380ea90edd2090d2e3673a09e402ec0259c0ca19a55a8191ea1b11ca29ce390145edc4a5e89a3,group26), (0x7e718d6c42b24daee293b3c2972aae19c65467c51218f2d96d5baf846fc210c71f52d10d4581440c,group27), (0x381165c5e3952a5625ec00157000020008005400000000008b003800704c00047d000112b05dbd29,group28), (0xe44361b34b58b5900075bcda4ceb141730943957a136bc2b9d54bce63b9852689ea8fad8621f0a2d,group29), (0xce8b331cc6dd5d047752b43d248cd48591a0b0dd2880a006ac30f910155217b659d1b8a152bbc42,group30), (0x8311217c11ac3122fdbb58cf7f2ef3647ac90ecd64f22fa7b780722bb8b090407534e9f96a8a145,group31), (0xd001301c00d8349597c60039b0000038b53894b8586bca31506fac001040065c33c336f26567e3b8,group32), (0x320a801d00000000160014e80c8040000b82400680007415003c05000e00000000660030006000,group33), (0x6c0080040038000005100005004005000010240000040540020000880a0054005001188000400d0,group34), (0xc70007000000000c001b9413940380000807801b01800de8090000010000b00000380900120c8003,group35), (0xb8f0ad992900379c16f1215a0603d689fc008260,group36), (0x64813b0a0f668ae428bf2fa04028000000000000024d00010de9eff00000000000040003724101d,group37), (0x45daf24051028150001705e156a96e3755d618eaa29ec6617d0800c7dfcf0aa26d7942146723f2d9,group38), (0x254e3d099c12f3f2cfe44dd6d294504b1895dccaabb48d804cb597dd8008d55e1030ab82c0,group39), (0xa5b05bd1e11567cac70f1b48c35507691a6523b11f6420ae21c3c86d15da50dd3c621eb6c0550000,group40), (0x5a01c49c91c2fd3bacc8d25302c2eef37838b39872b0433156e67d34a844c9c6280b0066e8d062a,group41), (0x3dd08000000025266832c9aabb542f029ba3806574644d0cc432e636d6dc171d5ca643f43,group42), (0x549aec6dd0c36b012d90d9a89f60d637504e5ec70000000000000000038000000000000000bbf38e,group43), (0xcc65b21d6f637237b7d17688e700003de25cac36a5208a86e28b474b21534a9d675cc150e5ed8093,group44), (0x47018018bd5d222723a5e9c7b68916f36e80d8b773b4049cd091f5e0f90ca8d294d5c3937cff5c95,group45), (0xb7b981ae49212a39fbb3c69dc92403ace756a9e48efd7c41e1ac9f556ee99cb89f6b38c8849be422,group46), (0x72e97d3d288c8bb3774facc5b1a57d0049551f6a145983c7db8e98e3e93761e73375be074f6461ec,group47), (0x7409078160201d048e2dcf033d707389af7d637aa1b49be0843e907cbb6b11d2239bc0f50c8e2c4,group48), (0x2c1b6418ef4d60054008001107800033d384400f0000d015b8e0200014000280bdc000100606010,group49), (0xa86500dfab5a51cea3a7603b507409bd680d000800004aa1f13381ea01a0d576a01409b000907960,group50), (0x6fa8f80fb38f60b75a730057679b500c41ca5303b83dbcf14078f7d742cde265c2524fd6c888f911,group51), (0x6b3a2cd073edcc5f3132568d7801db60435daf2c22fd153c1941ac9d6a5a3659cdbc586ef02e5436,group52), (0xa8401e68e195d16d3aee4c70ca8606d15d70aeea5d323a8d15705466fb8a71f3ebdb422af76878b9,group53), (0x24d6243d93e441448837947a4367bc88799ee7174a2221a4971eb1409d493d56420063ed57a69f79,group54), (0x8d60b31879f0ee850cd735113f7b0bda3cab6b1de27478b90299df13533a4a9baae67508e2151217,group55), (0x182e0a2b03b6e6790bce929914e89a3b39622e,group56), (0x6f2ef7f860f576000000000000000000000000000000000000000000000000000000000000000000,group57), (0xc0000000000000000000000000000080000e00000000000005b2c000172eb91ac,group58), (0x54000000000000000000000000000000000000000000000000000000000000000000000000,group59), (0xba32c424e0a8be0ca000090da8ccf2b0e6c005001a002a00180070009,group60), (0x120000000340000000000000000e8004001c00016100010002800200018000000000004000000,group61), (0xb8000d000e00000a800d000a80300002c09060150000020000000009800800000000180000000000,group62), (0x2ae0ae756bd2c706ee000340082809bfd521402000e0cceb718008002c0e7800000000000400333,group63), (0xd89a73bb07ac0996b8f0000000000000360000000000005c80000c00000001408000000000004008,group64), (0xd8000883000000000000000b7034000030000000000e0802007012000005a7000000002a02fb9f86,group65), (0x1a0600190300105cc04f13e1d5b30000006427e2649d100e464a38838aec6e0002207ac00,group66), (0xa8000001400001302c0058180000001800002c1900000008000000500000c02800000c0266000000,group67), (0x1dd0c84c782816001014d6700b007b0000000360f5f6320c6c7056b71b578038f4c66000000003a0,group68), (0x10000122018000302c902980103a104408060000000000000002e00001e03c00000000000002000,group69), (0xc2ce04024010000998100700090240f022304c0b00405282a000013078140701b01c13365e0a0000,group70), (0x200602d0f8200c002402df74e000d00160134000040f06010035c1d20a0d811348000101ed40ae9,group71), (0x22a00280e0440ac822001c1a0380d0580d05c050234005020580470444094152ce0b8e81a205c0c,group72), (0x6011033c0505a0583ce05800b5273331202fb0c8820df1f63574e0301546501302014c8000e8e82,group73), (0x100a0a0260e81800140804417c48a07655b3cc00a83801241a000e02d80008300602a09b80e00012,group74), (0x300e0002e0650a0af5abc115bc03806b44b881206839a000110781a0100103b80f000003c1107804,group75), (0x3d50034000020460002813c07000aec00a8200701060039d000002400c0001803817003018021b,group76), (0x5bad700000e01e0b8010048087036305807180000441006980700030180e0000000280f015b07400,group77), (0x100001814070280d00000587a8e58db53307eeec5d2a3ae42a141200141000c00b001578340800e0,group78), (0x925c08813a0772101c1402414060020135cb623800120012c005c1b0640707600682000001a05009,group79), (0x9f00098026020000541803b7ed906000c019a6b048380e82af0a9a0981fb058f61c1c0002c131575,group80), (0xb01c0e83c019e19c0000e83a1008057a407030047b6647000004c0f005f63a6000181e03dc033a45,group81), (0xa001b0136aa26a4c5b6c28000481e0b8140482a014889cb80000300c00c0d80c045457f4800980a0,group82), (0x640b04c274aae00300807008044040441864b43c9c0001c600200070040b5815f03dd4c61554df0,group83), (0x38090000180c07eae26f40058360a82e05b40703c141faf48d8000701d7567838280ee19805860,group84), (0x96a8881ebe8a86f4c2b3c65a5758e97e40c000037ca09f001c0240d0341103c1956ee6dd40000000,group85), (0xcba9536a84d4dfd226546c52faae7e7bc2b23b906acf9f43911f201316f425547d15e592e7192ac8,group86)] (Packet.join (Packet.join (Packet.add 13 q4793 (Packet.add 20 q4746 (Packet.add 6 q4747 (Packet.add 11 q4748 (Packet.add 5 q4749 (Packet.add 29 q4750 (Packet.add 27 q4751 (Packet.add 6 q4752 (Packet.add 3 q4753 (Packet.add 10 q4754 (Packet.add 2 q4755 (Packet.add 13 q4756 (Packet.add 12 q4757 (Packet.add 18 q4758 (Packet.add 15 q4759 (Packet.add 3 q4760 (partial_zero s))))))))))))))))) (Packet.add 14 q4761 (Packet.add 3 q4762 (Packet.add 19 q4763 (Packet.add 16 q4764 (Packet.add 20 q4765 (Packet.add 3 q4766 (Packet.add 2 q4767 (Packet.add 15 q4768 (Packet.add 19 q4769 (Packet.add 23 q4770 (Packet.add 26 q4771 (Packet.add 16 q4772 (Packet.add 22 q4773 (Packet.add 10 q4774 (Packet.add 10 q4775 (Packet.add 4 q4776 (partial_zero s)))))))))))))))))) (Packet.join (Packet.add 6 q4777 (Packet.add 29 q4778 (Packet.add 17 q4779 (Packet.add 26 q4780 (Packet.add 14 q4781 (Packet.add 9 q4782 (Packet.add 24 q4783 (Packet.add 27 q4784 (Packet.add 12 q4785 (Packet.add 21 q4786 (Packet.add 20 q4787 (Packet.add 8 q4788 (Packet.add 10 q4789 (Packet.add 5 q4790 (Packet.add 18 q4791 (Packet.add 18 q4792 (partial_zero s))))))))))))))))) (Packet.add 29 p822 (partial_zero s)))) (by decide +kernel)
lemma q4794 : Good s t4794 := Quick.move hs ready readyGate3 t4794 p816 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4795 : Good s t4795 := Quick.move hs ready readyGate28 t4795 p192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4796 : Good s t4796 := shift hs t4796 35185479385121 0x1270074e500030005d60057d7000e00076400583a001900073000585e00130019cb0031a5001a001e96003202001a001e820032040015002305003333001a0023060032ea00010022e10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4797 : Good s t4797 := shift hs t4797 35185479385152 0x1b80074e500030007160057d7000e00086f00583a001900076400585e0013001dd70031a5001a002265003202001a001e9600320400150026be003333001a0023050032ea00010023060033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4798 : Good s t4798 := shift hs t4798 35185479385120 0x860074e5000800010e0057d700050001150057fa001c0001b800583a000900012700585e00120005e000323f0015000871003192000a000706003290000f0005af0031f40018000716003202000d0005d6003204001a00074b0032a9000700071800321e00050005f0003248000200086f00333300160007640032ea000d0007300033b6000d001db30016ab0018001dd70012d800170019cb00130d000f0022650017b80009001e960013d10013001e820017f600130022ba0017f4001b001ec00013bb0013001e7700182600140026be00235e0005002305001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
