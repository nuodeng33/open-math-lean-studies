module
public import FirstSliceBulk019M00091
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
noncomputable def rawCell11390 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6120)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9763 : ℕ := Short.expand stream stride rawCell11390
noncomputable def rawCell11391 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6122)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9764 : ℕ := Short.expand stream stride rawCell11391
noncomputable def rawCell11392 : ℕ := by
  run_tac
    let w := short (thin 10 0x2174018c26aea522b34de54cd670d3dbe1a7cac2aa578684c300a87e01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9765 : ℕ := Short.expand stream stride rawCell11392
noncomputable def rawCell11393 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4250)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9766 : ℕ := Short.expand stream stride rawCell11393
noncomputable def rawCell11394 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4252)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9767 : ℕ := Short.expand stream stride rawCell11394
noncomputable def rawCell11395 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6124)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9768 : ℕ := Short.expand stream stride rawCell11395
noncomputable def rawCell11396 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4253)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9769 : ℕ := Short.expand stream stride rawCell11396
noncomputable def rawCell11397 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6133)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9770 : ℕ := Short.expand stream stride rawCell11397
noncomputable def rawCell11398 : ℕ := by
  run_tac
    let w := short (thin 10 0x192401a6314e5402b305454c52f0d3cdd5a09dc2a22f86839300a3b601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9771 : ℕ := Short.expand stream stride rawCell11398
noncomputable def rawCell11399 : ℕ := by
  run_tac
    let w := short (thin 10 0x186801a7d14e8882b2a8054c4870d051e1a79baaa99d86845f00872601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9772 : ℕ := Short.expand stream stride rawCell11399
noncomputable def rawCell11400 : ℕ := by
  run_tac
    let w := short (thin 28 0x13f010c7a01593c0e30d0096490252388544a10520020f61f2b09f4535318ad4eb1474b828aa3450a220ab2a014d82a29a9d18604870b8a5e0f0a3c12f3754c2770984c61b7a2aa614d85133b0288be01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9773 : ℕ := Short.expand stream stride rawCell11400
noncomputable def rawCell11401 : ℕ := by
  run_tac
    let w := short (thin 40 0x758020c7a02993c0c30d0176490150b729e4710919ca1d5f440625084aa30a48182128422b106a536a5cac80620240043cc3e53d3e8ab2631509d6286970535468ac44414854029b0545753a303080603133c0c24384852f0ba99e091b0c369ff809e6ea104ee0b098c02f4550c29b05a67601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9774 : ℕ := Short.expand stream stride rawCell11401
noncomputable def rawCell11402 : ℕ := by
  run_tac
    let w := short (thin 10 0x193c01b0f94e4b82b2a3454d42b0d3cad5a7e3aaa131869e8aa0853601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9775 : ℕ := Short.expand stream stride rawCell11402
noncomputable def rawCell11403 : ℕ := by
  run_tac
    let w := short (thin 35 0x27e009d540e31e80464f036c3405992406c2dcb591c4146728284a10ac21158a9728a01880900109b0f9494fa2b098c546758aa25c14251a299110519500a5c1514b4e8c0ea158614cf0d8d86134ffc28f2b561f8ea8851e0e79ba9613b82c2630e3d1541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9776 : ℕ := Short.expand stream stride rawCell11403
noncomputable def rawCell11404 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4267)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9777 : ℕ := Short.expand stream stride rawCell11404
noncomputable def rawCell11405 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6135)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9778 : ℕ := Short.expand stream stride rawCell11405
noncomputable def rawCell11406 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6137)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9779 : ℕ := Short.expand stream stride rawCell11406
noncomputable def rawCell11407 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6170)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9780 : ℕ := Short.expand stream stride rawCell11407
noncomputable def rawCell11408 : ℕ := by
  run_tac
    let w := short (thin 10 0x18f401a0020e4fa2b298c54c2f70d0b3e1a165c2a147869e6ea084ee01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9781 : ℕ := Short.expand stream stride rawCell11408
noncomputable def rawCell11409 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4270)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9782 : ℕ := Short.expand stream stride rawCell11409
noncomputable def rawCell11410 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4272)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9783 : ℕ := Short.expand stream stride rawCell11410
noncomputable def rawCell11411 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4274)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9784 : ℕ := Short.expand stream stride rawCell11411
noncomputable def rawCell11412 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6172)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9785 : ℕ := Short.expand stream stride rawCell11412
noncomputable def rawCell11413 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6174)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9786 : ℕ := Short.expand stream stride rawCell11413
noncomputable def rawCell11414 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4276)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9787 : ℕ := Short.expand stream stride rawCell11414
noncomputable def rawCell11415 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6176)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9788 : ℕ := Short.expand stream stride rawCell11415
noncomputable def rawCell11416 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6178)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9789 : ℕ := Short.expand stream stride rawCell11416
noncomputable def rawCell11417 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6180)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9790 : ℕ := Short.expand stream stride rawCell11417
noncomputable def rawCell11418 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d5401c2114ea972b201884d4730d08061a133c2aa678686c300a7fe01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9791 : ℕ := Short.expand stream stride rawCell11418
noncomputable def rawCell11419 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4294)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9792 : ℕ := Short.expand stream stride rawCell11419
noncomputable def rawCell11420 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4296)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9793 : ℕ := Short.expand stream stride rawCell11420
noncomputable def rawCell11421 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4314)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9794 : ℕ := Short.expand stream stride rawCell11421
noncomputable def rawCell11422 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4316)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9795 : ℕ := Short.expand stream stride rawCell11422
noncomputable def rawCell11423 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6182)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9796 : ℕ := Short.expand stream stride rawCell11423
noncomputable def rawCell11424 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4437)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9797 : ℕ := Short.expand stream stride rawCell11424
noncomputable def rawCell11425 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6186)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9798 : ℕ := Short.expand stream stride rawCell11425
noncomputable def rawCell11426 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6184)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9799 : ℕ := Short.expand stream stride rawCell11426
noncomputable def rawCell11427 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4335)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9800 : ℕ := Short.expand stream stride rawCell11427
noncomputable def rawCell11428 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4351)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9801 : ℕ := Short.expand stream stride rawCell11428
noncomputable def rawCell11429 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4353)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9802 : ℕ := Short.expand stream stride rawCell11429
noncomputable def rawCell11430 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4749)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9803 : ℕ := Short.expand stream stride rawCell11430
noncomputable def rawCell11431 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4751)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9804 : ℕ := Short.expand stream stride rawCell11431
noncomputable def rawCell11432 : ℕ := by
  run_tac
    let w := short (thin 10 0x1fd4018f620e06543277884e52ead41bd5a0f9c2a23586846300a55e01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9805 : ℕ := Short.expand stream stride rawCell11432
noncomputable def rawCell11433 : ℕ := by
  run_tac
    let w := short (thin 10 0x1fc0018cc20e37b4320ca84e4bead06be1a837aaa8cf86846b0088c601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9806 : ℕ := Short.expand stream stride rawCell11433
noncomputable def rawCell11434 : ℕ := by
  run_tac
    let w := short (thin 28 0x1890110360160cc0e3f80097f502468fad4daf554c4a0f6ca4303308347b10d4d2a0764d40ad32808ded0b032a0d3bc41a32f8624beabca5d4f0d7c1306f54c3e7098f8e1bab6aa644385119f0288d601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9807 : ℕ := Short.expand stream stride rawCell11434
noncomputable def rawCell11435 : ℕ := by
  run_tac
    let w := short (thin 40 0x5e96103602a0cc0c3f80177f5014aee51cd1f5908debd3a3d466d7ac86735493b6b25f4430250836a30ac81820298943cd9483c6610b0f62109a5406c9a835a650c1bda0806541a77887465f03484d43916a8d25f54a52eab86d60981aab61a980a0dea107ce0b1f1c0356d50c88705a33e01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9808 : ℕ := Short.expand stream stride rawCell11435
noncomputable def rawCell11436 : ℕ := by
  run_tac
    let w := short (thin 10 0x20cc01b6520e64d432d3284ca4f0d03de1a093c2a3e386aadaa0910e01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9809 : ℕ := Short.expand stream stride rawCell11436
noncomputable def rawCell11437 : ℕ := by
  run_tac
    let w := short (thin 35 0x312009d600e40d804833036fe0059fd406abb955347d54237aa8daf5aafa218a8c28a06080a62509b652091984303d88466950a326a026994186f6818195059de20b197c0e52786036b0dc0d5530d4c280f786024f0886be0e837a961f382c7c70e55b541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9810 : ℕ := Short.expand stream stride rawCell11437
noncomputable def rawCell11438 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6194)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9811 : ℕ := Short.expand stream stride rawCell11438
noncomputable def rawCell11439 : ℕ := by
  run_tac
    let w := short (thin 10 0x206c01cc4a0e1984323d884c2130d14f61a2dec2a1af86a0dea087ce01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9812 : ℕ := Short.expand stream stride rawCell11439
noncomputable def rawCell11440 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6197)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9813 : ℕ := Short.expand stream stride rawCell11440
noncomputable def rawCell11441 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6199)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9814 : ℕ := Short.expand stream stride rawCell11441
noncomputable def rawCell11442 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9815 : ℕ := Short.expand stream stride rawCell11442
noncomputable def rawCell11443 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6203)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9816 : ℕ := Short.expand stream stride rawCell11443
noncomputable def rawCell11444 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d6001afa20ea8c2b206084c31f0d484d5a916aaa1b586a06aa086a601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9817 : ℕ := Short.expand stream stride rawCell11444
noncomputable def rawCell11445 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6210)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9818 : ℕ := Short.expand stream stride rawCell11445
noncomputable def rawCell11446 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6212)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9819 : ℕ := Short.expand stream stride rawCell11446
noncomputable def rawCell11447 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6214)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9820 : ℕ := Short.expand stream stride rawCell11447
noncomputable def rawCell11448 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6216)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9821 : ℕ := Short.expand stream stride rawCell11448
noncomputable def rawCell11449 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6218)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9822 : ℕ := Short.expand stream stride rawCell11449
noncomputable def rawCell11450 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6220)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9823 : ℕ := Short.expand stream stride rawCell11450
noncomputable def rawCell11451 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6222)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9824 : ℕ := Short.expand stream stride rawCell11451
noncomputable def rawCell11452 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6224)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9825 : ℕ := Short.expand stream stride rawCell11452
noncomputable def rawCell11453 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6226)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9826 : ℕ := Short.expand stream stride rawCell11453
noncomputable def rawCell11454 : ℕ := by
  run_tac
    let w := short (thin 10 0x263401a2c20e3f2432e5484cd0f0d134e1a5eac2ac1d8698a7008362a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9827 : ℕ := Short.expand stream stride rawCell11454
noncomputable def rawCell11455 : ℕ := by
  run_tac
    let w := short (thin 10 0x2414019ffa0e6cc4327e484cdbb0d2e861a269c2a084ae983b00b14e01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9828 : ℕ := Short.expand stream stride rawCell11455
noncomputable def rawCell11456 : ℕ := by
  run_tac
    let w := short (thin 28 0x28d01138a0167200e48280998d02490bad4a7b55123eafa8c4307fe8351610d120ea7a2e40b4a0809b310b1f920d72a41ae89860dbb0b9a1e0f5d0c124d384d7ab09bcde1b4c1c26fb785010952b07601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9829 : ℕ := Short.expand stream stride rawCell11456
noncomputable def rawCell11457 : ℕ := by
  run_tac
    let w := short (thin 40 0xa5502138a02a7200c48281798d01511251d217594f9a1d290d4653daca88504d45a129f043083e8351950ca49a02247d7d51883cffd0b22c210241d4745c8369410c3662083f241ae54875d1303195603311c0c6dd848d0f0bad6e09254c36ba58089a7012f560b79bc0298380df6f058212a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9830 : ℕ := Short.expand stream stride rawCell11457
noncomputable def rawCell11458 : ℕ := by
  run_tac
    let w := short (thin 10 0x272001d4620ea2e4334a084e2f70d2ba61a570c2af3786930700bede01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9831 : ℕ := Short.expand stream stride rawCell11458
noncomputable def rawCell11459 : ℕ := by
  run_tac
    let w := short (thin 35 0x51a00a5980e4e28049c803720a05a63406c44955485d553e6828a7b5acf821846540a92680891f59d462093ff4308b08449075a517202a50418d98818fc905b9520b744c0f17b8616b70d92a6135d2c28ae98615c308ae860e269c16bd582de6f0e260e01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9832 : ℕ := Short.expand stream stride rawCell11459
noncomputable def rawCell11460 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6239)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9833 : ℕ := Short.expand stream stride rawCell11460
noncomputable def rawCell11461 : ℕ := by
  run_tac
    let w := short (thin 10 0x271401923eae3ff4328b084d5770d4a461a8f8c2aba18689a700af5601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9834 : ℕ := Short.expand stream stride rawCell11461
noncomputable def rawCell11462 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6242)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9835 : ℕ := Short.expand stream stride rawCell11462
noncomputable def rawCell11463 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6244)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9836 : ℕ := Short.expand stream stride rawCell11463
noncomputable def rawCell11464 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6262)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9837 : ℕ := Short.expand stream stride rawCell11464
noncomputable def rawCell11465 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6264)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9838 : ℕ := Short.expand stream stride rawCell11465
noncomputable def rawCell11466 : ℕ := by
  run_tac
    let w := short (thin 10 0x259801cf820e46543292684d6d30d19561a311c2ab5b86895300ae9601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9839 : ℕ := Short.expand stream stride rawCell11466
noncomputable def rawCell11467 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6267)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9840 : ℕ := Short.expand stream stride rawCell11467
noncomputable def rawCell11468 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6269)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9841 : ℕ := Short.expand stream stride rawCell11468
noncomputable def rawCell11469 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6271)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9842 : ℕ := Short.expand stream stride rawCell11469
noncomputable def rawCell11470 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6285)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9843 : ℕ := Short.expand stream stride rawCell11470
noncomputable def rawCell11471 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6287)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9844 : ℕ := Short.expand stream stride rawCell11471
noncomputable def rawCell11472 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6289)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9845 : ℕ := Short.expand stream stride rawCell11472
noncomputable def rawCell11473 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6291)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9846 : ℕ := Short.expand stream stride rawCell11473
noncomputable def rawCell11474 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6293)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9847 : ℕ := Short.expand stream stride rawCell11474
noncomputable def rawCell11475 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6305)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9848 : ℕ := Short.expand stream stride rawCell11475
noncomputable def rawCell11476 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6307)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9849 : ℕ := Short.expand stream stride rawCell11476
noncomputable def rawCell11477 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6309)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9850 : ℕ := Short.expand stream stride rawCell11477
noncomputable def rawCell11478 : ℕ := by
  run_tac
    let w := short (thin 10 0x2954019486aea2143351684c8415d13daba28956a9a2ae84a550a802a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9851 : ℕ := Short.expand stream stride rawCell11478
noncomputable def rawCell11479 : ℕ := by
  run_tac
    let w := short (thin 10 0x8651aa4eae2ffd72755acdc455d3a9aba73556b200ae99b550c81aa1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9852 : ℕ := Short.expand stream stride rawCell11479
noncomputable def rawCell11480 : ℕ := by
  run_tac
    let w := short (thin 10 0x274001a96a0e42b432e3284d70f0d2d761a0ec56a254ae84c950b3b2a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9853 : ℕ := Short.expand stream stride rawCell11480
noncomputable def rawCell11481 : ℕ := by
  run_tac
    let w := short (thin 10 0x23bc01839a0e41243285684c5e70d2e7e1a5aec2a27eae84a9508992a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9854 : ℕ := Short.expand stream stride rawCell11481
noncomputable def rawCell11482 : ℕ := by
  run_tac
    let w := short (thin 10 0x26ec019e920e6d143282484d59f0d03aaba5cfc2ad3aae84fd508952a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9855 : ℕ := Short.expand stream stride rawCell11482
noncomputable def rawCell11483 : ℕ := by
  run_tac
    let w := short (thin 28 0x2ab0111480162a00e4dd8098ef0241d9ad680d0525920f14e4307a48341cd0d105ea74a940a424809b450b20920d42b41abe986159f0b8bce0f075552b9f84d6bb0984a2bb5ebc26bc1851a755289faa1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9856 : ℕ := Short.expand stream stride rawCell11483
noncomputable def rawCell11484 : ℕ := by
  run_tac
    let w := short (thin 40 0x96002114802a2a00c4dd8178ef0148f651c3b3594aca1d57040740684a00104ac821210f43005e834c9d0c83aa024b243c29c83cf490b039a1020bd469528348490c368a0841241a8568757d3032a1e0314fc0cacf8485e70b823aa9582c36b4380973f012d760b094542bd780d78305b4eaa1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9857 : ℕ := Short.expand stream stride rawCell11484
noncomputable def rawCell11485 : ℕ := by
  run_tac
    let w := short (thin 10 0x2510018c4a0e212432a2284e3530d0db61a63fc2abd786978300891aa1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9858 : ℕ := Short.expand stream stride rawCell11485
noncomputable def rawCell11486 : ℕ := by
  run_tac
    let w := short (thin 10 0x22a0018a720e4a943242484e0430d2dbe1a1b6c2a128ae97af00af0601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9859 : ℕ := Short.expand stream stride rawCell11486
noncomputable def rawCell11487 : ℕ := by
  run_tac
    let w := short (thin 28 0x3100113320169900e4540099440249bfad4f4755143eaf261d7029c8346250d2056a720bd4a479a892a50b10920d51141ac0b8620430bc6a60f5b7c1236d84d8ff099f3abb09c5667c6ad025152af5e01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9860 : ℕ := Short.expand stream stride rawCell11487
noncomputable def rawCell11488 : ℕ := by
  run_tac
    let w := short (thin 40 0x9a802133202a9900c45401794401522851d37f592dda1d23ed467a3aca80d04d20a121744309148340bd0c8bda02287d7c4c3abc5390b0c4a1040ad46417ab48f35c254a0821241aa22875817030b56031e3c0d02184a3530bab3e09179c36b878086db0131fe0b3e7542138a8cf8d5584a2a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9861 : ℕ := Short.expand stream stride rawCell11488
noncomputable def rawCell11489 : ℕ := by
  run_tac
    let w := short (thin 10 0x299001930eae20bd72479acce195d00f2ba00056a7ceae8271509f1aa1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9862 : ℕ := Short.expand stream stride rawCell11489
noncomputable def rawCell11490 : ℕ := by
  run_tac
    let w := short (thin 35 0x62000a3600e4cc804a6403715005a51006c8a1554dfd54b76828f475a8ba21802f40a2f6808a1f59930ea914e43031284502b5a105ea223cd5895281884905a88a0b605c0e70cae159f0d8bce135c3c2803cae000158adbe0e1b6c16c7f82cf9d5e04e2a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9863 : ℕ := Short.expand stream stride rawCell11490
noncomputable def rawCell11491 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4405)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9864 : ℕ := Short.expand stream stride rawCell11491
noncomputable def rawCell11492 : ℕ := by
  run_tac
    let w := short (thin 10 0x239001a6120e073432a5a84c78f0d2e5e1a11056ab9f8696bb008762a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9865 : ℕ := Short.expand stream stride rawCell11492
noncomputable def rawCell11493 : ℕ := by
  run_tac
    let w := short (thin 10 0x229001a5920e3d24320e684c5ab0d051aba5cbc2a0eaae973f00ad7601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9866 : ℕ := Short.expand stream stride rawCell11493
noncomputable def rawCell11494 : ℕ := by
  run_tac
    let w := short (thin 28 0x3140114b20166640e4520098e40253228548fb552096af287d709648353090d130ea714e40a312808f490b039a0d52d41a60cae05ab0b8f1e0f0a3552b9784c44159adbe1b1b6c26c7f8501d552ae7e01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9867 : ℕ := Short.expand stream stride rawCell11494
noncomputable def rawCell11495 : ℕ := by
  run_tac
    let w := short (thin 40 0x9b10214b202a6640c4520178e40142e251e6450950821d3e3d4647dac95c104adaa121bbd702e883443d0c89ca02412d7c50fabd2c90b261210261d4629c8346250c1e920807341aa5a874c1953446603890c0c2d584878f0baa1e0914fc36b7180972f010882ab5b7c0236d80d8ff0583aaa1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9868 : ℕ := Short.expand stream stride rawCell11495
noncomputable def rawCell11496 : ℕ := by
  run_tac
    let w := short (thin 10 0x266401943eae14e43231284e22f0d48d61a92bc2ab6f8686db00b1fe01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9869 : ℕ := Short.expand stream stride rawCell11496
noncomputable def rawCell11497 : ℕ := by
  run_tac
    let w := short (thin 35 0x62800a4200e52c80499903714805a390068b89559914154208288fb5a8ddeb810f40a27280904b59943ea94b24309848449875a0a72021894187a48181cd05a96a0b30654f11786150f0d8a7e135b8c292358624af08851aae5cbc16220aad6df0e0db601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9870 : ℕ := Short.expand stream stride rawCell11497
noncomputable def rawCell11498 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4412)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9871 : ℕ := Short.expand stream stride rawCell11498
noncomputable def rawCell11499 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6312)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9872 : ℕ := Short.expand stream stride rawCell11499
noncomputable def rawCell11500 : ℕ := by
  run_tac
    let w := short (thin 10 0x296401a096ae4b243298484ea970d1fcaba3e456a146ae972f008882a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9873 : ℕ := Short.expand stream stride rawCell11500
noncomputable def rawCell11501 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4772)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9874 : ℕ := Short.expand stream stride rawCell11501
noncomputable def rawCell11502 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4773)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9875 : ℕ := Short.expand stream stride rawCell11502
noncomputable def rawCell11503 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4774)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9876 : ℕ := Short.expand stream stride rawCell11503
noncomputable def rawCell11504 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4775)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9877 : ℕ := Short.expand stream stride rawCell11504
noncomputable def rawCell11505 : ℕ := by
  run_tac
    let w := short (thin 10 0x23840189ca0e07543280c84d9eb0d0a7e1a5b8c2ab0586968700806aa1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9878 : ℕ := Short.expand stream stride rawCell11505
noncomputable def rawCell11506 : ℕ := by
  run_tac
    let w := short (thin 28 0x2b80112100163600e4560098e1024563ad56ed050ddeaf17443021e8344e50d24520702f40a2f6808c9d0b03aa0d40641a248ae16bf0bb3d60f543c1229f84d6e309ab3e1b179c26b8785011d52ac1601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9879 : ℕ := Short.expand stream stride rawCell11506
noncomputable def rawCell11507 : ℕ := by
  run_tac
    let w := short (thin 40 0x9aa02121002a3600c4560178e101511851cac7590d5ebda10406b7684a56504ce82124ea430a1e8356510cb942021bbd7c2e883c43d0b09ca1048a40605e8345ed0c193a0807541a80c874491532fa603664c0cb5f8499eb0b8482a9673c36160a8853f012dc60b567c022f380d70f05823aa1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9880 : ℕ := Short.expand stream stride rawCell11507
noncomputable def rawCell11508 : ℕ := by
  run_tac
    let w := short (thin 10 0x2360018ba20e02f4322f684c3a55d0b561a1e3c2aacf8685e700ae1e01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9881 : ℕ := Short.expand stream stride rawCell11508
noncomputable def rawCell11509 : ℕ := by
  run_tac
    let w := short (thin 35 0x57000a7f40e4840048d803715805a38406c461552b1d54357aa96ed0aa7521859440ae508086ef598ba20910f4302728452290a017a0217b41864e8181d505a0320b12454e1d2ae02415db39e130b05682d586078f08aa1e0e14fc16b7182d59f0e0bce01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9882 : ℕ := Short.expand stream stride rawCell11509
noncomputable def rawCell11510 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4782)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9883 : ℕ := Short.expand stream stride rawCell11510
noncomputable def rawCell11511 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6314)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9884 : ℕ := Short.expand stream stride rawCell11511
noncomputable def rawCell11512 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6338)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9885 : ℕ := Short.expand stream stride rawCell11512
noncomputable def rawCell11513 : ℕ := by
  run_tac
    let w := short (thin 10 0x2420018ddeae10f43227284d8170d44661a890c2aa8786853f00adc601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9886 : ℕ := Short.expand stream stride rawCell11513
noncomputable def rawCell11514 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4800)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9887 : ℕ := Short.expand stream stride rawCell11514
noncomputable def rawCell11515 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4802)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9888 : ℕ := Short.expand stream stride rawCell11515
noncomputable def rawCell11516 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4820)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9889 : ℕ := Short.expand stream stride rawCell11516
noncomputable def rawCell11517 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6340)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9890 : ℕ := Short.expand stream stride rawCell11517
noncomputable def rawCell11518 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4822)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9891 : ℕ := Short.expand stream stride rawCell11518
noncomputable def rawCell11519 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6342)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9892 : ℕ := Short.expand stream stride rawCell11519
noncomputable def rawCell11520 : ℕ := by
  run_tac
    let w := short (thin 10 0x27f401a7520e594432e5084c5a55d2fa61a664c2a120ae99cf008582a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9893 : ℕ := Short.expand stream stride rawCell11520
noncomputable def rawCell11521 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4893)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9894 : ℕ := Short.expand stream stride rawCell11521
noncomputable def rawCell11522 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4895)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9895 : ℕ := Short.expand stream stride rawCell11522
noncomputable def rawCell11523 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6344)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9896 : ℕ := Short.expand stream stride rawCell11523
noncomputable def rawCell11524 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6346)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9897 : ℕ := Short.expand stream stride rawCell11524
noncomputable def rawCell11525 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6350)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9898 : ℕ := Short.expand stream stride rawCell11525
noncomputable def rawCell11526 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6354)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9899 : ℕ := Short.expand stream stride rawCell11526
noncomputable def rawCell11527 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6352)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9900 : ℕ := Short.expand stream stride rawCell11527
noncomputable def rawCell11528 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6356)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9901 : ℕ := Short.expand stream stride rawCell11528
noncomputable def rawCell11529 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6358)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9902 : ℕ := Short.expand stream stride rawCell11529
noncomputable def rawCell11530 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6372)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9903 : ℕ := Short.expand stream stride rawCell11530
noncomputable def rawCell11531 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6374)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9904 : ℕ := Short.expand stream stride rawCell11531
noncomputable def rawCell11532 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6376)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9905 : ℕ := Short.expand stream stride rawCell11532
noncomputable def rawCell11533 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6393)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9906 : ℕ := Short.expand stream stride rawCell11533
private noncomputable def wireM92R28S0 : ℕ × ℕ := ⟨(v943 + ((v944 + ((t3842 + ((t3844 + ((v945 + ((v408 + ((v949 + ((v411 + ((v950 + ((v951 + ((v967 + ((v412 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t9763 + ((t9764 + ((t9766 + ((t9767 + ((t9768 + ((t9769 + ((t9770 + ((t9777 + ((t9778 + ((t9779 + ((t9780 + ((t9782 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM92R28S0 : Bundle.Follows s 35184372088832 wireM92R28S0.1 wireM92R28S0.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM92R28S1 : ℕ × ℕ := ⟨(v413 + ((v414 + ((v968 + ((v969 + ((v415 + ((v970 + ((v971 + ((v972 + ((v423 + ((v424 + ((v433 + ((v434 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t9783 + ((t9784 + ((t9785 + ((t9786 + ((t9787 + ((t9788 + ((t9789 + ((t9790 + ((t9792 + ((t9793 + ((t9794 + ((t9795 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM92R28S1 : Bundle.Follows s 35184372088832 wireM92R28S1.1 wireM92R28S1.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM92R28S2 : ℕ × ℕ := ⟨(v973 + ((v468 + ((v975 + ((v974 + ((v443 + ((v451 + ((v452 + ((v563 + ((v564 + ((v976 + ((v977 + ((v978 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t9796 + ((t9797 + ((t9798 + ((t9799 + ((t9800 + ((t9801 + ((t9802 + ((t9803 + ((t9804 + ((t9811 + ((t9813 + ((t9814 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM92R28S2 : Bundle.Follows s 35184372088832 wireM92R28S2.1 wireM92R28S2.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM92R28S3 : ℕ × ℕ := ⟨(v979 + ((v980 + ((v983 + ((v984 + ((v985 + ((v986 + ((v987 + ((v988 + ((v989 + ((v990 + ((v991 + ((v994 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t9815 + ((t9816 + ((t9818 + ((t9819 + ((t9820 + ((t9821 + ((t9822 + ((t9823 + ((t9824 + ((t9825 + ((t9826 + ((t9833 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM92R28S3 : Bundle.Follows s 35184372088832 wireM92R28S3.1 wireM92R28S3.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM92R28S4 : ℕ × ℕ := ⟨(v995 + ((v996 + ((v1005 + ((v1006 + ((v1007 + ((v1008 + ((v1009 + ((v1016 + ((v1017 + ((v1018 + ((v1019 + ((v1020 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t9835 + ((t9836 + ((t9837 + ((t9838 + ((t9840 + ((t9841 + ((t9842 + ((t9843 + ((t9844 + ((t9845 + ((t9846 + ((t9847 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM92R28S4 : Bundle.Follows s 35184372088832 wireM92R28S4.1 wireM92R28S4.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM92R28S5 : ℕ × ℕ := ⟨(v1026 + ((v1027 + ((v1028 + ((t3947 + ((t3954 + ((v1029 + ((t4200 + ((t4201 + ((t4202 + ((v572 + ((v573 + ((v1030 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t9848 + ((t9849 + ((t9850 + ((t9864 + ((t9871 + ((t9872 + ((t9874 + ((t9875 + ((t9876 + ((t9877 + ((t9883 + ((t9884 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM92R28S5 : Bundle.Follows s 35184372088832 wireM92R28S5.1 wireM92R28S5.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM92R28S6 : ℕ × ℕ := ⟨(v1037 + ((v581 + ((v582 + ((v590 + ((v1038 + ((v591 + ((v1039 + ((v604 + ((v605 + ((v1040 + ((v1041 + ((v1043 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t9885 + ((t9887 + ((t9888 + ((t9889 + ((t9890 + ((t9891 + ((t9892 + ((t9894 + ((t9895 + ((t9896 + ((t9897 + ((t9898 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM92R28S6 : Bundle.Follows s 35184372088832 wireM92R28S6.1 wireM92R28S6.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM92R28S7 : ℕ × ℕ := ⟨(v1045 + ((v1044 + ((v1046 + ((v1047 + ((v1051 + ((v1052 + ((v1053 + ((v1060 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t9899 + ((t9900 + ((t9901 + ((t9902 + ((t9903 + ((t9904 + ((t9905 + ((t9906 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM92R28S7 : Bundle.Follows s 35184372088832 wireM92R28S7.1 wireM92R28S7.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

lemma q9763 : Good s t9763 := Bundle.recover ready fiveMask_ok wiredM92R28S0 0 (by decide) t9763 p943 (by decide +kernel) (by decide +kernel)
lemma q9764 : Good s t9764 := Bundle.recover ready fiveMask_ok wiredM92R28S0 5 (by decide) t9764 p944 (by decide +kernel) (by decide +kernel)
noncomputable def cells177 : List ℕ := [rawCell11328, rawCell11329, rawCell11330, rawCell11331, rawCell11332, rawCell11333, rawCell11334, rawCell11335, rawCell11336, rawCell11337, rawCell11338, rawCell11339, rawCell11340, rawCell11341, rawCell11342, rawCell11343, rawCell11344, rawCell11345, rawCell11346, rawCell11347, rawCell11348, rawCell11349, rawCell11350, rawCell11351, rawCell11352, rawCell11353, rawCell11354, rawCell11355, rawCell11356, rawCell11357, rawCell11358, rawCell11359, rawCell11360, rawCell11361, rawCell11362, rawCell11363, rawCell11364, rawCell11365, rawCell11366, rawCell11367, rawCell11368, rawCell11369, rawCell11370, rawCell11371, rawCell11372, rawCell11373, rawCell11374, rawCell11375, rawCell11376, rawCell11377, rawCell11378, rawCell11379, rawCell11380, rawCell11381, rawCell11382, rawCell11383, rawCell11384, rawCell11385, rawCell11386, rawCell11387, rawCell11388, rawCell11389, rawCell11390, rawCell11391]
noncomputable def group177 : Short.Bucket s stream stride := ⟨cells177,by decide +kernel,directPush (x:=rawCell11328) (by decide +kernel) q9701 (directPush (x:=rawCell11329) (by decide +kernel) q9702 (directPush (x:=rawCell11330) (by decide +kernel) q9703 (directPush (x:=rawCell11331) (by decide +kernel) q9704 (directPush (x:=rawCell11332) (by decide +kernel) q9705 (directPush (x:=rawCell11333) (by decide +kernel) q9706 (directPush (x:=rawCell11334) (by decide +kernel) q9707 (directPush (x:=rawCell11335) (by decide +kernel) q9708 (directPush (x:=rawCell11336) (by decide +kernel) q9709 (directPush (x:=rawCell11337) (by decide +kernel) q9710 (directPush (x:=rawCell11338) (by decide +kernel) q9711 (directPush (x:=rawCell11339) (by decide +kernel) q9712 (directPush (x:=rawCell11340) (by decide +kernel) q9713 (directPush (x:=rawCell11341) (by decide +kernel) q9714 (directPush (x:=rawCell11342) (by decide +kernel) q9715 (directPush (x:=rawCell11343) (by decide +kernel) q9716 (directPush (x:=rawCell11344) (by decide +kernel) q9717 (directPush (x:=rawCell11345) (by decide +kernel) q9718 (directPush (x:=rawCell11346) (by decide +kernel) q9719 (directPush (x:=rawCell11347) (by decide +kernel) q9720 (directPush (x:=rawCell11348) (by decide +kernel) q9721 (directPush (x:=rawCell11349) (by decide +kernel) q9722 (directPush (x:=rawCell11350) (by decide +kernel) q9723 (directPush (x:=rawCell11351) (by decide +kernel) q9724 (directPush (x:=rawCell11352) (by decide +kernel) q9725 (directPush (x:=rawCell11353) (by decide +kernel) q9726 (directPush (x:=rawCell11354) (by decide +kernel) q9727 (directPush (x:=rawCell11355) (by decide +kernel) q9728 (directPush (x:=rawCell11356) (by decide +kernel) q9729 (directPush (x:=rawCell11357) (by decide +kernel) q9730 (directPush (x:=rawCell11358) (by decide +kernel) q9731 (directPush (x:=rawCell11359) (by decide +kernel) q9732 (directPush (x:=rawCell11360) (by decide +kernel) q9733 (directPush (x:=rawCell11361) (by decide +kernel) q9734 (directPush (x:=rawCell11362) (by decide +kernel) q9735 (directPush (x:=rawCell11363) (by decide +kernel) q9736 (directPush (x:=rawCell11364) (by decide +kernel) q9737 (directPush (x:=rawCell11365) (by decide +kernel) q9738 (directPush (x:=rawCell11366) (by decide +kernel) q9739 (directPush (x:=rawCell11367) (by decide +kernel) q9740 (directPush (x:=rawCell11368) (by decide +kernel) q9741 (directPush (x:=rawCell11369) (by decide +kernel) q9742 (directPush (x:=rawCell11370) (by decide +kernel) q9743 (directPush (x:=rawCell11371) (by decide +kernel) q9744 (directPush (x:=rawCell11372) (by decide +kernel) q9745 (directPush (x:=rawCell11373) (by decide +kernel) q9746 (directPush (x:=rawCell11374) (by decide +kernel) q9747 (directPush (x:=rawCell11375) (by decide +kernel) q9748 (directPush (x:=rawCell11376) (by decide +kernel) q9749 (directPush (x:=rawCell11377) (by decide +kernel) q9750 (directPush (x:=rawCell11378) (by decide +kernel) q9751 (directPush (x:=rawCell11379) (by decide +kernel) q9752 (directPush (x:=rawCell11380) (by decide +kernel) q9753 (directPush (x:=rawCell11381) (by decide +kernel) q9754 (directPush (x:=rawCell11382) (by decide +kernel) q9755 (directPush (x:=rawCell11383) (by decide +kernel) q9756 (directPush (x:=rawCell11384) (by decide +kernel) q9757 (directPush (x:=rawCell11385) (by decide +kernel) q9758 (directPush (x:=rawCell11386) (by decide +kernel) q9759 (directPush (x:=rawCell11387) (by decide +kernel) q9760 (directPush (x:=rawCell11388) (by decide +kernel) q9761 (directPush (x:=rawCell11389) (by decide +kernel) q9762 (directPush (x:=rawCell11390) (by decide +kernel) q9763 (directPush (x:=rawCell11391) (by decide +kernel) q9764 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q9765 : Good s t9765 := shift hs t9765 35254165372928 0x85d0074e50003002cb20057d7000e001fe900583a001900200600585e001300647f0031a5001a0068dd003202001a0068f00032040015006651003333001a0062560032ea00010066350033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9766 : Good s t9766 := Bundle.recover ready fiveMask_ok wiredM92R28S0 10 (by decide) t9766 q3842 (by decide +kernel) (by decide +kernel)
lemma q9767 : Good s t9767 := Bundle.recover ready fiveMask_ok wiredM92R28S0 15 (by decide) t9767 q3844 (by decide +kernel) (by decide +kernel)
lemma q9768 : Good s t9768 := Bundle.recover ready fiveMask_ok wiredM92R28S0 20 (by decide) t9768 p945 (by decide +kernel) (by decide +kernel)
lemma q9769 : Good s t9769 := Bundle.recover ready fiveMask_ok wiredM92R28S0 25 (by decide) t9769 p408 (by decide +kernel) (by decide +kernel)
lemma q9770 : Good s t9770 := Bundle.recover ready fiveMask_ok wiredM92R28S0 30 (by decide) t9770 p949 (by decide +kernel) (by decide +kernel)
lemma q9771 : Good s t9771 := shift hs t9771 35254166355969 0x6490074e50003001a5d0057d7000e001ad700583a0019001dc100585e00130062710031a5001a005df6003202001a0061c3003204001500623d003333001a00620a0032ea000100659c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9772 : Good s t9772 := shift hs t9772 35254166356000 0x61a0074e50003001a910057d7000e001e1f00583a0019001ad700585e00130062470031a5001a0061c9003202001a005df600320400150065f4003333001a00623d0032ea000100620a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9773 : Good s t9773 := shift hs t9773 35254166355968 0x13f0074e5000800063d0057d7000500064f0057fa001c00061a00583a000900064900585e001200297e00323f001500218a003192000a002462003290000f001bb60031f40018001a91003202000d001a5d003204001a001f6d0032a90007001a4f00321e0005001ab10032480002001e1f0033330016001ad70032ea000d001dc10033b6000d00660e0016ab00180062470012d8001700627100130d000f0061c90017b80009005df60013d100130061c30017f600130061be0017f4001b005dfd0013bb00130061cc00182600140065f400235e000500623d001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9774 : Good s t9774 := shift hs t9774 35254166355968 0x75800587b001000063d0057d7000a00064f0057fa001800061a00583a001700064900585e000a00132700349f000700297e00323f001200239b0031ac001d0026560031a8000300218a00319200120020230031cd00090020920031ba0012001dd90031a60018001dcc0031a5000d00202e0031db001900206e0031f90002002462003290001e001bb60031f4000f001a910032020016001a5d0032040010001f6d0032a90003001a4f00321e000d001ab10032480018001e1f0033330008001ad70032ea000d001dc10033b6001d00660e0016ab000600622600127c00030062590012fc00060062470012d8001200627100130d0017006659001a5b00090062d60015e2001b006625001a890002005df60013d100020061c30017f6000b0061be0017f40001005dfd0013bb00030061cc001826000b0065f400235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9775 : Good s t9775 := shift hs t9775 35254166356992 0x64f0074e50003001bb60057d7000e001a4f00583a0019001ab100585e00130066300031a5001a005df0003202001a005e3e00320400150061be003333001a005dfd0032ea00010061cc0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9776 : Good s t9776 := shift hs t9776 35254166355968 0x13f0074e500020007550057e4001c00063d0057d7000400064f0057fa001b00061a00583a001600064900585e000d00132700349f001500297e00323f000a00239b0031ac000a00218a0031920015001dd90031a6001800202e0031db000500206e0031f900020024620032900013001bb60031f40009001a910032020018001a5d0032040011001f6d0032a90014001a4f00321e0002001ab1003248000c001e1f0033330006001ad70032ea000b001dc10033b6000b00660e0016ab00070066300016fc0018006659001a5b001b0062d60015e20013006625001a890014005df000139a0018005e3e00139700110061c90017b8000e005df60013d1000b0061c30017f6000b0061be0017f4001c005dfd0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9777 : Good s t9777 := Bundle.recover ready fiveMask_ok wiredM92R28S0 35 (by decide) t9777 p411 (by decide +kernel) (by decide +kernel)
lemma q9778 : Good s t9778 := Bundle.recover ready fiveMask_ok wiredM92R28S0 40 (by decide) t9778 p950 (by decide +kernel) (by decide +kernel)
lemma q9779 : Good s t9779 := Bundle.recover ready fiveMask_ok wiredM92R28S0 45 (by decide) t9779 p951 (by decide +kernel) (by decide +kernel)
lemma q9780 : Good s t9780 := Bundle.recover ready fiveMask_ok wiredM92R28S0 50 (by decide) t9780 p967 (by decide +kernel) (by decide +kernel)
lemma q9781 : Good s t9781 := shift hs t9781 35254166388736 0x63d0074e500030024620057d7000e001a9100583a0019001a5d00585e00130061e30031a5001a00628d003202001a00628b00320400150061c9003333001a005df60032ea00010061c30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9782 : Good s t9782 := Bundle.recover ready fiveMask_ok wiredM92R28S0 55 (by decide) t9782 p412 (by decide +kernel) (by decide +kernel)
lemma q9783 : Good s t9783 := Bundle.recover ready fiveMask_ok wiredM92R28S1 0 (by decide) t9783 p413 (by decide +kernel) (by decide +kernel)
lemma q9784 : Good s t9784 := Bundle.recover ready fiveMask_ok wiredM92R28S1 5 (by decide) t9784 p414 (by decide +kernel) (by decide +kernel)
lemma q9785 : Good s t9785 := Bundle.recover ready fiveMask_ok wiredM92R28S1 10 (by decide) t9785 p968 (by decide +kernel) (by decide +kernel)
lemma q9786 : Good s t9786 := Bundle.recover ready fiveMask_ok wiredM92R28S1 15 (by decide) t9786 p969 (by decide +kernel) (by decide +kernel)
lemma q9787 : Good s t9787 := Bundle.recover ready fiveMask_ok wiredM92R28S1 20 (by decide) t9787 p415 (by decide +kernel) (by decide +kernel)
lemma q9788 : Good s t9788 := Bundle.recover ready fiveMask_ok wiredM92R28S1 25 (by decide) t9788 p970 (by decide +kernel) (by decide +kernel)
lemma q9789 : Good s t9789 := Bundle.recover ready fiveMask_ok wiredM92R28S1 30 (by decide) t9789 p971 (by decide +kernel) (by decide +kernel)
lemma q9790 : Good s t9790 := Bundle.recover ready fiveMask_ok wiredM92R28S1 35 (by decide) t9790 p972 (by decide +kernel) (by decide +kernel)
lemma q9791 : Good s t9791 := shift hs t9791 35254167404544 0x7550074e50003001dd90057d7000e00202e00583a001900206e00585e00130066420031a5001a006226003202001a0062590032040015006659003333001a0062d60032ea00010066250033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9792 : Good s t9792 := Bundle.recover ready fiveMask_ok wiredM92R28S1 40 (by decide) t9792 p423 (by decide +kernel) (by decide +kernel)
lemma q9793 : Good s t9793 := Bundle.recover ready fiveMask_ok wiredM92R28S1 45 (by decide) t9793 p424 (by decide +kernel) (by decide +kernel)
lemma q9794 : Good s t9794 := Bundle.recover ready fiveMask_ok wiredM92R28S1 50 (by decide) t9794 p433 (by decide +kernel) (by decide +kernel)
lemma q9795 : Good s t9795 := Bundle.recover ready fiveMask_ok wiredM92R28S1 55 (by decide) t9795 p434 (by decide +kernel) (by decide +kernel)
lemma q9796 : Good s t9796 := Bundle.recover ready fiveMask_ok wiredM92R28S2 0 (by decide) t9796 p973 (by decide +kernel) (by decide +kernel)
lemma q9797 : Good s t9797 := Bundle.recover ready fiveMask_ok wiredM92R28S2 5 (by decide) t9797 p468 (by decide +kernel) (by decide +kernel)
lemma q9798 : Good s t9798 := Bundle.recover ready fiveMask_ok wiredM92R28S2 10 (by decide) t9798 p975 (by decide +kernel) (by decide +kernel)
lemma q9799 : Good s t9799 := Bundle.recover ready fiveMask_ok wiredM92R28S2 15 (by decide) t9799 p974 (by decide +kernel) (by decide +kernel)
lemma q9800 : Good s t9800 := Bundle.recover ready fiveMask_ok wiredM92R28S2 20 (by decide) t9800 p443 (by decide +kernel) (by decide +kernel)
lemma q9801 : Good s t9801 := Bundle.recover ready fiveMask_ok wiredM92R28S2 25 (by decide) t9801 p451 (by decide +kernel) (by decide +kernel)
lemma q9802 : Good s t9802 := Bundle.recover ready fiveMask_ok wiredM92R28S2 30 (by decide) t9802 p452 (by decide +kernel) (by decide +kernel)
lemma q9803 : Good s t9803 := Bundle.recover ready fiveMask_ok wiredM92R28S2 35 (by decide) t9803 p563 (by decide +kernel) (by decide +kernel)
lemma q9804 : Good s t9804 := Bundle.recover ready fiveMask_ok wiredM92R28S2 40 (by decide) t9804 p564 (by decide +kernel) (by decide +kernel)
lemma q9805 : Good s t9805 := shift hs t9805 35254198861825 0x7f50074e5000300224e0057d7000e0020c700583a001900241e00585e0013005fa60031a5001a005e92003202001a00621f0032040015006240003333001a00623e0032ea00010065d10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9806 : Good s t9806 := shift hs t9806 35254198861856 0x7f00074e500030021fa0057d7000e0023dd00583a00190020c700585e0013005f8a0031a5001a0061fd003202001a005e92003204001500658d003333001a0062400032ea000100623e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9807 : Good s t9807 := shift hs t9807 35254198861824 0x1890074e5000800081b0057d700050008330057fa001c0007f000583a00090007f500585e0012002e7500323f0015002e99003192000a0029eb003290000f00272c0031f400180021fa003202000d00224e003204001a002a070032a900070026af00321e00050026fb00324800020023dd00333300160020c70032ea000d00241e0033b6000d0062bd0016ab0018005f8a0012d80017005fa600130d000f0061fd0017b80009005e920013d1001300621f0017f600130063170017f4001b0061110013bb0013006347001826001400658d00235e0005006240001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9808 : Good s t9808 := shift hs t9808 35254198861824 0xb2a00587b001000081b0057d7000a0008330057fa00180007f000583a00170007f500585e000a001b0e00349f0007002e7500323f0012002c490031ac001d002ed10031a80003002e990031920012002cca0031cd0009002da40031ba00120026560031a6001800218a0031a5000d0020230031db00190020920031f900020029eb003290001e00272c0031f4000f0021fa003202001600224e0032040010002a070032a900030026af00321e000d0026fb00324800180023dd00333300080020c70032ea000d00241e0033b6001d0062bd0016ab0006005f6400127c0003005f710012fc0006005f8a0012d80012005fa600130d0017006200001a5b0009005e750015e2001b0061fa001a890002005e920013d1000200621f0017f6000b0063170017f400010061110013bb0003006347001826000b00658d00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9809 : Good s t9809 := shift hs t9809 35254198862848 0x8330074e5000300272c0057d7000e0026af00583a00190026fb00585e00130063b90031a5001a0061a1003202001a0061b90032040015006317003333001a0061110032ea00010063470033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9810 : Good s t9810 := shift hs t9810 35254198861824 0x1890074e500020007580057e4001c00081b0057d700040008330057fa001b0007f000583a00160007f500585e000d001b0e00349f0015002e7500323f000a002c490031ac000a002e9900319200150026560031a600180020230031db00050020920031f900020029eb003290001300272c0031f400090021fa003202001800224e0032040011002a070032a900140026af00321e00020026fb003248000c0023dd00333300060020c70032ea000b00241e0033b6000b0062bd0016ab00070063b90016fc0018006200001a5b001b005e750015e200130061fa001a8900140061a100139a00180061b900139700110061fd0017b8000e005e920013d1000b00621f0017f6000b0063170017f4001c0061110013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9811 : Good s t9811 := Bundle.recover ready fiveMask_ok wiredM92R28S2 45 (by decide) t9811 p976 (by decide +kernel) (by decide +kernel)
lemma q9812 : Good s t9812 := shift hs t9812 35254198894592 0x81b0074e500030029eb0057d7000e0021fa00583a001900224e00585e00130061aa0031a5001a0063c4003202001a00640400320400150061fd003333001a005e920032ea000100621f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9813 : Good s t9813 := Bundle.recover ready fiveMask_ok wiredM92R28S2 50 (by decide) t9813 p977 (by decide +kernel) (by decide +kernel)
lemma q9814 : Good s t9814 := Bundle.recover ready fiveMask_ok wiredM92R28S2 55 (by decide) t9814 p978 (by decide +kernel) (by decide +kernel)
lemma q9815 : Good s t9815 := Bundle.recover ready fiveMask_ok wiredM92R28S3 0 (by decide) t9815 p979 (by decide +kernel) (by decide +kernel)
lemma q9816 : Good s t9816 := Bundle.recover ready fiveMask_ok wiredM92R28S3 5 (by decide) t9816 p980 (by decide +kernel) (by decide +kernel)
lemma q9817 : Good s t9817 := shift hs t9817 35254199910400 0x7580074e500030026560057d7000e00202300583a001900209200585e00130061ed0031a5001a005f64003202001a005f710032040015006200003333001a005e750032ea00010061fa0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9818 : Good s t9818 := Bundle.recover ready fiveMask_ok wiredM92R28S3 10 (by decide) t9818 p983 (by decide +kernel) (by decide +kernel)
lemma q9819 : Good s t9819 := Bundle.recover ready fiveMask_ok wiredM92R28S3 15 (by decide) t9819 p984 (by decide +kernel) (by decide +kernel)
lemma q9820 : Good s t9820 := Bundle.recover ready fiveMask_ok wiredM92R28S3 20 (by decide) t9820 p985 (by decide +kernel) (by decide +kernel)
lemma q9821 : Good s t9821 := Bundle.recover ready fiveMask_ok wiredM92R28S3 25 (by decide) t9821 p986 (by decide +kernel) (by decide +kernel)
lemma q9822 : Good s t9822 := Bundle.recover ready fiveMask_ok wiredM92R28S3 30 (by decide) t9822 p987 (by decide +kernel) (by decide +kernel)
lemma q9823 : Good s t9823 := Bundle.recover ready fiveMask_ok wiredM92R28S3 35 (by decide) t9823 p988 (by decide +kernel) (by decide +kernel)
lemma q9824 : Good s t9824 := Bundle.recover ready fiveMask_ok wiredM92R28S3 40 (by decide) t9824 p989 (by decide +kernel) (by decide +kernel)
lemma q9825 : Good s t9825 := Bundle.recover ready fiveMask_ok wiredM92R28S3 45 (by decide) t9825 p990 (by decide +kernel) (by decide +kernel)
lemma q9826 : Good s t9826 := Bundle.recover ready fiveMask_ok wiredM92R28S3 50 (by decide) t9826 p991 (by decide +kernel) (by decide +kernel)
lemma q9827 : Good s t9827 := shift hs t9827 35255239049217 0x98d0074e500030024ba0057d7000e00245400583a001900278c00585e00130064690031a5001a00638f003202001a0067100032040015006734003333001a00674f0032ea0001006c5d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9828 : Good s t9828 := shift hs t9828 35255239049248 0x9050074e500030024610057d7000e00272e00583a001900245400585e00130064940031a5001a0066f6003202001a00638f0032040015006c33003333001a0067340032ea000100674f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def cells178 : List ℕ := [rawCell11392, rawCell11393, rawCell11394, rawCell11395, rawCell11396, rawCell11397, rawCell11398, rawCell11399, rawCell11400, rawCell11401, rawCell11402, rawCell11403, rawCell11404, rawCell11405, rawCell11406, rawCell11407, rawCell11408, rawCell11409, rawCell11410, rawCell11411, rawCell11412, rawCell11413, rawCell11414, rawCell11415, rawCell11416, rawCell11417, rawCell11418, rawCell11419, rawCell11420, rawCell11421, rawCell11422, rawCell11423, rawCell11424, rawCell11425, rawCell11426, rawCell11427, rawCell11428, rawCell11429, rawCell11430, rawCell11431, rawCell11432, rawCell11433, rawCell11434, rawCell11435, rawCell11436, rawCell11437, rawCell11438, rawCell11439, rawCell11440, rawCell11441, rawCell11442, rawCell11443, rawCell11444, rawCell11445, rawCell11446, rawCell11447, rawCell11448, rawCell11449, rawCell11450, rawCell11451, rawCell11452, rawCell11453, rawCell11454, rawCell11455]
noncomputable def group178 : Short.Bucket s stream stride := ⟨cells178,by decide +kernel,directPush (x:=rawCell11392) (by decide +kernel) q9765 (directPush (x:=rawCell11393) (by decide +kernel) q9766 (directPush (x:=rawCell11394) (by decide +kernel) q9767 (directPush (x:=rawCell11395) (by decide +kernel) q9768 (directPush (x:=rawCell11396) (by decide +kernel) q9769 (directPush (x:=rawCell11397) (by decide +kernel) q9770 (directPush (x:=rawCell11398) (by decide +kernel) q9771 (directPush (x:=rawCell11399) (by decide +kernel) q9772 (directPush (x:=rawCell11400) (by decide +kernel) q9773 (directPush (x:=rawCell11401) (by decide +kernel) q9774 (directPush (x:=rawCell11402) (by decide +kernel) q9775 (directPush (x:=rawCell11403) (by decide +kernel) q9776 (directPush (x:=rawCell11404) (by decide +kernel) q9777 (directPush (x:=rawCell11405) (by decide +kernel) q9778 (directPush (x:=rawCell11406) (by decide +kernel) q9779 (directPush (x:=rawCell11407) (by decide +kernel) q9780 (directPush (x:=rawCell11408) (by decide +kernel) q9781 (directPush (x:=rawCell11409) (by decide +kernel) q9782 (directPush (x:=rawCell11410) (by decide +kernel) q9783 (directPush (x:=rawCell11411) (by decide +kernel) q9784 (directPush (x:=rawCell11412) (by decide +kernel) q9785 (directPush (x:=rawCell11413) (by decide +kernel) q9786 (directPush (x:=rawCell11414) (by decide +kernel) q9787 (directPush (x:=rawCell11415) (by decide +kernel) q9788 (directPush (x:=rawCell11416) (by decide +kernel) q9789 (directPush (x:=rawCell11417) (by decide +kernel) q9790 (directPush (x:=rawCell11418) (by decide +kernel) q9791 (directPush (x:=rawCell11419) (by decide +kernel) q9792 (directPush (x:=rawCell11420) (by decide +kernel) q9793 (directPush (x:=rawCell11421) (by decide +kernel) q9794 (directPush (x:=rawCell11422) (by decide +kernel) q9795 (directPush (x:=rawCell11423) (by decide +kernel) q9796 (directPush (x:=rawCell11424) (by decide +kernel) q9797 (directPush (x:=rawCell11425) (by decide +kernel) q9798 (directPush (x:=rawCell11426) (by decide +kernel) q9799 (directPush (x:=rawCell11427) (by decide +kernel) q9800 (directPush (x:=rawCell11428) (by decide +kernel) q9801 (directPush (x:=rawCell11429) (by decide +kernel) q9802 (directPush (x:=rawCell11430) (by decide +kernel) q9803 (directPush (x:=rawCell11431) (by decide +kernel) q9804 (directPush (x:=rawCell11432) (by decide +kernel) q9805 (directPush (x:=rawCell11433) (by decide +kernel) q9806 (directPush (x:=rawCell11434) (by decide +kernel) q9807 (directPush (x:=rawCell11435) (by decide +kernel) q9808 (directPush (x:=rawCell11436) (by decide +kernel) q9809 (directPush (x:=rawCell11437) (by decide +kernel) q9810 (directPush (x:=rawCell11438) (by decide +kernel) q9811 (directPush (x:=rawCell11439) (by decide +kernel) q9812 (directPush (x:=rawCell11440) (by decide +kernel) q9813 (directPush (x:=rawCell11441) (by decide +kernel) q9814 (directPush (x:=rawCell11442) (by decide +kernel) q9815 (directPush (x:=rawCell11443) (by decide +kernel) q9816 (directPush (x:=rawCell11444) (by decide +kernel) q9817 (directPush (x:=rawCell11445) (by decide +kernel) q9818 (directPush (x:=rawCell11446) (by decide +kernel) q9819 (directPush (x:=rawCell11447) (by decide +kernel) q9820 (directPush (x:=rawCell11448) (by decide +kernel) q9821 (directPush (x:=rawCell11449) (by decide +kernel) q9822 (directPush (x:=rawCell11450) (by decide +kernel) q9823 (directPush (x:=rawCell11451) (by decide +kernel) q9824 (directPush (x:=rawCell11452) (by decide +kernel) q9825 (directPush (x:=rawCell11453) (by decide +kernel) q9826 (directPush (x:=rawCell11454) (by decide +kernel) q9827 (directPush (x:=rawCell11455) (by decide +kernel) q9828 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q9829 : Good s t9829 := shift hs t9829 35255239049216 0x28d0074e500080009c50057d700050009c80057fa001c00090500583a000900098d00585e0012002fb300323f0015002dcc003192000a002d75003290000f002aee0031f40018002461003202000d0024ba003204001a002d6f0032a90007002a9000321e0005002ab2003248000200272e00333300160024540032ea000d00278c0033b6000d00686a0016ab00180064940012d8001700646900130d000f0066f60017b8000900638f0013d100130067100017f600130068c10017f4001b0065e70013bb00130069010018260014006c3300235e0005006734001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9830 : Good s t9830 := shift hs t9830 35255239049216 0xa5500587b00100009c50057d7000a0009c80057fa001800090500583a001700098d00585e000a001e2000349f0007002fb300323f0012002a550031ac001d002dbe0031a80003002dcc0031920012002a830031cd0009002aed0031ba0012002a520031a600180024810031a5000d0024c70031db00190024f50031f90002002d75003290001e002aee0031f4000f00246100320200160024ba0032040010002d6f0032a90003002a9000321e000d002ab2003248001800272e00333300080024540032ea000d00278c0033b6001d00686a0016ab000600645000127c00030064370012fc00060064940012d8001200646900130d00170066d3001a5b000900637a0015e2001b0066f8001a89000200638f0013d100020067100017f6000b0068c10017f400010065e70013bb0003006901001826000b006c3300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9831 : Good s t9831 := shift hs t9831 35255239050240 0x9c80074e50003002aee0057d7000e002a9000583a0019002ab200585e00130069e30031a5001a00669a003202001a00669600320400150068c1003333001a0065e70032ea00010069010033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9832 : Good s t9832 := shift hs t9832 35255239049216 0x28d0074e500020009660057e4001c0009c50057d700040009c80057fa001b00090500583a001600098d00585e000d001e2000349f0015002fb300323f000a002a550031ac000a002dcc0031920015002a520031a600180024c70031db00050024f50031f90002002d750032900013002aee0031f4000900246100320200180024ba0032040011002d6f0032a90014002a9000321e0002002ab2003248000c00272e00333300060024540032ea000b00278c0033b6000b00686a0016ab00070069e30016fc00180066d3001a5b001b00637a0015e200130066f8001a89001400669a00139a001800669600139700110066f60017b8000e00638f0013d1000b0067100017f6000b0068c10017f4001c0065e70013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9833 : Good s t9833 := Bundle.recover ready fiveMask_ok wiredM92R28S3 55 (by decide) t9833 p994 (by decide +kernel) (by decide +kernel)
lemma q9834 : Good s t9834 := shift hs t9834 35255239081984 0x9c50074e50003002d750057d7000e00246100583a00190024ba00585e00130066830031a5001a006a6e003202001a006a1e00320400150066f6003333001a00638f0032ea00010067100033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9835 : Good s t9835 := Bundle.recover ready fiveMask_ok wiredM92R28S4 0 (by decide) t9835 p995 (by decide +kernel) (by decide +kernel)
lemma q9836 : Good s t9836 := Bundle.recover ready fiveMask_ok wiredM92R28S4 5 (by decide) t9836 p996 (by decide +kernel) (by decide +kernel)
lemma q9837 : Good s t9837 := Bundle.recover ready fiveMask_ok wiredM92R28S4 10 (by decide) t9837 p1005 (by decide +kernel) (by decide +kernel)
lemma q9838 : Good s t9838 := Bundle.recover ready fiveMask_ok wiredM92R28S4 15 (by decide) t9838 p1006 (by decide +kernel) (by decide +kernel)
lemma q9839 : Good s t9839 := shift hs t9839 35255240097792 0x9660074e50003002a520057d7000e0024c700583a00190024f500585e00130066da0031a5001a006450003202001a00643700320400150066d3003333001a00637a0032ea00010066f80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9840 : Good s t9840 := Bundle.recover ready fiveMask_ok wiredM92R28S4 20 (by decide) t9840 p1007 (by decide +kernel) (by decide +kernel)
lemma q9841 : Good s t9841 := Bundle.recover ready fiveMask_ok wiredM92R28S4 25 (by decide) t9841 p1008 (by decide +kernel) (by decide +kernel)
lemma q9842 : Good s t9842 := Bundle.recover ready fiveMask_ok wiredM92R28S4 30 (by decide) t9842 p1009 (by decide +kernel) (by decide +kernel)
lemma q9843 : Good s t9843 := Bundle.recover ready fiveMask_ok wiredM92R28S4 35 (by decide) t9843 p1016 (by decide +kernel) (by decide +kernel)
lemma q9844 : Good s t9844 := Bundle.recover ready fiveMask_ok wiredM92R28S4 40 (by decide) t9844 p1017 (by decide +kernel) (by decide +kernel)
lemma q9845 : Good s t9845 := Bundle.recover ready fiveMask_ok wiredM92R28S4 45 (by decide) t9845 p1018 (by decide +kernel) (by decide +kernel)
lemma q9846 : Good s t9846 := Bundle.recover ready fiveMask_ok wiredM92R28S4 50 (by decide) t9846 p1019 (by decide +kernel) (by decide +kernel)
lemma q9847 : Good s t9847 := Bundle.recover ready fiveMask_ok wiredM92R28S4 55 (by decide) t9847 p1020 (by decide +kernel) (by decide +kernel)
lemma q9848 : Good s t9848 := Bundle.recover ready fiveMask_ok wiredM92R28S5 0 (by decide) t9848 p1026 (by decide +kernel) (by decide +kernel)
lemma q9849 : Good s t9849 := Bundle.recover ready fiveMask_ok wiredM92R28S5 5 (by decide) t9849 p1027 (by decide +kernel) (by decide +kernel)
lemma q9850 : Good s t9850 := Bundle.recover ready fiveMask_ok wiredM92R28S5 10 (by decide) t9850 p1028 (by decide +kernel) (by decide +kernel)
lemma q9851 : Good s t9851 := shift hs t9851 35255272603648 0xa550074e50003002dbe0057d7000e002a8300583a0019002aed00585e0013006e010031a5001a006e6c003202001a006e7a00320400150070c2003333001a006d1a0032ea00010070f10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9852 : Good s t9852 := shift hs t9852 35256312791040 0xaed0074e500030030770057d7000e002e2d00583a0019002ed800585e00130073020031a5001a007344003202001a00732600320400150074f1003333001a00725e0032ea00010074f40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9853 : Good s t9853 := shift hs t9853 35287451303938 0x9d00074e5000300258f0057d7000e00248d00583a001900277b00585e00130066e90031a5001a0066d4003202001a006cdd0032040015006d1b003333001a006d230032ea00010072670033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9854 : Good s t9854 := shift hs t9854 35287451303969 0x8ef0074e500030020d50057d7000e00247400583a001900248d00585e001300629f0031a5001a0066f5003202001a0066d40032040015006d30003333001a006d1b0032ea0001006d230033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9855 : Good s t9855 := shift hs t9855 35287451304000 0x9bb0074e500030024340057d7000e00273300583a001900247400585e001300668d0031a5001a006c66003202001a0066f5003204001500728e003333001a006d300032ea0001006d1b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9856 : Good s t9856 := shift hs t9856 35287451303968 0x2ab0074e500080008a40057d700050008a80057fa001c0009bb00583a00090008ef00585e0012002c1a00323f0015002a65003192000a002514003290000f0021b00031f40018002434003202000d0020d5003204001a002d390032a9000700250b00321e0005002274003248000200273300333300160024740032ea000d00248d0033b6000d00671a0016ab001800668d0012d8001700629f00130d000f006c660017b800090066f50013d100130066d40017f60013006c850017f4001b0067110013bb0013006706001826001400728e00235e0005006d30001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9857 : Good s t9857 := shift hs t9857 35287451303968 0x96000587b00100008a40057d7000a0008a80057fa00180009bb00583a00170008ef00585e000a001a1200349f0007002c1a00323f00120029bb0031ac001d0025d20031a80003002a6500319200120028620031cd00090025f20031ba00120021710031a600180020910031a5000d0023890031db00190020d70031f90002002514003290001e0021b00031f4000f00243400320200160020d50032040010002d390032a9000300250b00321e000d002274003248001800273300333300080024740032ea000d00248d0033b6001d00671a0016ab000600666900127c00030062750012fc000600668d0012d8001200629f00130d0017006c38001a5b00090066a80015e2001b0066c7001a8900020066f50013d100020066d40017f6000b006c850017f400010067110013bb0003006706001826000b00728e00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9858 : Good s t9858 := shift hs t9858 35287451304961 0x9440074e500030021eb0057d7000e00227400583a001900257300585e00130069fa0031a5001a0062dc003202001a0067650032040015006711003333001a0067060032ea0001006d140033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9859 : Good s t9859 := shift hs t9859 35287451304992 0x8a80074e500030021b00057d7000e00250b00583a001900227400585e00130069360031a5001a0066dd003202001a0062dc0032040015006c85003333001a0067110032ea00010067060033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9860 : Good s t9860 := shift hs t9860 35287451304960 0x3100074e500080009990057d70005000a640057fa001c0008a800583a000900094400585e001200300d00323f0015002eff003192000a002db5003290000f002d8f0031f400180021b0003202000d0021eb003204001a002f380032a90007002d3900321e0005002d6a003248000200250b00333300160022740032ea000d0025730033b6000d00672b0016ab00180069360012d800170069fa00130d000f0066dd0017b800090062dc0013d100130067650017f60013006fd80017f4001b006c8d0013bb0013006fd40018260014006c8500235e0005006711001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9861 : Good s t9861 := shift hs t9861 35287451304960 0x9a800587b00100009990057d7000a000a640057fa00180008a800583a001700094400585e000a001eab00349f000700300d00323f001200261d0031ac001d002d6c0031a80003002eff0031920012002a650031cd0009002aa30031ba00120021d60031a600180024ec0031a5000d0020910031db00190021dd0031f90002002db5003290001e002d8f0031f4000f0021b000320200160021eb0032040010002f380032a90003002d3900321e000d002d6a003248001800250b00333300080022740032ea000d0025730033b6001d00672b0016ab000600629000127c00030063090012fc00060069360012d800120069fa00130d001700668d001a5b000900629f0015e2001b0066e9001a8900020062dc0013d100020067650017f6000b006fd80017f40001006c8d0013bb0003006fd4001826000b006c8500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9862 : Good s t9862 := shift hs t9862 35287451305984 0xa640074e50003002d8f0057d7000e002d3900583a0019002d6a00585e0013006f770031a5001a006c0f003202001a006bf10032040015006fd8003333001a006c8d0032ea0001006fd40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9863 : Good s t9863 := shift hs t9863 35287451304960 0x3100074e500020008d80057e4001c0009990057d70004000a640057fa001b0008a800583a001600094400585e000d001eab00349f001500300d00323f000a00261d0031ac000a002eff00319200150021d60031a600180020910031db00050021dd0031f90002002db50032900013002d8f0031f400090021b000320200180021eb0032040011002f380032a90014002d3900321e0002002d6a003248000c00250b00333300060022740032ea000b0025730033b6000b00672b0016ab0007006f770016fc001800668d001a5b001b00629f0015e200130066e9001a890014006c0f00139a0018006bf100139700110066dd0017b8000e0062dc0013d1000b0067650017f6000b006fd80017f4001c006c8d0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9864 : Good s t9864 := Bundle.recover ready fiveMask_ok wiredM92R28S5 15 (by decide) t9864 q3947 (by decide +kernel) (by decide +kernel)
lemma q9865 : Good s t9865 := shift hs t9865 35287451336705 0x8e40074e500030025240057d7000e0020d500583a001900258f00585e00130063090031a5001a0066f1003202001a006d0100320400150066f5003333001a0066d40032ea0001006cdd0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9866 : Good s t9866 := shift hs t9866 35287451336736 0x8a40074e500030025140057d7000e00243400583a00190020d500585e00130062900031a5001a006c94003202001a0066f10032040015006c66003333001a0066f50032ea00010066d40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9867 : Good s t9867 := shift hs t9867 35287451336704 0x3140074e50008000a590057d700050009990057fa001c0008a400583a00090008e400585e00120029f300323f0015002d6c003192000a002f40003290000f002db50031f40018002514003202000d002524003204001a002d8f0032a900070021b000321e00050021eb003248000200243400333300160020d50032ea000d00258f0033b6000d006ef70016ab00180062900012d8001700630900130d000f006c940017b800090066f10013d10013006d010017f600130066dd0017f4001b0062dc0013bb00130067650018260014006c6600235e00050066f5001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9868 : Good s t9868 := shift hs t9868 35287451336704 0x9b100587b0010000a590057d7000a0009990057fa00180008a400583a00170008e400585e000a00170800349f00070029f300323f0012002a720031ac001d002f110031a80003002d6c00319200120025d20031cd00090026170031ba0012002ce90031a600180021d60031a5000d0021710031db001900219b0031f90002002f40003290001e002db50031f4000f00251400320200160025240032040010002d8f0032a900030021b000321e000d0021eb003248001800243400333300080020d50032ea000d00258f0033b6001d006ef70016ab00060069b200127c00030069b60012fc00060062900012d8001200630900130d0017006669001a5b00090062750015e2001b0066de001a8900020066f10013d10002006d010017f6000b0066dd0017f400010062dc0013bb0003006765001826000b006c6600235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9869 : Good s t9869 := shift hs t9869 35287451337728 0x9990074e50003002db50057d7000e0021b000583a00190021eb00585e00130069b10031a5001a006a40003202001a006a5100320400150066dd003333001a0062dc0032ea00010067650033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9870 : Good s t9870 := shift hs t9870 35287451336704 0x3140074e500020009080057e4001c000a590057d700040009990057fa001b0008a400583a00160008e400585e000d00170800349f00150029f300323f000a002a720031ac000a002d6c0031920015002ce90031a600180021710031db000500219b0031f90002002f400032900013002db50031f4000900251400320200180025240032040011002d8f0032a900140021b000321e00020021eb003248000c00243400333300060020d50032ea000b00258f0033b6000b006ef70016ab00070069b10016fc0018006669001a5b001b0062750015e200130066de001a890014006a4000139a0018006a510013970011006c940017b8000e0066f10013d1000b006d010017f6000b0066dd0017f4001c0062dc0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9871 : Good s t9871 := Bundle.recover ready fiveMask_ok wiredM92R28S5 20 (by decide) t9871 q3954 (by decide +kernel) (by decide +kernel)
lemma q9872 : Good s t9872 := Bundle.recover ready fiveMask_ok wiredM92R28S5 25 (by decide) t9872 p1029 (by decide +kernel) (by decide +kernel)
lemma q9873 : Good s t9873 := shift hs t9873 35287451369472 0xa590074e50003002f400057d7000e00251400583a001900252400585e0013006bcb0031a5001a006fea003202001a006fd50032040015006c94003333001a0066f10032ea0001006d010033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9874 : Good s t9874 := Bundle.recover ready fiveMask_ok wiredM92R28S5 30 (by decide) t9874 q4200 (by decide +kernel) (by decide +kernel)
lemma q9875 : Good s t9875 := Bundle.recover ready fiveMask_ok wiredM92R28S5 35 (by decide) t9875 q4201 (by decide +kernel) (by decide +kernel)
lemma q9876 : Good s t9876 := Bundle.recover ready fiveMask_ok wiredM92R28S5 40 (by decide) t9876 q4202 (by decide +kernel) (by decide +kernel)
lemma q9877 : Good s t9877 := Bundle.recover ready fiveMask_ok wiredM92R28S5 45 (by decide) t9877 p572 (by decide +kernel) (by decide +kernel)
lemma q9878 : Good s t9878 := shift hs t9878 35287452352513 0x8e10074e5000300219b0057d7000e0020d700583a001900246800585e00130067a00031a5001a006275003202001a0066de00320400150066a8003333001a0066c70032ea0001006bfe0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9879 : Good s t9879 := shift hs t9879 35287452352512 0x2b80074e500080009080057d700050008d80057fa001c0008ac00583a00090008e100585e0012002ddf00323f001500261d003192000a002ce9003290000f0021d60031f40018002171003202000d00219b003204001a0024ec0032a9000700209100321e00050021dd003248000200238900333300160020d70032ea000d0024680033b6000d006d150016ab00180066d50012d800170067a000130d000f0066690017b800090062750013d100130066de0017f6001300668d0017f4001b00629f0013bb00130066e90018260014006c3800235e00050066a8001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9880 : Good s t9880 := shift hs t9880 35287452352512 0x9aa00587b00100009080057d7000a0008d80057fa00180008ac00583a00170008e100585e000a001e2300349f0007002ddf00323f0012002cd90031ac001d002a720031a8000300261d00319200120029bb0031cd0009002a320031ba001200254c0031a600180025710031a5000d0025f60031db001900278a0031f90002002ce9003290001e0021d60031f4000f002171003202001600219b00320400100024ec0032a9000300209100321e000d0021dd003248001800238900333300080020d70032ea000d0024680033b6001d006d150016ab000600671a00127c000300678a0012fc00060066d50012d800120067a000130d0017006c81001a5b00090067990015e2001b006ca1001a8900020062750013d100020066de0017f6000b00668d0017f4000100629f0013bb00030066e9001826000b006c3800235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9881 : Good s t9881 := shift hs t9881 35287452353536 0x8d80074e500030021d60057d7000e00209100583a00190021dd00585e0013006cda0031a5001a006290003202001a006309003204001500668d003333001a00629f0032ea00010066e90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9882 : Good s t9882 := shift hs t9882 35287452352512 0x2b80074e500020009fd0057e4001c0009080057d700040008d80057fa001b0008ac00583a00160008e100585e000d001e2300349f0015002ddf00323f000a002cd90031ac000a00261d003192001500254c0031a600180025f60031db000500278a0031f90002002ce900329000130021d60031f40009002171003202001800219b00320400110024ec0032a9001400209100321e00020021dd003248000c00238900333300060020d70032ea000b0024680033b6000b006d150016ab0007006cda0016fc0018006c81001a5b001b0067990015e20013006ca1001a89001400629000139a001800630900139700110066690017b8000e0062750013d1000b0066de0017f6000b00668d0017f4001c00629f0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9883 : Good s t9883 := Bundle.recover ready fiveMask_ok wiredM92R28S5 50 (by decide) t9883 p573 (by decide +kernel) (by decide +kernel)
lemma q9884 : Good s t9884 := Bundle.recover ready fiveMask_ok wiredM92R28S5 55 (by decide) t9884 p1030 (by decide +kernel) (by decide +kernel)
lemma q9885 : Good s t9885 := Bundle.recover ready fiveMask_ok wiredM92R28S6 0 (by decide) t9885 p1037 (by decide +kernel) (by decide +kernel)
lemma q9886 : Good s t9886 := shift hs t9886 35287452385280 0x9080074e50003002ce90057d7000e00217100583a001900219b00585e001300672b0031a5001a0069b2003202001a0069b60032040015006669003333001a0062750032ea00010066de0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9887 : Good s t9887 := Bundle.recover ready fiveMask_ok wiredM92R28S6 5 (by decide) t9887 p581 (by decide +kernel) (by decide +kernel)
lemma q9888 : Good s t9888 := Bundle.recover ready fiveMask_ok wiredM92R28S6 10 (by decide) t9888 p582 (by decide +kernel) (by decide +kernel)
lemma q9889 : Good s t9889 := Bundle.recover ready fiveMask_ok wiredM92R28S6 15 (by decide) t9889 p590 (by decide +kernel) (by decide +kernel)
lemma q9890 : Good s t9890 := Bundle.recover ready fiveMask_ok wiredM92R28S6 20 (by decide) t9890 p1038 (by decide +kernel) (by decide +kernel)
lemma q9891 : Good s t9891 := Bundle.recover ready fiveMask_ok wiredM92R28S6 25 (by decide) t9891 p591 (by decide +kernel) (by decide +kernel)
lemma q9892 : Good s t9892 := Bundle.recover ready fiveMask_ok wiredM92R28S6 30 (by decide) t9892 p1039 (by decide +kernel) (by decide +kernel)
noncomputable def cells179 : List ℕ := [rawCell11456, rawCell11457, rawCell11458, rawCell11459, rawCell11460, rawCell11461, rawCell11462, rawCell11463, rawCell11464, rawCell11465, rawCell11466, rawCell11467, rawCell11468, rawCell11469, rawCell11470, rawCell11471, rawCell11472, rawCell11473, rawCell11474, rawCell11475, rawCell11476, rawCell11477, rawCell11478, rawCell11479, rawCell11480, rawCell11481, rawCell11482, rawCell11483, rawCell11484, rawCell11485, rawCell11486, rawCell11487, rawCell11488, rawCell11489, rawCell11490, rawCell11491, rawCell11492, rawCell11493, rawCell11494, rawCell11495, rawCell11496, rawCell11497, rawCell11498, rawCell11499, rawCell11500, rawCell11501, rawCell11502, rawCell11503, rawCell11504, rawCell11505, rawCell11506, rawCell11507, rawCell11508, rawCell11509, rawCell11510, rawCell11511, rawCell11512, rawCell11513, rawCell11514, rawCell11515, rawCell11516, rawCell11517, rawCell11518, rawCell11519]
noncomputable def group179 : Short.Bucket s stream stride := ⟨cells179,by decide +kernel,directPush (x:=rawCell11456) (by decide +kernel) q9829 (directPush (x:=rawCell11457) (by decide +kernel) q9830 (directPush (x:=rawCell11458) (by decide +kernel) q9831 (directPush (x:=rawCell11459) (by decide +kernel) q9832 (directPush (x:=rawCell11460) (by decide +kernel) q9833 (directPush (x:=rawCell11461) (by decide +kernel) q9834 (directPush (x:=rawCell11462) (by decide +kernel) q9835 (directPush (x:=rawCell11463) (by decide +kernel) q9836 (directPush (x:=rawCell11464) (by decide +kernel) q9837 (directPush (x:=rawCell11465) (by decide +kernel) q9838 (directPush (x:=rawCell11466) (by decide +kernel) q9839 (directPush (x:=rawCell11467) (by decide +kernel) q9840 (directPush (x:=rawCell11468) (by decide +kernel) q9841 (directPush (x:=rawCell11469) (by decide +kernel) q9842 (directPush (x:=rawCell11470) (by decide +kernel) q9843 (directPush (x:=rawCell11471) (by decide +kernel) q9844 (directPush (x:=rawCell11472) (by decide +kernel) q9845 (directPush (x:=rawCell11473) (by decide +kernel) q9846 (directPush (x:=rawCell11474) (by decide +kernel) q9847 (directPush (x:=rawCell11475) (by decide +kernel) q9848 (directPush (x:=rawCell11476) (by decide +kernel) q9849 (directPush (x:=rawCell11477) (by decide +kernel) q9850 (directPush (x:=rawCell11478) (by decide +kernel) q9851 (directPush (x:=rawCell11479) (by decide +kernel) q9852 (directPush (x:=rawCell11480) (by decide +kernel) q9853 (directPush (x:=rawCell11481) (by decide +kernel) q9854 (directPush (x:=rawCell11482) (by decide +kernel) q9855 (directPush (x:=rawCell11483) (by decide +kernel) q9856 (directPush (x:=rawCell11484) (by decide +kernel) q9857 (directPush (x:=rawCell11485) (by decide +kernel) q9858 (directPush (x:=rawCell11486) (by decide +kernel) q9859 (directPush (x:=rawCell11487) (by decide +kernel) q9860 (directPush (x:=rawCell11488) (by decide +kernel) q9861 (directPush (x:=rawCell11489) (by decide +kernel) q9862 (directPush (x:=rawCell11490) (by decide +kernel) q9863 (directPush (x:=rawCell11491) (by decide +kernel) q9864 (directPush (x:=rawCell11492) (by decide +kernel) q9865 (directPush (x:=rawCell11493) (by decide +kernel) q9866 (directPush (x:=rawCell11494) (by decide +kernel) q9867 (directPush (x:=rawCell11495) (by decide +kernel) q9868 (directPush (x:=rawCell11496) (by decide +kernel) q9869 (directPush (x:=rawCell11497) (by decide +kernel) q9870 (directPush (x:=rawCell11498) (by decide +kernel) q9871 (directPush (x:=rawCell11499) (by decide +kernel) q9872 (directPush (x:=rawCell11500) (by decide +kernel) q9873 (directPush (x:=rawCell11501) (by decide +kernel) q9874 (directPush (x:=rawCell11502) (by decide +kernel) q9875 (directPush (x:=rawCell11503) (by decide +kernel) q9876 (directPush (x:=rawCell11504) (by decide +kernel) q9877 (directPush (x:=rawCell11505) (by decide +kernel) q9878 (directPush (x:=rawCell11506) (by decide +kernel) q9879 (directPush (x:=rawCell11507) (by decide +kernel) q9880 (directPush (x:=rawCell11508) (by decide +kernel) q9881 (directPush (x:=rawCell11509) (by decide +kernel) q9882 (directPush (x:=rawCell11510) (by decide +kernel) q9883 (directPush (x:=rawCell11511) (by decide +kernel) q9884 (directPush (x:=rawCell11512) (by decide +kernel) q9885 (directPush (x:=rawCell11513) (by decide +kernel) q9886 (directPush (x:=rawCell11514) (by decide +kernel) q9887 (directPush (x:=rawCell11515) (by decide +kernel) q9888 (directPush (x:=rawCell11516) (by decide +kernel) q9889 (directPush (x:=rawCell11517) (by decide +kernel) q9890 (directPush (x:=rawCell11518) (by decide +kernel) q9891 (directPush (x:=rawCell11519) (by decide +kernel) q9892 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q9893 : Good s t9893 := shift hs t9893 35287453401088 0x9fd0074e5000300254c0057d7000e0025f600583a001900278a00585e0013006d5a0031a5001a00671a003202001a00678a0032040015006c81003333001a0067990032ea0001006ca10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9894 : Good s t9894 := Bundle.recover ready fiveMask_ok wiredM92R28S6 35 (by decide) t9894 p604 (by decide +kernel) (by decide +kernel)
lemma q9895 : Good s t9895 := Bundle.recover ready fiveMask_ok wiredM92R28S6 40 (by decide) t9895 p605 (by decide +kernel) (by decide +kernel)
lemma q9896 : Good s t9896 := Bundle.recover ready fiveMask_ok wiredM92R28S6 45 (by decide) t9896 p1040 (by decide +kernel) (by decide +kernel)
lemma q9897 : Good s t9897 := Bundle.recover ready fiveMask_ok wiredM92R28S6 50 (by decide) t9897 p1041 (by decide +kernel) (by decide +kernel)
lemma q9898 : Good s t9898 := Bundle.recover ready fiveMask_ok wiredM92R28S6 55 (by decide) t9898 p1043 (by decide +kernel) (by decide +kernel)
lemma q9899 : Good s t9899 := Bundle.recover ready fiveMask_ok wiredM92R28S7 0 (by decide) t9899 p1045 (by decide +kernel) (by decide +kernel)
lemma q9900 : Good s t9900 := Bundle.recover ready fiveMask_ok wiredM92R28S7 5 (by decide) t9900 p1044 (by decide +kernel) (by decide +kernel)
lemma q9901 : Good s t9901 := Bundle.recover ready fiveMask_ok wiredM92R28S7 10 (by decide) t9901 p1046 (by decide +kernel) (by decide +kernel)
lemma q9902 : Good s t9902 := Bundle.recover ready fiveMask_ok wiredM92R28S7 15 (by decide) t9902 p1047 (by decide +kernel) (by decide +kernel)
lemma q9903 : Good s t9903 := Bundle.recover ready fiveMask_ok wiredM92R28S7 20 (by decide) t9903 p1051 (by decide +kernel) (by decide +kernel)
lemma q9904 : Good s t9904 := Bundle.recover ready fiveMask_ok wiredM92R28S7 25 (by decide) t9904 p1052 (by decide +kernel) (by decide +kernel)
lemma q9905 : Good s t9905 := Bundle.recover ready fiveMask_ok wiredM92R28S7 30 (by decide) t9905 p1053 (by decide +kernel) (by decide +kernel)
lemma q9906 : Good s t9906 := Bundle.recover ready fiveMask_ok wiredM92R28S7 35 (by decide) t9906 p1060 (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
