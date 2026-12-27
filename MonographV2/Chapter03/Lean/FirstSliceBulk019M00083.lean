module
public import FirstSliceBulk019M00082
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
noncomputable def rawCell10199 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5720)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8576 : ℕ := Short.expand stream stride rawCell10199
noncomputable def rawCell10200 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5721)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8577 : ℕ := Short.expand stream stride rawCell10200
noncomputable def rawCell10201 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5722)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8578 : ℕ := Short.expand stream stride rawCell10201
noncomputable def rawCell10202 : ℕ := by
  run_tac
    let w := short (thin 10 0x2100019e814e03d2b209c54ca6aad166d5a2b0aaa04f569a8c50956d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8579 : ℕ := Short.expand stream stride rawCell10202
noncomputable def rawCell10203 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5724)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8580 : ℕ := Short.expand stream stride rawCell10203
noncomputable def rawCell10204 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5725)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8581 : ℕ := Short.expand stream stride rawCell10204
noncomputable def rawCell10205 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5726)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8582 : ℕ := Short.expand stream stride rawCell10205
noncomputable def rawCell10206 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5727)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8583 : ℕ := Short.expand stream stride rawCell10206
noncomputable def rawCell10207 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5728)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8584 : ℕ := Short.expand stream stride rawCell10207
noncomputable def rawCell10208 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5729)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8585 : ℕ := Short.expand stream stride rawCell10208
noncomputable def rawCell10209 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5730)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8586 : ℕ := Short.expand stream stride rawCell10209
noncomputable def rawCell10210 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5731)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8587 : ℕ := Short.expand stream stride rawCell10210
noncomputable def rawCell10211 : ℕ := by
  run_tac
    let w := short (thin 10 0x24f0019c694e3f22b287854db62ad009d5a2deaaad6b568b9aa0b3f541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8588 : ℕ := Short.expand stream stride rawCell10211
noncomputable def rawCell10212 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5733)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8589 : ℕ := Short.expand stream stride rawCell10212
noncomputable def rawCell10213 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5734)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8590 : ℕ := Short.expand stream stride rawCell10213
noncomputable def rawCell10214 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5841)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8591 : ℕ := Short.expand stream stride rawCell10214
noncomputable def rawCell10215 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5875)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8592 : ℕ := Short.expand stream stride rawCell10215
noncomputable def rawCell10216 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5898)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8593 : ℕ := Short.expand stream stride rawCell10216
noncomputable def rawCell10217 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5920)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8594 : ℕ := Short.expand stream stride rawCell10217
noncomputable def rawCell10218 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6025)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8595 : ℕ := Short.expand stream stride rawCell10218
noncomputable def rawCell10219 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6128)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8596 : ℕ := Short.expand stream stride rawCell10219
noncomputable def rawCell10220 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6251)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8597 : ℕ := Short.expand stream stride rawCell10220
noncomputable def rawCell10221 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6274)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8598 : ℕ := Short.expand stream stride rawCell10221
noncomputable def rawCell10222 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6317)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8599 : ℕ := Short.expand stream stride rawCell10222
noncomputable def rawCell10223 : ℕ := by
  run_tac
    let w := short (thin 10 0x263001a1a94e2182b2f5454cb22ad05155a428aaa89b569172a0bf8541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8600 : ℕ := Short.expand stream stride rawCell10223
noncomputable def rawCell10224 : ℕ := by
  run_tac
    let w := short (thin 10 0x235c0190194e4fc2b243054cc4ead22b55a0a2aab009569136a0a2e541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8601 : ℕ := Short.expand stream stride rawCell10224
noncomputable def rawCell10225 : ℕ := by
  run_tac
    let w := short (thin 28 0x5500112fc0166000e46b80998c0241ca8568c1050e7a0f97e2b04065350d4ad10520772028b3125093f0ab10c14d7aa29b241560c4eab96454f456a9214554d0a2a9acb55b30caa6b81552012a2a26d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8602 : ℕ := Short.expand stream stride rawCell10225
noncomputable def rawCell10226 : ℕ := by
  run_tac
    let w := short (thin 40 0xe59612fc02a6000c46b81798c01488251c3950953021da3240746084a87904d1621292b2b080a535c7cacccb9421cf43d2fc53c80cab21a95020a406e40536624ac27e14821829af54576482a3169d432f0a8c627548b22abab4d49306ab6ac150828aa121454b596a8261950d702a5c02541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8603 : ℕ := Short.expand stream stride rawCell10226
noncomputable def rawCell10227 : ℕ := by
  run_tac
    let w := short (thin 10 0x260001cbf14e7202b331254d5caad17655a2dcaaab2d568c32a0ae0541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8604 : ℕ := Short.expand stream stride rawCell10227
noncomputable def rawCell10228 : ℕ := by
  run_tac
    let w := short (thin 35 0xaa000a6540e4bf0049800371ae05a63006a209550e54154c082a8c10ac9595871f28b32e50873d09cbf1492032b086a5448290a3901429892989f8518860a5bd514b920a8eae55615a6ad983553560aa85d9560b72a8a2b54e0a2a9685152d65aae186541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8605 : ℕ := Short.expand stream stride rawCell10228
noncomputable def rawCell10229 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6367)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8606 : ℕ := Short.expand stream stride rawCell10229
noncomputable def rawCell10230 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6379)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8607 : ℕ := Short.expand stream stride rawCell10230
noncomputable def rawCell10231 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6403)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8608 : ℕ := Short.expand stream stride rawCell10231
noncomputable def rawCell10232 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6433)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8609 : ℕ := Short.expand stream stride rawCell10232
noncomputable def rawCell10233 : ℕ := by
  run_tac
    let w := short (thin 10 0x25f8018e7a0e2032b286a54cb1aad2cbd5a599aaa8ad56828aa0a14541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8610 : ℕ := Short.expand stream stride rawCell10233
noncomputable def rawCell10234 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6498)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8611 : ℕ := Short.expand stream stride rawCell10234
noncomputable def rawCell10235 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6522)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8612 : ℕ := Short.expand stream stride rawCell10235
noncomputable def rawCell10236 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6545)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8613 : ℕ := Short.expand stream stride rawCell10236
noncomputable def rawCell10237 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6557)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8614 : ℕ := Short.expand stream stride rawCell10237
noncomputable def rawCell10238 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6573)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8615 : ℕ := Short.expand stream stride rawCell10238
noncomputable def rawCell10239 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6596)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8616 : ℕ := Short.expand stream stride rawCell10239
noncomputable def rawCell10240 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6654)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8617 : ℕ := Short.expand stream stride rawCell10240
noncomputable def rawCell10241 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6678)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8618 : ℕ := Short.expand stream stride rawCell10241
noncomputable def rawCell10242 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6709)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8619 : ℕ := Short.expand stream stride rawCell10242
noncomputable def rawCell10243 : ℕ := by
  run_tac
    let w := short (thin 10 0x265401c9594e71f2b332e54d682ad169d5a2f0aaaad3568c1aa0ab0541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8620 : ℕ := Short.expand stream stride rawCell10243
noncomputable def rawCell10244 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6733)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8621 : ℕ := Short.expand stream stride rawCell10244
noncomputable def rawCell10245 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6758)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8622 : ℕ := Short.expand stream stride rawCell10245
noncomputable def rawCell10246 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6780)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8623 : ℕ := Short.expand stream stride rawCell10246
noncomputable def rawCell10247 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6802)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8624 : ℕ := Short.expand stream stride rawCell10247
noncomputable def rawCell10248 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6826)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8625 : ℕ := Short.expand stream stride rawCell10248
noncomputable def rawCell10249 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6997)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8626 : ℕ := Short.expand stream stride rawCell10249
noncomputable def rawCell10250 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7011)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8627 : ℕ := Short.expand stream stride rawCell10250
noncomputable def rawCell10251 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7025)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8628 : ℕ := Short.expand stream stride rawCell10251
noncomputable def rawCell10252 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7037)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8629 : ℕ := Short.expand stream stride rawCell10252
noncomputable def rawCell10253 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7056)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8630 : ℕ := Short.expand stream stride rawCell10253
noncomputable def rawCell10254 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7068)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8631 : ℕ := Short.expand stream stride rawCell10254
noncomputable def rawCell10255 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7080)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8632 : ℕ := Short.expand stream stride rawCell10255
noncomputable def rawCell10256 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7092)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8633 : ℕ := Short.expand stream stride rawCell10256
noncomputable def rawCell10257 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7111)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8634 : ℕ := Short.expand stream stride rawCell10257
noncomputable def rawCell10258 : ℕ := by
  run_tac
    let w := short (thin 10 0x39651d1920ea1e43345884c76f0d0f561a1fec2a7318688b3009d1601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8635 : ℕ := Short.expand stream stride rawCell10258
noncomputable def rawCell10259 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7125)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8636 : ℕ := Short.expand stream stride rawCell10259
noncomputable def rawCell10260 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7137)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8637 : ℕ := Short.expand stream stride rawCell10260
noncomputable def rawCell10261 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7149)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8638 : ℕ := Short.expand stream stride rawCell10261
noncomputable def rawCell10262 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7163)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8639 : ℕ := Short.expand stream stride rawCell10262
noncomputable def rawCell10263 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7175)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8640 : ℕ := Short.expand stream stride rawCell10263
noncomputable def rawCell10264 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7187)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8641 : ℕ := Short.expand stream stride rawCell10264
noncomputable def rawCell10265 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7199)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8642 : ℕ := Short.expand stream stride rawCell10265
noncomputable def rawCell10266 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7218)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8643 : ℕ := Short.expand stream stride rawCell10266
noncomputable def rawCell10267 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7238)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8644 : ℕ := Short.expand stream stride rawCell10267
noncomputable def rawCell10268 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7250)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8645 : ℕ := Short.expand stream stride rawCell10268
noncomputable def rawCell10269 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7276)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8646 : ℕ := Short.expand stream stride rawCell10269
noncomputable def rawCell10270 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7288)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8647 : ℕ := Short.expand stream stride rawCell10270
noncomputable def rawCell10271 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7300)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8648 : ℕ := Short.expand stream stride rawCell10271
noncomputable def rawCell10272 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7312)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8649 : ℕ := Short.expand stream stride rawCell10272
noncomputable def rawCell10273 : ℕ := by
  run_tac
    let w := short (thin 10 0x29e401c3894e87c2b21aa84dc6aad23d55a80faab03156a0a2a0879e01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8650 : ℕ := Short.expand stream stride rawCell10273
noncomputable def rawCell10274 : ℕ := by
  run_tac
    let w := short (thin 10 0x284001c1094e0834330f854dc9ead400d5a47aaaa21586a062a0c14541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8651 : ℕ := Short.expand stream stride rawCell10274
noncomputable def rawCell10275 : ℕ := by
  run_tac
    let w := short (thin 28 0x6af0114ea0169dc0e508009a79024c74856395052c920f2994310425361c4ad2d5a072b340a53080820d0b43e14d0d541a317861c9eabb8d54f801a928f554e03ea9ca855b757aa72dd55042b02c0c541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8652 : ℕ := Short.expand stream stride rawCell10275
noncomputable def rawCell10276 : ℕ := by
  run_tac
    let w := short (thin 40 0x939614ea02a9dc0c508017a7901534651d8e909482a1d9184071ca84a47d04ca12122524310645349910c931a0259243c53283e084ab4389505ab406566834a610c041a0887c29a1aa87462f0337c5436f2a8ce4f549c6aabc89549701ab72355091eaa1407d4b950a82eaf50e5baa5885601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8653 : ℕ := Short.expand stream stride rawCell10276
noncomputable def rawCell10277 : ℕ := by
  run_tac
    let w := short (thin 10 0x29dc0194ca0e2b343253084e476ad3a5d5a741aab2a1569d5ea0cb7541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8654 : ℕ := Short.expand stream stride rawCell10277
noncomputable def rawCell10278 : ℕ := by
  run_tac
    let w := short (thin 35 0xd5e00a9bc0e53a804a7703742005a9e406cd195563a41520a82a3950a92921826440a4c68096490994ca098212b10e25456ad0a159a0229841810681a1f0a586aa0b18bc0f23b56244aadb80d5391aaa8e97561d06a8c00d4e47aa9701f52e542ae3abd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8655 : ℕ := Short.expand stream stride rawCell10278
noncomputable def rawCell10279 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7333)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8656 : ℕ := Short.expand stream stride rawCell10279
noncomputable def rawCell10280 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7346)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8657 : ℕ := Short.expand stream stride rawCell10280
noncomputable def rawCell10281 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7365)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8658 : ℕ := Short.expand stream stride rawCell10281
noncomputable def rawCell10282 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7377)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8659 : ℕ := Short.expand stream stride rawCell10282
noncomputable def rawCell10283 : ℕ := by
  run_tac
    let w := short (thin 10 0x29d401ac920e8212b30e254dbdead49155a910aab0035691eaa0c07d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8660 : ℕ := Short.expand stream stride rawCell10283
noncomputable def rawCell10284 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7392)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8661 : ℕ := Short.expand stream stride rawCell10284
noncomputable def rawCell10285 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7404)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8662 : ℕ := Short.expand stream stride rawCell10285
noncomputable def rawCell10286 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7416)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8663 : ℕ := Short.expand stream stride rawCell10286
noncomputable def rawCell10287 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7438)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8664 : ℕ := Short.expand stream stride rawCell10287
noncomputable def rawCell10288 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7450)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8665 : ℕ := Short.expand stream stride rawCell10288
noncomputable def rawCell10289 : ℕ := by
  run_tac
    let w := short (thin 10 0x29bc0192920e2644324c684e3b2ad37c55a6f2aab225569c06a0c8d541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8666 : ℕ := Short.expand stream stride rawCell10289
noncomputable def rawCell10290 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7463)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8667 : ℕ := Short.expand stream stride rawCell10290
noncomputable def rawCell10291 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7482)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8668 : ℕ := Short.expand stream stride rawCell10291
noncomputable def rawCell10292 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7494)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8669 : ℕ := Short.expand stream stride rawCell10292
noncomputable def rawCell10293 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7507)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8670 : ℕ := Short.expand stream stride rawCell10293
noncomputable def rawCell10294 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7519)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8671 : ℕ := Short.expand stream stride rawCell10294
noncomputable def rawCell10295 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7531)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8672 : ℕ := Short.expand stream stride rawCell10295
noncomputable def rawCell10296 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7549)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8673 : ℕ := Short.expand stream stride rawCell10296
noncomputable def rawCell10297 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7562)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8674 : ℕ := Short.expand stream stride rawCell10297
noncomputable def rawCell10298 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7574)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8675 : ℕ := Short.expand stream stride rawCell10298
noncomputable def rawCell10299 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7586)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8676 : ℕ := Short.expand stream stride rawCell10299
noncomputable def rawCell10300 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7598)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8677 : ℕ := Short.expand stream stride rawCell10300
noncomputable def rawCell10301 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7610)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8678 : ℕ := Short.expand stream stride rawCell10301
noncomputable def rawCell10302 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7624)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8679 : ℕ := Short.expand stream stride rawCell10302
noncomputable def rawCell10303 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7636)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8680 : ℕ := Short.expand stream stride rawCell10303
noncomputable def rawCell10304 : ℕ := by
  run_tac
    let w := short (thin 10 0x24e51c8c20e91f43328484c5830d0b261a172c2a5fd8685fb00993601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8681 : ℕ := Short.expand stream stride rawCell10304
noncomputable def rawCell10305 : ℕ := by
  run_tac
    let w := short (thin 10 0x3925183feae069d72139acd37f0d281e1a4e7c2addb86940b00b70601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8682 : ℕ := Short.expand stream stride rawCell10305
noncomputable def rawCell10306 : ℕ := by
  run_tac
    let w := short (thin 10 0x1fb001c654ae73a97244c54d30c5d2350ba94b16b2662ea5605097ed41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8683 : ℕ := Short.expand stream stride rawCell10306
noncomputable def rawCell10307 : ℕ := by
  run_tac
    let w := short (thin 10 0x18c801a17cae72c972db92ce6fe0d1ff0ba41916b1242ea42050c998a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8684 : ℕ := Short.expand stream stride rawCell10307
noncomputable def rawCell10308 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d2001b574aea20972e592ccdd85d3ff8ba3fe16a46f56a24850c840a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8685 : ℕ := Short.expand stream stride rawCell10308
noncomputable def rawCell10309 : ℕ := by
  run_tac
    let w := short (thin 28 0x228010b720157440e3a400963202442255599255332caf40a970d5d2b50be5d541ca76ba94a90728a8825b3964ad6dc95a7562e0dd85bcdfc0f7ff1527fc2cd06459c0e0bb3f31667b22d08dea2c490a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8686 : ℕ := Short.expand stream stride rawCell10309
noncomputable def rawCell10310 : ℕ := by
  run_tac
    let w := short (thin 40 0x628020b720297440c3a40176320143ed29c844a9275cbd632946cc92ca5ae54b2f4b23de9708072b59ba5ca13ca266597c8152bdaba5b217cb0a83946d752b520e5c5104a872c95adb92f4eac531b20a39c980c6ec2ca6fe0bbed0a939a176754288ff85120c8ab81c1427e628cf645591bd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8687 : ℕ := Short.expand stream stride rawCell10310
noncomputable def rawCell10311 : ℕ := by
  run_tac
    let w := short (thin 10 0x19ec01b0bcae4759731d12cd4445d524c1a52e16a7b22e914050cb68a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8688 : ℕ := Short.expand stream stride rawCell10311
noncomputable def rawCell10312 : ℕ := by
  run_tac
    let w := short (thin 10 0x13e00192acae4839728eb2cea960d4fa41aa4982a7e62e8f6450a280a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8689 : ℕ := Short.expand stream stride rawCell10312
noncomputable def rawCell10313 : ℕ := by
  run_tac
    let w := short (thin 10 0x174401a054ae6ba9729072ccf6c5d1cb0ba9f482b0382e8fcc509ec8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8690 : ℕ := Short.expand stream stride rawCell10313
noncomputable def rawCell10314 : ℕ := by
  run_tac
    let w := short (thin 28 0x16c0109c20159400e2e88094f80253052d4720a53c2caf78f9708152b49565d0c9947a8394af93289aea5b241cad47595b395060f6c5bd52c0f3961533e904e926098d055b8601669ec2d2070529f98a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8691 : ℕ := Short.expand stream stride rawCell10314
noncomputable def rawCell10315 : ℕ := by
  run_tac
    let w := short (thin 40 0x5440209c20299400c2e88174f801424129e60a591d6cbd3ff94639054999254a1c4b22399708d72b500e5c91aca278597cf1f2bd02a5b12acb01932875072b5f265c35d4a848395a8eb2f672a034af40352480c7b62caa960b9bb0a99bf83740500a7d201524c0b1a0a830c028d3d855c0e0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8692 : ℕ := Short.expand stream stride rawCell10315
noncomputable def rawCell10316 : ℕ := by
  run_tac
    let w := short (thin 10 0x1bf401c6c4ae7c997330f2ce8f05d23d8baa2d16b0c02e93d850d258a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8693 : ℕ := Short.expand stream stride rawCell10316
noncomputable def rawCell10317 : ℕ := by
  run_tac
    let w := short (thin 10 0x194001bc7caea83972f932ce1085d4170ba47b16a34156a18050a7b0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8694 : ℕ := Short.expand stream stride rawCell10317
noncomputable def rawCell10318 : ℕ := by
  run_tac
    let w := short (thin 28 0x30f010f8e01636c0e3280096fd024d42556868a555214f034430f1f2b63625d192a0719328a3f650aa0e5b3e4cad98795b3a22e21085bd1e0af82e1528f62ce8b459a3455b0ddaa674b550682a2c300a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8695 : ℕ := Short.expand stream stride rawCell10318
noncomputable def rawCell10319 : ℕ := by
  run_tac
    let w := short (thin 40 0x80e020f8e02a36c0c3280176fd01499f29da84a949ccbd6a4287434548720a4b279528049701045351ae5cb4eca2aa42bc06883de3e5b46c4b03254063265347ecac541ca87c995b30f2f6744531bd0a358f14d0842ca8f05b9ed8a9aa5836a222891ec515168ab468a821bb50ce96a58d0541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8696 : ℕ := Short.expand stream stride rawCell10319
noncomputable def rawCell10320 : ℕ := by
  run_tac
    let w := short (thin 10 0x236c0181a20e1932b23f654d71ead10955a215aaa8d1568376a09d2d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8697 : ℕ := Short.expand stream stride rawCell10320
noncomputable def rawCell10321 : ℕ := by
  run_tac
    let w := short (thin 35 0x61e009b640e3e38048db036ca0059bf406a67cb56a12952732aa868aac024b846b94ad3b28aa90a981a20978f9711b12c4c950a0c99421fb299507299f2655cc3cab9d114eb8f560f6c5dd52c13511168425560856a8c170ae47b15745a2ad1a2ae06ed41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8698 : ℕ := Short.expand stream stride rawCell10321
noncomputable def rawCell10322 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3631)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8699 : ℕ := Short.expand stream stride rawCell10322
noncomputable def rawCell10323 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7639)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8700 : ℕ := Short.expand stream stride rawCell10323
noncomputable def rawCell10324 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7640)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8701 : ℕ := Short.expand stream stride rawCell10324
noncomputable def rawCell10325 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7641)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8702 : ℕ := Short.expand stream stride rawCell10325
noncomputable def rawCell10326 : ℕ := by
  run_tac
    let w := short (thin 10 0x1a3001cc94ae4139731952cc2505d22a0ba95616a8322e91a850ca58a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8703 : ℕ := Short.expand stream stride rawCell10326
noncomputable def rawCell10327 : ℕ := by
  run_tac
    let w := short (thin 10 0x140c01a1ecae42f9728272cd4920d1e98ba45416a7fc2e906450a350a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8704 : ℕ := Short.expand stream stride rawCell10327
noncomputable def rawCell10328 : ℕ := by
  run_tac
    let w := short (thin 28 0x156010c0c0153840e2dc80950302528d2d4ffe5500614f785970ccb2b50f65d3c7ca740a94a4ab289aba5b217cad41395a8a22e257a0ba9240f8121527a62cd150599cb0bb9f4827493051ffc529ff0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8705 : ℕ := Short.expand stream stride rawCell10328
noncomputable def rawCell10329 : ℕ := by
  run_tac
    let w := short (thin 40 0x525020c0c0293840c2dc8175030141ef29e51a591414bd6909467ff2c98ca549f24b25789704732b4f7a5c91d4a200c2bcf0b2bd9965b21ecb078f9468152b49565c3574a842f95a8272f5144531de0a3a7a80d2bd0494920b9b20a99c98373cd008f4c5122a0ab3961433e900e92605bff8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8706 : ℕ := Short.expand stream stride rawCell10329
noncomputable def rawCell10330 : ℕ := by
  run_tac
    let w := short (thin 10 0x170401c3c4ae255972c2f2cd63c5d1da0ba9f616b3e906a92600a970a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8707 : ℕ := Short.expand stream stride rawCell10330
noncomputable def rawCell10331 : ℕ := by
  run_tac
    let w := short (thin 10 0x138401bc2cae40a9724ab2ccde85d3db8ba3b416a72c2ea7d200d24c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8708 : ℕ := Short.expand stream stride rawCell10331
noncomputable def rawCell10332 : ℕ := by
  run_tac
    let w := short (thin 28 0x24a010f90015f1c0e2708095c1024e032d5a90a5002a0faa42b0f0b2b61e25d01a20778f94b1b128902a5b12acad61795b38a2e0de85bac78af7b71527682ce7d859c170bb47b16745a2d0e5852cfa401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8709 : ℕ := Short.expand stream stride rawCell10332
noncomputable def rawCell10333 : ℕ := by
  run_tac
    let w := short (thin 40 0x6d4020f90029f1c0c2708175c101416529dc065933ecbd675286d48548ffe54b73cb28139710092b48e65c9e54a200543d54853de165b43c4b0034406f1f2b63625c2054a825595ac2f2f6714531e60a35b414c6f42c963c5bcaf409524836128288ed0514fb0ab82e1428f628e8b4559cb0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8710 : ℕ := Short.expand stream stride rawCell10333
noncomputable def rawCell10334 : ℕ := by
  run_tac
    let w := short (thin 10 0x1f1c01d5214e78f9731b12cc61aad0d255a174aab05c2e91ec50d168a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8711 : ℕ := Short.expand stream stride rawCell10334
noncomputable def rawCell10335 : ℕ := by
  run_tac
    let w := short (thin 35 0x4940096980e3e40047c70369c2059704068594b5701954cfb2a9a90aac09cb823994a79528801509d521497859710f12c40d10a3c7ca28d895881529895655b0bcab9c514e30d56257a0da924130941683495605d2a8bdb8ae3b41573ec2ae0b85e23d8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8712 : ℕ := Short.expand stream stride rawCell10335
noncomputable def rawCell10336 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3643)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8713 : ℕ := Short.expand stream stride rawCell10336
noncomputable def rawCell10337 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7642)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8714 : ℕ := Short.expand stream stride rawCell10337
noncomputable def rawCell10338 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7643)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8715 : ℕ := Short.expand stream stride rawCell10338
noncomputable def rawCell10339 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7644)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8716 : ℕ := Short.expand stream stride rawCell10339
noncomputable def rawCell10340 : ℕ := by
  run_tac
    let w := short (thin 10 0x1bc80186814e43d9733252cd6d05d4158ba30baaa7a62e915050cab0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8717 : ℕ := Short.expand stream stride rawCell10340
noncomputable def rawCell10341 : ℕ := by
  run_tac
    let w := short (thin 10 0x18180180614e66597287b2ccf305d09ed5a82b16b0242e8f4c50a2a0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8718 : ℕ := Short.expand stream stride rawCell10341
noncomputable def rawCell10342 : ℕ := by
  run_tac
    let w := short (thin 28 0x2f00111a8015f200e3030096f202534f2d59d4a516720f005430018534340ad55214778594b0f12899965b21ecad99295a60f560f305bada0af13da930562ccc2ea9bdb8bb3b41673ec2d2048529e98a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8719 : ℕ := Short.expand stream stride rawCell10342
private noncomputable def wireM83R28S0 : ℕ × ℕ := ⟨(t4896 + ((t4897 + ((t4898 + ((t4900 + ((t4901 + ((t4902 + ((t4903 + ((t4904 + ((t4905 + ((t4906 + ((t4907 + ((t4909 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8576 + ((t8577 + ((t8578 + ((t8580 + ((t8581 + ((t8582 + ((t8583 + ((t8584 + ((t8585 + ((t8586 + ((t8587 + ((t8589 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM83R28S0 : Bundle.Follows s 35184372088832 wireM83R28S0.1 wireM83R28S0.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM83R28S1 : ℕ × ℕ := ⟨(t4910 + ((t5014 + ((t5037 + ((t5049 + ((t5060 + ((t5124 + ((t5181 + ((t5251 + ((t5263 + ((t5285 + ((t5318 + ((t5324 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8590 + ((t8591 + ((t8592 + ((t8593 + ((t8594 + ((t8595 + ((t8596 + ((t8597 + ((t8598 + ((t8599 + ((t8606 + ((t8607 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM83R28S1 : Bundle.Follows s 35184372088832 wireM83R28S1.1 wireM83R28S1.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM83R28S2 : ℕ × ℕ := ⟨(t5340 + ((t5360 + ((t5410 + ((t5423 + ((t5435 + ((t5441 + ((t5449 + ((t5461 + ((t5506 + ((t5518 + ((t5538 + ((t5551 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8608 + ((t8609 + ((t8611 + ((t8612 + ((t8613 + ((t8614 + ((t8615 + ((t8616 + ((t8617 + ((t8618 + ((t8619 + ((t8621 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM83R28S2 : Bundle.Follows s 35184372088832 wireM83R28S2.1 wireM83R28S2.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM83R28S3 : ℕ × ℕ := ⟨(t5565 + ((t5576 + ((t5587 + ((t5600 + ((t5765 + ((t5773 + ((t5781 + ((t5787 + ((t5800 + ((t5806 + ((t5812 + ((t5818 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8622 + ((t8623 + ((t8624 + ((t8625 + ((t8626 + ((t8627 + ((t8628 + ((t8629 + ((t8630 + ((t8631 + ((t8632 + ((t8633 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM83R28S3 : Bundle.Follows s 35184372088832 wireM83R28S3.1 wireM83R28S3.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM83R28S4 : ℕ × ℕ := ⟨(t5831 + ((t5839 + ((t5845 + ((t5851 + ((t5859 + ((t5865 + ((t5871 + ((t5877 + ((t5890 + ((t5904 + ((t5910 + ((t5930 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8634 + ((t8636 + ((t8637 + ((t8638 + ((t8639 + ((t8640 + ((t8641 + ((t8642 + ((t8643 + ((t8644 + ((t8645 + ((t8646 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM83R28S4 : Bundle.Follows s 35184372088832 wireM83R28S4.1 wireM83R28S4.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM83R28S5 : ℕ × ℕ := ⟨(t5936 + ((t5942 + ((t5948 + ((t5963 + ((t5970 + ((t5983 + ((t5989 + ((t5998 + ((t6004 + ((t6010 + ((t6021 + ((t6027 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8647 + ((t8648 + ((t8649 + ((t8656 + ((t8657 + ((t8658 + ((t8659 + ((t8661 + ((t8662 + ((t8663 + ((t8664 + ((t8665 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM83R28S5 : Bundle.Follows s 35184372088832 wireM83R28S5.1 wireM83R28S5.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM83R28S6 : ℕ × ℕ := ⟨(t6034 + ((t6047 + ((t6053 + ((t6060 + ((t6066 + ((t6072 + ((t6084 + ((t6091 + ((t6097 + ((t6103 + ((t6109 + ((t6115 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8667 + ((t8668 + ((t8669 + ((t8670 + ((t8671 + ((t8672 + ((t8673 + ((t8674 + ((t8675 + ((t8676 + ((t8677 + ((t8678 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM83R28S6 : Bundle.Follows s 35184372088832 wireM83R28S6.1 wireM83R28S6.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM83R28S7 : ℕ × ℕ := ⟨(t6123 + ((t6129 + ((t3326 + ((t6132 + ((t6133 + ((t6134 + ((t3338 + ((t6135 + ((t6136 + ((t6137 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8679 + ((t8680 + ((t8699 + ((t8700 + ((t8701 + ((t8702 + ((t8713 + ((t8714 + ((t8715 + ((t8716 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM83R28S7 : Bundle.Follows s 35184372088832 wireM83R28S7.1 wireM83R28S7.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

lemma q8576 : Good s t8576 := Bundle.recover ready fiveMask_ok wiredM83R28S0 0 (by decide) t8576 q4896 (by decide +kernel) (by decide +kernel)
lemma q8577 : Good s t8577 := Bundle.recover ready fiveMask_ok wiredM83R28S0 5 (by decide) t8577 q4897 (by decide +kernel) (by decide +kernel)
lemma q8578 : Good s t8578 := Bundle.recover ready fiveMask_ok wiredM83R28S0 10 (by decide) t8578 q4898 (by decide +kernel) (by decide +kernel)
lemma q8579 : Good s t8579 := shift hs t8579 70370892742656 0x8400074e500030019670057d7000e0015d400583a00190015e500585e00130058f50031a5001a005928003202001a00590b0032040015005682003333001a0052320032ea00010059080033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8580 : Good s t8580 := Bundle.recover ready fiveMask_ok wiredM83R28S0 15 (by decide) t8580 q4900 (by decide +kernel) (by decide +kernel)
lemma q8581 : Good s t8581 := Bundle.recover ready fiveMask_ok wiredM83R28S0 20 (by decide) t8581 q4901 (by decide +kernel) (by decide +kernel)
lemma q8582 : Good s t8582 := Bundle.recover ready fiveMask_ok wiredM83R28S0 25 (by decide) t8582 q4902 (by decide +kernel) (by decide +kernel)
lemma q8583 : Good s t8583 := Bundle.recover ready fiveMask_ok wiredM83R28S0 30 (by decide) t8583 q4903 (by decide +kernel) (by decide +kernel)
lemma q8584 : Good s t8584 := Bundle.recover ready fiveMask_ok wiredM83R28S0 35 (by decide) t8584 q4904 (by decide +kernel) (by decide +kernel)
lemma q8585 : Good s t8585 := Bundle.recover ready fiveMask_ok wiredM83R28S0 40 (by decide) t8585 q4905 (by decide +kernel) (by decide +kernel)
lemma q8586 : Good s t8586 := Bundle.recover ready fiveMask_ok wiredM83R28S0 45 (by decide) t8586 q4906 (by decide +kernel) (by decide +kernel)
lemma q8587 : Good s t8587 := Bundle.recover ready fiveMask_ok wiredM83R28S0 50 (by decide) t8587 q4907 (by decide +kernel) (by decide +kernel)
lemma q8588 : Good s t8588 := shift hs t8588 70370893758464 0x93c0074e500030019240057d7000e00198900583a00190019d300585e0013005d330031a5001a00566e003202001a0059390032040015005d10003333001a0059410032ea0001005cd90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8589 : Good s t8589 := Bundle.recover ready fiveMask_ok wiredM83R28S0 55 (by decide) t8589 q4909 (by decide +kernel) (by decide +kernel)
lemma q8590 : Good s t8590 := Bundle.recover ready fiveMask_ok wiredM83R28S1 0 (by decide) t8590 q4910 (by decide +kernel) (by decide +kernel)
lemma q8591 : Good s t8591 := Bundle.recover ready fiveMask_ok wiredM83R28S1 5 (by decide) t8591 q5014 (by decide +kernel) (by decide +kernel)
lemma q8592 : Good s t8592 := Bundle.recover ready fiveMask_ok wiredM83R28S1 10 (by decide) t8592 q5037 (by decide +kernel) (by decide +kernel)
lemma q8593 : Good s t8593 := Bundle.recover ready fiveMask_ok wiredM83R28S1 15 (by decide) t8593 q5049 (by decide +kernel) (by decide +kernel)
lemma q8594 : Good s t8594 := Bundle.recover ready fiveMask_ok wiredM83R28S1 20 (by decide) t8594 q5060 (by decide +kernel) (by decide +kernel)
lemma q8595 : Good s t8595 := Bundle.recover ready fiveMask_ok wiredM83R28S1 25 (by decide) t8595 q5124 (by decide +kernel) (by decide +kernel)
lemma q8596 : Good s t8596 := Bundle.recover ready fiveMask_ok wiredM83R28S1 30 (by decide) t8596 q5181 (by decide +kernel) (by decide +kernel)
lemma q8597 : Good s t8597 := Bundle.recover ready fiveMask_ok wiredM83R28S1 35 (by decide) t8597 q5251 (by decide +kernel) (by decide +kernel)
lemma q8598 : Good s t8598 := Bundle.recover ready fiveMask_ok wiredM83R28S1 40 (by decide) t8598 q5263 (by decide +kernel) (by decide +kernel)
lemma q8599 : Good s t8599 := Bundle.recover ready fiveMask_ok wiredM83R28S1 45 (by decide) t8599 q5285 (by decide +kernel) (by decide +kernel)
lemma q8600 : Good s t8600 := shift hs t8600 70370925215745 0x98c0074e500030019cc0057d7000e0017af00583a0019001d4100585e00130059230031a5001a0056fd003202001a005a830032040015005aa8003333001a005ab70032ea0001005e4b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8601 : Good s t8601 := shift hs t8601 70370925215776 0x8d70074e5000300179a0057d7000e001a9300583a00190017af00585e001300596e0031a5001a005ab1003202001a0056fd0032040015005e5f003333001a005aa80032ea0001005ab70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8602 : Good s t8602 := shift hs t8602 70370925215744 0x5500074e5000800097e0057d700050009800057fa001c0008d700583a000900098c00585e001200214700323f0015002a92003192000a002231003290000f001f150031f4001800179a003202000d0019cc003204001a00226c0032a90007001cb700321e0005001f200032480002001a9300333300160017af0032ea000d001d410033b6000d005f7b0016ab001800596e0012d8001700592300130d000f005ab10017b800090056fd0013d10013005a830017f60013005bf10017f4001b0059670013bb0013005c1b0018260014005e5f00235e0005005aa8001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8603 : Good s t8603 := shift hs t8603 70370925215744 0xbb100587b001000097e0057d7000a0009800057fa00180008d700583a001700098c00585e000a0019d800349f000700214700323f0012002ac20031ac001d002a940031a80003002a920031920012002a800031cd0009002a8e0031ba0012001ec20031a6001800199c0031a5000d001cb60031db0019001f2e0031f90002002231003290001e001f150031f4000f00179a00320200160019cc003204001000226c0032a90003001cb700321e000d001f200032480018001a9300333300080017af0032ea000d001d410033b6001d005f7b0016ab000600592e00127c000300594b0012fc000600596e0012d8001200592300130d0017005bc4001a5b00090059610015e2001b005bbb001a8900020056fd0013d10002005a830017f6000b005bf10017f400010059670013bb0003005c1b001826000b005e5f00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8604 : Good s t8604 := shift hs t8604 70370925216768 0x9800074e50003001f150057d7000e001cb700583a0019001f2000585e0013005bcd0031a5001a005947003202001a0059370032040015005bf1003333001a0059670032ea0001005c1b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8605 : Good s t8605 := shift hs t8605 70370925215744 0x5500074e500020009950057e4001c00097e0057d700040009800057fa001b0008d700583a001600098c00585e000d0019d800349f001500214700323f000a002ac20031ac000a002a920031920015001ec20031a60018001cb60031db0005001f2e0031f900020022310032900013001f150031f4000900179a00320200180019cc003204001100226c0032a90014001cb700321e0002001f20003248000c001a9300333300060017af0032ea000b001d410033b6000b005f7b0016ab0007005bcd0016fc0018005bc4001a5b001b0059610015e20013005bbb001a89001400594700139a00180059370013970011005ab10017b8000e0056fd0013d1000b005a830017f6000b005bf10017f4001c0059670013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8606 : Good s t8606 := Bundle.recover ready fiveMask_ok wiredM83R28S1 50 (by decide) t8606 q5318 (by decide +kernel) (by decide +kernel)
lemma q8607 : Good s t8607 := Bundle.recover ready fiveMask_ok wiredM83R28S1 55 (by decide) t8607 q5324 (by decide +kernel) (by decide +kernel)
lemma q8608 : Good s t8608 := Bundle.recover ready fiveMask_ok wiredM83R28S2 0 (by decide) t8608 q5340 (by decide +kernel) (by decide +kernel)
lemma q8609 : Good s t8609 := Bundle.recover ready fiveMask_ok wiredM83R28S2 5 (by decide) t8609 q5360 (by decide +kernel) (by decide +kernel)
lemma q8610 : Good s t8610 := shift hs t8610 70370925248512 0x97e0074e500030022310057d7000e00179a00583a00190019cc00585e00130059210031a5001a005bf2003202001a005bf40032040015005ab1003333001a0056fd0032ea0001005a830033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8611 : Good s t8611 := Bundle.recover ready fiveMask_ok wiredM83R28S2 10 (by decide) t8611 q5410 (by decide +kernel) (by decide +kernel)
lemma q8612 : Good s t8612 := Bundle.recover ready fiveMask_ok wiredM83R28S2 15 (by decide) t8612 q5423 (by decide +kernel) (by decide +kernel)
lemma q8613 : Good s t8613 := Bundle.recover ready fiveMask_ok wiredM83R28S2 20 (by decide) t8613 q5435 (by decide +kernel) (by decide +kernel)
lemma q8614 : Good s t8614 := Bundle.recover ready fiveMask_ok wiredM83R28S2 25 (by decide) t8614 q5441 (by decide +kernel) (by decide +kernel)
lemma q8615 : Good s t8615 := Bundle.recover ready fiveMask_ok wiredM83R28S2 30 (by decide) t8615 q5449 (by decide +kernel) (by decide +kernel)
lemma q8616 : Good s t8616 := Bundle.recover ready fiveMask_ok wiredM83R28S2 35 (by decide) t8616 q5461 (by decide +kernel) (by decide +kernel)
noncomputable def cells159 : List ℕ := [rawCell10176, rawCell10177, rawCell10178, rawCell10179, rawCell10180, rawCell10181, rawCell10182, rawCell10183, rawCell10184, rawCell10185, rawCell10186, rawCell10187, rawCell10188, rawCell10189, rawCell10190, rawCell10191, rawCell10192, rawCell10193, rawCell10194, rawCell10195, rawCell10196, rawCell10197, rawCell10198, rawCell10199, rawCell10200, rawCell10201, rawCell10202, rawCell10203, rawCell10204, rawCell10205, rawCell10206, rawCell10207, rawCell10208, rawCell10209, rawCell10210, rawCell10211, rawCell10212, rawCell10213, rawCell10214, rawCell10215, rawCell10216, rawCell10217, rawCell10218, rawCell10219, rawCell10220, rawCell10221, rawCell10222, rawCell10223, rawCell10224, rawCell10225, rawCell10226, rawCell10227, rawCell10228, rawCell10229, rawCell10230, rawCell10231, rawCell10232, rawCell10233, rawCell10234, rawCell10235, rawCell10236, rawCell10237, rawCell10238, rawCell10239]
noncomputable def group159 : Short.Bucket s stream stride := ⟨cells159,by decide +kernel,directPush (x:=rawCell10176) (by decide +kernel) q8553 (directPush (x:=rawCell10177) (by decide +kernel) q8554 (directPush (x:=rawCell10178) (by decide +kernel) q8555 (directPush (x:=rawCell10179) (by decide +kernel) q8556 (directPush (x:=rawCell10180) (by decide +kernel) q8557 (directPush (x:=rawCell10181) (by decide +kernel) q8558 (directPush (x:=rawCell10182) (by decide +kernel) q8559 (directPush (x:=rawCell10183) (by decide +kernel) q8560 (directPush (x:=rawCell10184) (by decide +kernel) q8561 (directPush (x:=rawCell10185) (by decide +kernel) q8562 (directPush (x:=rawCell10186) (by decide +kernel) q8563 (directPush (x:=rawCell10187) (by decide +kernel) q8564 (directPush (x:=rawCell10188) (by decide +kernel) q8565 (directPush (x:=rawCell10189) (by decide +kernel) q8566 (directPush (x:=rawCell10190) (by decide +kernel) q8567 (directPush (x:=rawCell10191) (by decide +kernel) q8568 (directPush (x:=rawCell10192) (by decide +kernel) q8569 (directPush (x:=rawCell10193) (by decide +kernel) q8570 (directPush (x:=rawCell10194) (by decide +kernel) q8571 (directPush (x:=rawCell10195) (by decide +kernel) q8572 (directPush (x:=rawCell10196) (by decide +kernel) q8573 (directPush (x:=rawCell10197) (by decide +kernel) q8574 (directPush (x:=rawCell10198) (by decide +kernel) q8575 (directPush (x:=rawCell10199) (by decide +kernel) q8576 (directPush (x:=rawCell10200) (by decide +kernel) q8577 (directPush (x:=rawCell10201) (by decide +kernel) q8578 (directPush (x:=rawCell10202) (by decide +kernel) q8579 (directPush (x:=rawCell10203) (by decide +kernel) q8580 (directPush (x:=rawCell10204) (by decide +kernel) q8581 (directPush (x:=rawCell10205) (by decide +kernel) q8582 (directPush (x:=rawCell10206) (by decide +kernel) q8583 (directPush (x:=rawCell10207) (by decide +kernel) q8584 (directPush (x:=rawCell10208) (by decide +kernel) q8585 (directPush (x:=rawCell10209) (by decide +kernel) q8586 (directPush (x:=rawCell10210) (by decide +kernel) q8587 (directPush (x:=rawCell10211) (by decide +kernel) q8588 (directPush (x:=rawCell10212) (by decide +kernel) q8589 (directPush (x:=rawCell10213) (by decide +kernel) q8590 (directPush (x:=rawCell10214) (by decide +kernel) q8591 (directPush (x:=rawCell10215) (by decide +kernel) q8592 (directPush (x:=rawCell10216) (by decide +kernel) q8593 (directPush (x:=rawCell10217) (by decide +kernel) q8594 (directPush (x:=rawCell10218) (by decide +kernel) q8595 (directPush (x:=rawCell10219) (by decide +kernel) q8596 (directPush (x:=rawCell10220) (by decide +kernel) q8597 (directPush (x:=rawCell10221) (by decide +kernel) q8598 (directPush (x:=rawCell10222) (by decide +kernel) q8599 (directPush (x:=rawCell10223) (by decide +kernel) q8600 (directPush (x:=rawCell10224) (by decide +kernel) q8601 (directPush (x:=rawCell10225) (by decide +kernel) q8602 (directPush (x:=rawCell10226) (by decide +kernel) q8603 (directPush (x:=rawCell10227) (by decide +kernel) q8604 (directPush (x:=rawCell10228) (by decide +kernel) q8605 (directPush (x:=rawCell10229) (by decide +kernel) q8606 (directPush (x:=rawCell10230) (by decide +kernel) q8607 (directPush (x:=rawCell10231) (by decide +kernel) q8608 (directPush (x:=rawCell10232) (by decide +kernel) q8609 (directPush (x:=rawCell10233) (by decide +kernel) q8610 (directPush (x:=rawCell10234) (by decide +kernel) q8611 (directPush (x:=rawCell10235) (by decide +kernel) q8612 (directPush (x:=rawCell10236) (by decide +kernel) q8613 (directPush (x:=rawCell10237) (by decide +kernel) q8614 (directPush (x:=rawCell10238) (by decide +kernel) q8615 (directPush (x:=rawCell10239) (by decide +kernel) q8616 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q8617 : Good s t8617 := Bundle.recover ready fiveMask_ok wiredM83R28S2 40 (by decide) t8617 q5506 (by decide +kernel) (by decide +kernel)
lemma q8618 : Good s t8618 := Bundle.recover ready fiveMask_ok wiredM83R28S2 45 (by decide) t8618 q5518 (by decide +kernel) (by decide +kernel)
lemma q8619 : Good s t8619 := Bundle.recover ready fiveMask_ok wiredM83R28S2 50 (by decide) t8619 q5538 (by decide +kernel) (by decide +kernel)
lemma q8620 : Good s t8620 := shift hs t8620 70370926264320 0x9950074e50003001ec20057d7000e001cb600583a0019001f2e00585e0013005bfb0031a5001a00592e003202001a00594b0032040015005bc4003333001a0059610032ea0001005bbb0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8621 : Good s t8621 := Bundle.recover ready fiveMask_ok wiredM83R28S2 55 (by decide) t8621 q5551 (by decide +kernel) (by decide +kernel)
lemma q8622 : Good s t8622 := Bundle.recover ready fiveMask_ok wiredM83R28S3 0 (by decide) t8622 q5565 (by decide +kernel) (by decide +kernel)
lemma q8623 : Good s t8623 := Bundle.recover ready fiveMask_ok wiredM83R28S3 5 (by decide) t8623 q5576 (by decide +kernel) (by decide +kernel)
lemma q8624 : Good s t8624 := Bundle.recover ready fiveMask_ok wiredM83R28S3 10 (by decide) t8624 q5587 (by decide +kernel) (by decide +kernel)
lemma q8625 : Good s t8625 := Bundle.recover ready fiveMask_ok wiredM83R28S3 15 (by decide) t8625 q5600 (by decide +kernel) (by decide +kernel)
lemma q8626 : Good s t8626 := Bundle.recover ready fiveMask_ok wiredM83R28S3 20 (by decide) t8626 q5765 (by decide +kernel) (by decide +kernel)
lemma q8627 : Good s t8627 := Bundle.recover ready fiveMask_ok wiredM83R28S3 25 (by decide) t8627 q5773 (by decide +kernel) (by decide +kernel)
lemma q8628 : Good s t8628 := Bundle.recover ready fiveMask_ok wiredM83R28S3 30 (by decide) t8628 q5781 (by decide +kernel) (by decide +kernel)
lemma q8629 : Good s t8629 := Bundle.recover ready fiveMask_ok wiredM83R28S3 35 (by decide) t8629 q5787 (by decide +kernel) (by decide +kernel)
lemma q8630 : Good s t8630 := Bundle.recover ready fiveMask_ok wiredM83R28S3 40 (by decide) t8630 q5800 (by decide +kernel) (by decide +kernel)
lemma q8631 : Good s t8631 := Bundle.recover ready fiveMask_ok wiredM83R28S3 45 (by decide) t8631 q5806 (by decide +kernel) (by decide +kernel)
lemma q8632 : Good s t8632 := Bundle.recover ready fiveMask_ok wiredM83R28S3 50 (by decide) t8632 q5812 (by decide +kernel) (by decide +kernel)
lemma q8633 : Good s t8633 := Bundle.recover ready fiveMask_ok wiredM83R28S3 55 (by decide) t8633 q5818 (by decide +kernel) (by decide +kernel)
lemma q8634 : Good s t8634 := Bundle.recover ready fiveMask_ok wiredM83R28S4 0 (by decide) t8634 q5831 (by decide +kernel) (by decide +kernel)
lemma q8635 : Good s t8635 := shift hs t8635 70370958770176 0xbb10074e50003002a940057d7000e002a8000583a0019002a8e00585e00130063010031a5001a006310003202001a00632400320400150064be003333001a0063520032ea00010064c80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8636 : Good s t8636 := Bundle.recover ready fiveMask_ok wiredM83R28S4 5 (by decide) t8636 q5839 (by decide +kernel) (by decide +kernel)
lemma q8637 : Good s t8637 := Bundle.recover ready fiveMask_ok wiredM83R28S4 10 (by decide) t8637 q5845 (by decide +kernel) (by decide +kernel)
lemma q8638 : Good s t8638 := Bundle.recover ready fiveMask_ok wiredM83R28S4 15 (by decide) t8638 q5851 (by decide +kernel) (by decide +kernel)
lemma q8639 : Good s t8639 := Bundle.recover ready fiveMask_ok wiredM83R28S4 20 (by decide) t8639 q5859 (by decide +kernel) (by decide +kernel)
lemma q8640 : Good s t8640 := Bundle.recover ready fiveMask_ok wiredM83R28S4 25 (by decide) t8640 q5865 (by decide +kernel) (by decide +kernel)
lemma q8641 : Good s t8641 := Bundle.recover ready fiveMask_ok wiredM83R28S4 30 (by decide) t8641 q5871 (by decide +kernel) (by decide +kernel)
lemma q8642 : Good s t8642 := Bundle.recover ready fiveMask_ok wiredM83R28S4 35 (by decide) t8642 q5877 (by decide +kernel) (by decide +kernel)
lemma q8643 : Good s t8643 := Bundle.recover ready fiveMask_ok wiredM83R28S4 40 (by decide) t8643 q5890 (by decide +kernel) (by decide +kernel)
lemma q8644 : Good s t8644 := Bundle.recover ready fiveMask_ok wiredM83R28S4 45 (by decide) t8644 q5904 (by decide +kernel) (by decide +kernel)
lemma q8645 : Good s t8645 := Bundle.recover ready fiveMask_ok wiredM83R28S4 50 (by decide) t8645 q5910 (by decide +kernel) (by decide +kernel)
lemma q8646 : Good s t8646 := Bundle.recover ready fiveMask_ok wiredM83R28S4 55 (by decide) t8646 q5930 (by decide +kernel) (by decide +kernel)
lemma q8647 : Good s t8647 := Bundle.recover ready fiveMask_ok wiredM83R28S5 0 (by decide) t8647 q5936 (by decide +kernel) (by decide +kernel)
lemma q8648 : Good s t8648 := Bundle.recover ready fiveMask_ok wiredM83R28S5 5 (by decide) t8648 q5942 (by decide +kernel) (by decide +kernel)
lemma q8649 : Good s t8649 := Bundle.recover ready fiveMask_ok wiredM83R28S5 10 (by decide) t8649 q5948 (by decide +kernel) (by decide +kernel)
lemma q8650 : Good s t8650 := shift hs t8650 70371965403137 0xa790074e50003001e080057d7000e001e1300583a001900213700585e0013005d750031a5001a005ad5003202001a005e6a0032040015005e73003333001a005e830032ea00010062190033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8651 : Good s t8651 := shift hs t8651 70371965403168 0xa100074e50003001db80057d7000e0020e500583a0019001e1300585e0013005d820031a5001a005e5c003202001a005ad50032040015006230003333001a005e730032ea0001005e830033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8652 : Good s t8652 := shift hs t8652 70371965403136 0x6af0074e50008000a750057d70005000a770057fa001c000a1000583a0009000a7900585e001200269c00323f0015002947003192000a0025f4003290000f0022fb0031f40018001db8003202000d001e08003204001a00260d0032a9000700231500321e00050022fa00324800020020e50033330016001e130032ea000d0021370033b6000d0062b10016ab0018005d820012d80017005d7500130d000f005e5c0017b80009005ad50013d10013005e6a0017f60013005fab0017f4001b005db20013bb0013005fc9001826001400623000235e0005005e73001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8653 : Good s t8653 := shift hs t8653 70371965403136 0xb5f00587b0010000a750057d7000a000a770057fa0018000a1000583a0017000a7900585e000a001f3a00349f000700269c00323f00120029670031ac001d00297a0031a8000300294700319200120029810031cd00090029a40031ba00120022b40031a60018001dc90031a5000d0022c60031db00190022c50031f900020025f4003290001e0022fb0031f4000f001db80032020016001e08003204001000260d0032a9000300231500321e000d0022fa00324800180020e50033330008001e130032ea000d0021370033b6001d0062b10016ab0006005d5300127c0003005d4d0012fc0006005d820012d80012005d7500130d0017005f6d001a5b0009005d5c0015e2001b005f75001a890002005ad50013d10002005e6a0017f6000b005fab0017f40001005db20013bb0003005fc9001826000b00623000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8654 : Good s t8654 := shift hs t8654 70371965404160 0xa770074e500030022fb0057d7000e00231500583a00190022fa00585e0013005f780031a5001a005da6003202001a005d9c0032040015005fab003333001a005db20032ea0001005fc90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8655 : Good s t8655 := shift hs t8655 70371965403136 0x6af0074e50002000a6f0057e4001c000a750057d70004000a770057fa001b000a1000583a0016000a7900585e000d001f3a00349f001500269c00323f000a0029670031ac000a00294700319200150022b40031a600180022c60031db00050022c50031f900020025f400329000130022fb0031f40009001db80032020018001e08003204001100260d0032a9001400231500321e00020022fa003248000c0020e50033330006001e130032ea000b0021370033b6000b0062b10016ab0007005f780016fc0018005f6d001a5b001b005d5c0015e20013005f75001a890014005da600139a0018005d9c0013970011005e5c0017b8000e005ad50013d1000b005e6a0017f6000b005fab0017f4001c005db20013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8656 : Good s t8656 := Bundle.recover ready fiveMask_ok wiredM83R28S5 15 (by decide) t8656 q5963 (by decide +kernel) (by decide +kernel)
lemma q8657 : Good s t8657 := Bundle.recover ready fiveMask_ok wiredM83R28S5 20 (by decide) t8657 q5970 (by decide +kernel) (by decide +kernel)
lemma q8658 : Good s t8658 := Bundle.recover ready fiveMask_ok wiredM83R28S5 25 (by decide) t8658 q5983 (by decide +kernel) (by decide +kernel)
lemma q8659 : Good s t8659 := Bundle.recover ready fiveMask_ok wiredM83R28S5 30 (by decide) t8659 q5989 (by decide +kernel) (by decide +kernel)
lemma q8660 : Good s t8660 := shift hs t8660 70371965435904 0xa750074e500030025f40057d7000e001db800583a0019001e0800585e0013005d520031a5001a005f7d003202001a005f6b0032040015005e5c003333001a005ad50032ea0001005e6a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8661 : Good s t8661 := Bundle.recover ready fiveMask_ok wiredM83R28S5 35 (by decide) t8661 q5998 (by decide +kernel) (by decide +kernel)
lemma q8662 : Good s t8662 := Bundle.recover ready fiveMask_ok wiredM83R28S5 40 (by decide) t8662 q6004 (by decide +kernel) (by decide +kernel)
lemma q8663 : Good s t8663 := Bundle.recover ready fiveMask_ok wiredM83R28S5 45 (by decide) t8663 q6010 (by decide +kernel) (by decide +kernel)
lemma q8664 : Good s t8664 := Bundle.recover ready fiveMask_ok wiredM83R28S5 50 (by decide) t8664 q6021 (by decide +kernel) (by decide +kernel)
lemma q8665 : Good s t8665 := Bundle.recover ready fiveMask_ok wiredM83R28S5 55 (by decide) t8665 q6027 (by decide +kernel) (by decide +kernel)
lemma q8666 : Good s t8666 := shift hs t8666 70371966451712 0xa6f0074e500030022b40057d7000e0022c600583a00190022c500585e0013005f470031a5001a005d53003202001a005d4d0032040015005f6d003333001a005d5c0032ea0001005f750033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8667 : Good s t8667 := Bundle.recover ready fiveMask_ok wiredM83R28S6 0 (by decide) t8667 q6034 (by decide +kernel) (by decide +kernel)
lemma q8668 : Good s t8668 := Bundle.recover ready fiveMask_ok wiredM83R28S6 5 (by decide) t8668 q6047 (by decide +kernel) (by decide +kernel)
lemma q8669 : Good s t8669 := Bundle.recover ready fiveMask_ok wiredM83R28S6 10 (by decide) t8669 q6053 (by decide +kernel) (by decide +kernel)
lemma q8670 : Good s t8670 := Bundle.recover ready fiveMask_ok wiredM83R28S6 15 (by decide) t8670 q6060 (by decide +kernel) (by decide +kernel)
lemma q8671 : Good s t8671 := Bundle.recover ready fiveMask_ok wiredM83R28S6 20 (by decide) t8671 q6066 (by decide +kernel) (by decide +kernel)
lemma q8672 : Good s t8672 := Bundle.recover ready fiveMask_ok wiredM83R28S6 25 (by decide) t8672 q6072 (by decide +kernel) (by decide +kernel)
lemma q8673 : Good s t8673 := Bundle.recover ready fiveMask_ok wiredM83R28S6 30 (by decide) t8673 q6084 (by decide +kernel) (by decide +kernel)
lemma q8674 : Good s t8674 := Bundle.recover ready fiveMask_ok wiredM83R28S6 35 (by decide) t8674 q6091 (by decide +kernel) (by decide +kernel)
lemma q8675 : Good s t8675 := Bundle.recover ready fiveMask_ok wiredM83R28S6 40 (by decide) t8675 q6097 (by decide +kernel) (by decide +kernel)
lemma q8676 : Good s t8676 := Bundle.recover ready fiveMask_ok wiredM83R28S6 45 (by decide) t8676 q6103 (by decide +kernel) (by decide +kernel)
lemma q8677 : Good s t8677 := Bundle.recover ready fiveMask_ok wiredM83R28S6 50 (by decide) t8677 q6109 (by decide +kernel) (by decide +kernel)
lemma q8678 : Good s t8678 := Bundle.recover ready fiveMask_ok wiredM83R28S6 55 (by decide) t8678 q6115 (by decide +kernel) (by decide +kernel)
lemma q8679 : Good s t8679 := Bundle.recover ready fiveMask_ok wiredM83R28S7 0 (by decide) t8679 q6123 (by decide +kernel) (by decide +kernel)
lemma q8680 : Good s t8680 := Bundle.recover ready fiveMask_ok wiredM83R28S7 5 (by decide) t8680 q6129 (by decide +kernel) (by decide +kernel)
noncomputable def cells160 : List ℕ := [rawCell10240, rawCell10241, rawCell10242, rawCell10243, rawCell10244, rawCell10245, rawCell10246, rawCell10247, rawCell10248, rawCell10249, rawCell10250, rawCell10251, rawCell10252, rawCell10253, rawCell10254, rawCell10255, rawCell10256, rawCell10257, rawCell10258, rawCell10259, rawCell10260, rawCell10261, rawCell10262, rawCell10263, rawCell10264, rawCell10265, rawCell10266, rawCell10267, rawCell10268, rawCell10269, rawCell10270, rawCell10271, rawCell10272, rawCell10273, rawCell10274, rawCell10275, rawCell10276, rawCell10277, rawCell10278, rawCell10279, rawCell10280, rawCell10281, rawCell10282, rawCell10283, rawCell10284, rawCell10285, rawCell10286, rawCell10287, rawCell10288, rawCell10289, rawCell10290, rawCell10291, rawCell10292, rawCell10293, rawCell10294, rawCell10295, rawCell10296, rawCell10297, rawCell10298, rawCell10299, rawCell10300, rawCell10301, rawCell10302, rawCell10303]
noncomputable def group160 : Short.Bucket s stream stride := ⟨cells160,by decide +kernel,directPush (x:=rawCell10240) (by decide +kernel) q8617 (directPush (x:=rawCell10241) (by decide +kernel) q8618 (directPush (x:=rawCell10242) (by decide +kernel) q8619 (directPush (x:=rawCell10243) (by decide +kernel) q8620 (directPush (x:=rawCell10244) (by decide +kernel) q8621 (directPush (x:=rawCell10245) (by decide +kernel) q8622 (directPush (x:=rawCell10246) (by decide +kernel) q8623 (directPush (x:=rawCell10247) (by decide +kernel) q8624 (directPush (x:=rawCell10248) (by decide +kernel) q8625 (directPush (x:=rawCell10249) (by decide +kernel) q8626 (directPush (x:=rawCell10250) (by decide +kernel) q8627 (directPush (x:=rawCell10251) (by decide +kernel) q8628 (directPush (x:=rawCell10252) (by decide +kernel) q8629 (directPush (x:=rawCell10253) (by decide +kernel) q8630 (directPush (x:=rawCell10254) (by decide +kernel) q8631 (directPush (x:=rawCell10255) (by decide +kernel) q8632 (directPush (x:=rawCell10256) (by decide +kernel) q8633 (directPush (x:=rawCell10257) (by decide +kernel) q8634 (directPush (x:=rawCell10258) (by decide +kernel) q8635 (directPush (x:=rawCell10259) (by decide +kernel) q8636 (directPush (x:=rawCell10260) (by decide +kernel) q8637 (directPush (x:=rawCell10261) (by decide +kernel) q8638 (directPush (x:=rawCell10262) (by decide +kernel) q8639 (directPush (x:=rawCell10263) (by decide +kernel) q8640 (directPush (x:=rawCell10264) (by decide +kernel) q8641 (directPush (x:=rawCell10265) (by decide +kernel) q8642 (directPush (x:=rawCell10266) (by decide +kernel) q8643 (directPush (x:=rawCell10267) (by decide +kernel) q8644 (directPush (x:=rawCell10268) (by decide +kernel) q8645 (directPush (x:=rawCell10269) (by decide +kernel) q8646 (directPush (x:=rawCell10270) (by decide +kernel) q8647 (directPush (x:=rawCell10271) (by decide +kernel) q8648 (directPush (x:=rawCell10272) (by decide +kernel) q8649 (directPush (x:=rawCell10273) (by decide +kernel) q8650 (directPush (x:=rawCell10274) (by decide +kernel) q8651 (directPush (x:=rawCell10275) (by decide +kernel) q8652 (directPush (x:=rawCell10276) (by decide +kernel) q8653 (directPush (x:=rawCell10277) (by decide +kernel) q8654 (directPush (x:=rawCell10278) (by decide +kernel) q8655 (directPush (x:=rawCell10279) (by decide +kernel) q8656 (directPush (x:=rawCell10280) (by decide +kernel) q8657 (directPush (x:=rawCell10281) (by decide +kernel) q8658 (directPush (x:=rawCell10282) (by decide +kernel) q8659 (directPush (x:=rawCell10283) (by decide +kernel) q8660 (directPush (x:=rawCell10284) (by decide +kernel) q8661 (directPush (x:=rawCell10285) (by decide +kernel) q8662 (directPush (x:=rawCell10286) (by decide +kernel) q8663 (directPush (x:=rawCell10287) (by decide +kernel) q8664 (directPush (x:=rawCell10288) (by decide +kernel) q8665 (directPush (x:=rawCell10289) (by decide +kernel) q8666 (directPush (x:=rawCell10290) (by decide +kernel) q8667 (directPush (x:=rawCell10291) (by decide +kernel) q8668 (directPush (x:=rawCell10292) (by decide +kernel) q8669 (directPush (x:=rawCell10293) (by decide +kernel) q8670 (directPush (x:=rawCell10294) (by decide +kernel) q8671 (directPush (x:=rawCell10295) (by decide +kernel) q8672 (directPush (x:=rawCell10296) (by decide +kernel) q8673 (directPush (x:=rawCell10297) (by decide +kernel) q8674 (directPush (x:=rawCell10298) (by decide +kernel) q8675 (directPush (x:=rawCell10299) (by decide +kernel) q8676 (directPush (x:=rawCell10300) (by decide +kernel) q8677 (directPush (x:=rawCell10301) (by decide +kernel) q8678 (directPush (x:=rawCell10302) (by decide +kernel) q8679 (directPush (x:=rawCell10303) (by decide +kernel) q8680 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q8681 : Good s t8681 := shift hs t8681 70371998957568 0xb5f0074e5000300297a0057d7000e00298100583a00190029a400585e00130062860031a5001a00628a003202001a0062980032040015006424003333001a0062a40032ea000100644c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8682 : Good s t8682 := shift hs t8682 70373039144960 0xbb00074e50003002bad0057d7000e002b9700583a0019002bca00585e00130066050031a5001a006629003202001a00660d0032040015006813003333001a0066280032ea00010068060033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8683 : Good s t8683 := shift hs t8683 70403103916035 0x7ec0074e500030013960057d7000e00120600583a00190017bd00585e00130050520031a5001a004ff9003202001a0054da00320400150054c2003333001a0054e70032ea00010059580033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8684 : Good s t8684 := shift hs t8684 70403103916097 0x6320074e50003000efb0057d7000e0011f800583a00190011a800585e0013004a830031a5001a004f8d003202001a004fa80032040015005421003333001a0054970032ea00010054c20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8685 : Good s t8685 := shift hs t8685 70403103916128 0x7480074e5000300117a0057d7000e0014ec00583a00190011f800585e0013004f050031a5001a00538e003202001a004f8d0032040015005892003333001a0054210032ea00010054970033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8686 : Good s t8686 := shift hs t8686 70403103916096 0x2280074e500080005b90057d700050005d10057fa001c00074800583a000900063200585e00120017a800323f0015001130003192000a001131003290000f000ed60031f4001800117a003202000d000efb003204001a00154f0032a9000700118600321e0005000f4f00324800020014ec00333300160011f80032ea000d0011a80033b6000d004f3a0016ab0018004f050012d80017004a8300130d000f00538e0017b80009004f8d0013d10013004fa80017f600130053ab0017f4001b004f820013bb0013004f68001826001400589200235e0005005421001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8687 : Good s t8687 := shift hs t8687 70403103916096 0x62800587b00100005b90057d7000a0005d10057fa001800074800583a001700063200585e000a000cc200349f00070017a800323f0012000fb70031ac001d0010fe0031a8000300113000319200120014370031cd000900112a0031ba0012000eaa0031a60018000ecf0031a5000d00113a0031db0019000ef30031f90002001131003290001e000ed60031f4000f00117a0032020016000efb003204001000154f0032a9000300118600321e000d000f4f00324800180014ec00333300080011f80032ea000d0011a80033b6001d004f3a0016ab0006004ef300127c0003004a8d0012fc0006004f050012d80012004a8300130d0017005369001a5b0009004f290015e2001b004f39001a890002004f8d0013d10002004fa80017f6000b0053ab0017f40001004f820013bb0003004f68001826000b00589200235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8688 : Good s t8688 := shift hs t8688 70403103917058 0x67b0074e500030010e30057d7000e000f4100583a00190013b400585e00130050a00031a5001a004b0d003202001a0050bd0032040015004f68003333001a004fdf0032ea00010054fc0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8689 : Good s t8689 := shift hs t8689 70403103917089 0x4f80074e50003000d210057d7000e000f4f00583a0019000f4100585e0013004b690031a5001a004ab8003202001a004b0d0032040015004f82003333001a004f680032ea0001004fdf0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8690 : Good s t8690 := shift hs t8690 70403103917120 0x5d10074e50003000ed60057d7000e00118600583a0019000f4f00585e0013004f6a0031a5001a004f25003202001a004ab800320400150053ab003333001a004f820032ea0001004f680033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8691 : Good s t8691 := shift hs t8691 70403103917088 0x16c0074e500080004e10057d700050006500057fa001c0005d100583a00090004f800585e001200144e00323f001500175f003192000a001251003290000f00125b0031f40018000ed6003202000d000d21003204001a00172a0032a9000700154f00321e000500129500324800020011860033330016000f4f0032ea000d000f410033b6000d004a8e0016ab0018004f6a0012d80017004b6900130d000f004f250017b80009004ab80013d10013004b0d0017f600130057fb0017f4001b0053ef0013bb001300508500182600140053ab00235e0005004f82001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8692 : Good s t8692 := shift hs t8692 70403103917088 0x54400587b00100004e10057d7000a0006500057fa00180005d100583a00170004f800585e000a000bec00349f000700144e00323f0012000e790031ac001d000ecb0031a8000300175f00319200120011300031cd0009000f040031ba0012000d050031a60018000f370031a5000d000ecf0031db0019000d010031f90002001251003290001e00125b0031f4000f000ed60032020016000d21003204001000172a0032a9000300154f00321e000d00129500324800180011860033330008000f4f0032ea000d000f410033b6001d004a8e0016ab0006004a2200127c00030045e80012fc0006004f6a0012d80012004b6900130d0017004f05001a5b0009004a830015e2001b004ac6001a890002004ab80013d10002004b0d0017f6000b0057fb0017f400010053ef0013bb0003005085001826000b0053ab00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8693 : Good s t8693 := shift hs t8693 70403103918081 0x6fd0074e500030013a40057d7000e00129500583a001900145300585e00130055cb0031a5001a00500a003202001a0055bc00320400150053ef003333001a0050850032ea00010055da0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8694 : Good s t8694 := shift hs t8694 70403103918112 0x6500074e5000300125b0057d7000e00154f00583a001900129500585e00130053d10031a5001a0053bd003202001a00500a00320400150057fb003333001a0053ef0032ea00010050850033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8695 : Good s t8695 := shift hs t8695 70403103918080 0x30f0074e500080007c70057d700050008db0057fa001c00065000583a00090006fd00585e0012001c3800323f0015001fb1003192000a00203b003290000f0020960031f4001800125b003202000d0013a4003204001a0023870032a9000700172a00321e0005001792003248000200154f00333300160012950032ea000d0014530033b6000d0055600016ab00180053d10012d800170055cb00130d000f0053bd0017b8000900500a0013d100130055bc0017f60013005ac30017f4001b0057380013bb0013005a0000182600140057fb00235e00050053ef001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8696 : Good s t8696 := shift hs t8696 70403103918080 0x80e00587b00100007c70057d7000a0008db0057fa001800065000583a00170006fd00585e000a000f9b00349f0007001c3800323f00120014050031ac001d001c3b0031a80003001fb1003192001200175f0031cd0009001be60031ba00120012d00031a600180016190031a5000d000f370031db00190011690031f9000200203b003290001e0020960031f4000f00125b00320200160013a400320400100023870032a9000300172a00321e000d001792003248001800154f00333300080012950032ea000d0014530033b6001d0055600016ab0006004f0900127c000300511e0012fc00060053d10012d800120055cb00130d0017004f6a001a5b0009004b690015e2001b0050a0001a89000200500a0013d100020055bc0017f6000b005ac30017f400010057380013bb0003005a00001826000b0057fb00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8697 : Good s t8697 := shift hs t8697 70403103919104 0x8db0074e500030020960057d7000e00172a00583a001900179200585e0013005c220031a5001a00586d003202001a0058700032040015005ac3003333001a0057380032ea0001005a000033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8698 : Good s t8698 := shift hs t8698 70403103918080 0x30f0074e500020006d90057e4001c0007c70057d700040008db0057fa001b00065000583a00160006fd00585e000d000f9b00349f0015001c3800323f000a0014050031ac000a001fb100319200150012d00031a60018000f370031db00050011690031f9000200203b00329000130020960031f4000900125b00320200180013a400320400110023870032a9001400172a00321e0002001792003248000c00154f00333300060012950032ea000b0014530033b6000b0055600016ab0007005c220016fc0018004f6a001a5b001b004b690015e200130050a0001a89001400586d00139a001800587000139700110053bd0017b8000e00500a0013d1000b0055bc0017f6000b005ac30017f4001c0057380013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8699 : Good s t8699 := Bundle.recover ready fiveMask_ok wiredM83R28S7 10 (by decide) t8699 q3326 (by decide +kernel) (by decide +kernel)
lemma q8700 : Good s t8700 := Bundle.recover ready fiveMask_ok wiredM83R28S7 15 (by decide) t8700 q6132 (by decide +kernel) (by decide +kernel)
lemma q8701 : Good s t8701 := Bundle.recover ready fiveMask_ok wiredM83R28S7 20 (by decide) t8701 q6133 (by decide +kernel) (by decide +kernel)
lemma q8702 : Good s t8702 := Bundle.recover ready fiveMask_ok wiredM83R28S7 25 (by decide) t8702 q6134 (by decide +kernel) (by decide +kernel)
lemma q8703 : Good s t8703 := shift hs t8703 70403103948802 0x68c0074e5000300145e0057d7000e000edf00583a001900139600585e0013004c230031a5001a004fe3003202001a0054e50032040015004fa8003333001a004ff90032ea00010054da0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8704 : Good s t8704 := shift hs t8704 70403103948833 0x5030074e50003000f090057d7000e000efb00583a0019000edf00585e00130045e80031a5001a004f62003202001a004fe30032040015004f8d003333001a004fa80032ea0001004ff90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8705 : Good s t8705 := shift hs t8705 70403103948832 0x1560074e500080006060057d700050004e10057fa001c0005b900583a000900050300585e001200141200323f0015000ecb003192000a0015a3003290000f0012510031f40018001131003202000d000f09003204001a00125b0032a90007000ed600321e0005000d21003248000200117a0033330016000efb0032ea000d000edf0033b6000d004fe00016ab0018004a220012d800170045e800130d000f0053a10017b80009004f620013d10013004fe30017f60013004f250017f4001b004ab80013bb0013004b0d001826001400538e00235e0005004f8d001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8706 : Good s t8706 := shift hs t8706 70403103948832 0x52500587b00100006060057d7000a0004e10057fa00180005b900583a001700050300585e000a000bc300349f000700141200323f0012000d4e0031ac001d00115c0031a80003000ecb00319200120010fe0031cd0009000eb00031ba00120010440031a60018000d050031a5000d000eaa0031db0019000d060031f900020015a3003290001e0012510031f4000f0011310032020016000f09003204001000125b0032a90003000ed600321e000d000d21003248001800117a0033330008000efb0032ea000d000edf0033b6001d004fe00016ab0006004f4b00127c0003004b3e0012fc0006004a220012d800120045e800130d0017004ef3001a5b0009004a8d0015e2001b004aaa001a890002004f620013d10002004fe30017f6000b004f250017f40001004ab80013bb0003004b0d001826000b00538e00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8707 : Good s t8707 := shift hs t8707 70403103949825 0x5c10074e500030013440057d7000e000d2100583a00190010e300585e001300511e0031a5001a004f43003202001a0055850032040015004ab8003333001a004b0d0032ea00010050bd0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8708 : Good s t8708 := shift hs t8708 70403103949856 0x4e10074e500030012510057d7000e000ed600583a0019000d2100585e0013004f090031a5001a005346003202001a004f430032040015004f25003333001a004ab80032ea0001004b0d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8709 : Good s t8709 := shift hs t8709 70403103949824 0x24a0074e500080007c80057d700050007c70057fa001c0004e100583a00090005c100585e00120011cd00323f0015001c3b003192000a002067003290000f00203b0031f40018001251003202000d001344003204001a0020960032a9000700125b00321e00050013a40032480002000ed60033330016000d210032ea000d0010e30033b6000d0055540016ab0018004f090012d8001700511e00130d000f0053460017b80009004f430013d100130055850017f600130053bd0017f4001b00500a0013bb00130055bc0018260014004f2500235e0005004ab8001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8710 : Good s t8710 := shift hs t8710 70403103949824 0x6d400587b00100007c80057d7000a0007c70057fa00180004e100583a00170005c100585e000a000b7e00349f00070011cd00323f00120011490031ac001d001c0c0031a80003001c3b0031920012000ecb0031cd00090011b30031ba00120012df0031a600180012d00031a5000d000d050031db0019000e960031f90002002067003290001e00203b0031f4000f001251003202001600134400320400100020960032a9000300125b00321e000d0013a40032480018000ed60033330008000d210032ea000d0010e30033b6001d0055540016ab0006004f5b00127c00030051430012fc0006004f090012d8001200511e00130d0017004a22001a5b00090045e80015e2001b004c23001a890002004f430013d100020055850017f6000b0053bd0017f4000100500a0013bb00030055bc001826000b004f2500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8711 : Good s t8711 := shift hs t8711 70403103950848 0x7c70074e5000300203b0057d7000e00125b00583a00190013a400585e00130057e10031a5001a0057ff003202001a0057cf00320400150053bd003333001a00500a0032ea00010055bc0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8712 : Good s t8712 := shift hs t8712 70403103949824 0x24a0074e500020005a60057e4001c0007c80057d700040007c70057fa001b0004e100583a00160005c100585e000d000b7e00349f00150011cd00323f000a0011490031ac000a001c3b00319200150012df0031a60018000d050031db0005000e960031f90002002067003290001300203b0031f40009001251003202001800134400320400110020960032a9001400125b00321e00020013a4003248000c000ed60033330006000d210032ea000b0010e30033b6000b0055540016ab00070057e10016fc0018004a22001a5b001b0045e80015e20013004c23001a8900140057ff00139a00180057cf00139700110053460017b8000e004f430013d1000b0055850017f6000b0053bd0017f4001c00500a0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8713 : Good s t8713 := Bundle.recover ready fiveMask_ok wiredM83R28S7 30 (by decide) t8713 q3338 (by decide +kernel) (by decide +kernel)
lemma q8714 : Good s t8714 := Bundle.recover ready fiveMask_ok wiredM83R28S7 35 (by decide) t8714 q6135 (by decide +kernel) (by decide +kernel)
lemma q8715 : Good s t8715 := Bundle.recover ready fiveMask_ok wiredM83R28S7 40 (by decide) t8715 q6136 (by decide +kernel) (by decide +kernel)
lemma q8716 : Good s t8716 := Bundle.recover ready fiveMask_ok wiredM83R28S7 45 (by decide) t8716 q6137 (by decide +kernel) (by decide +kernel)
lemma q8717 : Good s t8717 := shift hs t8717 70403103981569 0x6f20074e500030016670057d7000e000f0900583a001900145e00585e00130051430031a5001a0053ba003202001a0059660032040015004f62003333001a004fe30032ea00010054e50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8718 : Good s t8718 := shift hs t8718 70403103981600 0x6060074e500030015a30057d7000e00113100583a0019000f0900585e0013004f5b0031a5001a005798003202001a0053ba00320400150053a1003333001a004f620032ea0001004fe30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8719 : Good s t8719 := shift hs t8719 70403103981568 0x2f00074e500080008d40057d700050007c80057fa001c00060600583a00090006f200585e001200147300323f0015001c0c003192000a002330003290000f0020670031f400180015a3003202000d001667003204001a00203b0032a9000700125100321e000500134400324800020011310033330016000f090032ea000d00145e0033b6000d0059620016ab0018004f5b0012d8001700514300130d000f0057980017b800090053ba0013d100130059660017f600130053460017f4001b004f430013bb001300558500182600140053a100235e0005004f62001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
