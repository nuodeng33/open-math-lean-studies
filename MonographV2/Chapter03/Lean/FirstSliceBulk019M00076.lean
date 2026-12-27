module
public import FirstSliceBulk019M00075
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
noncomputable def rawCell9188 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7522)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7568 : ℕ := Short.expand stream stride rawCell9188
noncomputable def rawCell9189 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7526)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7569 : ℕ := Short.expand stream stride rawCell9189
noncomputable def rawCell9190 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7524)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7570 : ℕ := Short.expand stream stride rawCell9190
noncomputable def rawCell9191 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7528)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7571 : ℕ := Short.expand stream stride rawCell9191
noncomputable def rawCell9192 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7534)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7572 : ℕ := Short.expand stream stride rawCell9192
noncomputable def rawCell9193 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7536)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7573 : ℕ := Short.expand stream stride rawCell9193
noncomputable def rawCell9194 : ℕ := by
  run_tac
    let w := short (thin 10 0x299801cd814eab52b241284e532ad4af55a973aaa23f86a58aa0892601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7574 : ℕ := Short.expand stream stride rawCell9194
noncomputable def rawCell9195 : ℕ := by
  run_tac
    let w := short (thin 10 0x1a9001d50caeabf97264654e2f85d4a10ba208aaa4c95688a6a0af8d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7575 : ℕ := Short.expand stream stride rawCell9195
noncomputable def rawCell9196 : ℕ := by
  run_tac
    let w := short (thin 10 0x18d401d27cae36c2b357f2ce48c5d10255a94216abed568992a0914d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7576 : ℕ := Short.expand stream stride rawCell9196
noncomputable def rawCell9197 : ℕ := by
  run_tac
    let w := short (thin 28 0x159010d04015acc0e31a8096a402489c555e8ca51bf94f0902b149f2b6a865d1ec9470a628a122508db0ab55fcad32329a4a556248c5bc5f0af204a932842cc822a991c55b92e16645b5517daa2932541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7577 : ℕ := Short.expand stream stride rawCell9197
noncomputable def rawCell9198 : ℕ := by
  run_tac
    let w := short (thin 40 0x852020d04029acc0c31a8176a401406a81d138a942595d7b6286f46549e70a4c2a9520a42b14d32b4470ac87894237f2bc12053e93e5b550cb03d928614c534244ac1b6148abf95a64657494aa347c0a390514d2462ca2f85b8ffd498e01763db50a5085110454b238a8325c28c8b6a5afb541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7578 : ℕ := Short.expand stream stride rawCell9198
noncomputable def rawCell9199 : ℕ := by
  run_tac
    let w := short (thin 35 0x2b2009adc0e3410046b3036c6a059a900681aa1544e295096529e8caa85215811c28a1e2508dfca9848149a4f9715432c4f64aa0531420912986d851aafe5599194b252a8e3f75607feadc700b31edaa92542e24845890254e94215641152c8e2ae4970a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7579 : ℕ := Short.expand stream stride rawCell9199
noncomputable def rawCell9200 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7544)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7580 : ℕ := Short.expand stream stride rawCell9200
noncomputable def rawCell9201 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7546)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7581 : ℕ := Short.expand stream stride rawCell9201
noncomputable def rawCell9202 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7552)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7582 : ℕ := Short.expand stream stride rawCell9202
noncomputable def rawCell9203 : ℕ := by
  run_tac
    let w := short (thin 10 0x1a08019bf94ea4f9735432ce3545d10bd5a22aaaa40956a50850904541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7583 : ℕ := Short.expand stream stride rawCell9203
noncomputable def rawCell9204 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7555)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7584 : ℕ := Short.expand stream stride rawCell9204
noncomputable def rawCell9205 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7557)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7585 : ℕ := Short.expand stream stride rawCell9205
noncomputable def rawCell9206 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7559)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7586 : ℕ := Short.expand stream stride rawCell9206
noncomputable def rawCell9207 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7565)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7587 : ℕ := Short.expand stream stride rawCell9207
noncomputable def rawCell9208 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7567)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7588 : ℕ := Short.expand stream stride rawCell9208
noncomputable def rawCell9209 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7569)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7589 : ℕ := Short.expand stream stride rawCell9209
noncomputable def rawCell9210 : ℕ := by
  run_tac
    let w := short (thin 10 0x1adc0185214e11c2b21e254c7d6ad47c0ba90516a3ff56a380508f6d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7590 : ℕ := Short.expand stream stride rawCell9210
noncomputable def rawCell9211 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7571)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7591 : ℕ := Short.expand stream stride rawCell9211
noncomputable def rawCell9212 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7577)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7592 : ℕ := Short.expand stream stride rawCell9212
noncomputable def rawCell9213 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7579)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7593 : ℕ := Short.expand stream stride rawCell9213
noncomputable def rawCell9214 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7581)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7594 : ℕ := Short.expand stream stride rawCell9214
noncomputable def rawCell9215 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7583)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7595 : ℕ := Short.expand stream stride rawCell9215
noncomputable def rawCell9216 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7589)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7596 : ℕ := Short.expand stream stride rawCell9216
noncomputable def rawCell9217 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7591)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7597 : ℕ := Short.expand stream stride rawCell9217
noncomputable def rawCell9218 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7593)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7598 : ℕ := Short.expand stream stride rawCell9218
noncomputable def rawCell9219 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7595)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7599 : ℕ := Short.expand stream stride rawCell9219
noncomputable def rawCell9220 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7600 : ℕ := Short.expand stream stride rawCell9220
noncomputable def rawCell9221 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7603)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7601 : ℕ := Short.expand stream stride rawCell9221
noncomputable def rawCell9222 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7605)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7602 : ℕ := Short.expand stream stride rawCell9222
noncomputable def rawCell9223 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7607)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7603 : ℕ := Short.expand stream stride rawCell9223
noncomputable def rawCell9224 : ℕ := by
  run_tac
    let w := short (thin 10 0x214801bdb14e79c2b30aa54ddf2ad3d355a7b3aab3c5569f56a0cdbd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7604 : ℕ := Short.expand stream stride rawCell9224
noncomputable def rawCell9225 : ℕ := by
  run_tac
    let w := short (thin 10 0x259c0198820e2b44326d284c2430d04361a095c2a58d8682870095de01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7605 : ℕ := Short.expand stream stride rawCell9225
noncomputable def rawCell9226 : ℕ := by
  run_tac
    let w := short (thin 10 0x10ec019e84ae2f1972ca12cc9d45d0ea0ba7a816ae1e2e9b44508ce541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7606 : ℕ := Short.expand stream stride rawCell9226
noncomputable def rawCell9227 : ℕ := by
  run_tac
    let w := short (thin 10 0xcf4018a94ae2f29725e32ce1ae0d0ff8ba1d416ae8e2e9c3c50b688a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7607 : ℕ := Short.expand stream stride rawCell9227
noncomputable def rawCell9228 : ℕ := by
  run_tac
    let w := short (thin 10 0x10b4019384ae5029725e52cc6a85d33d0ba1ff16a1c1569d1c50b878a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7608 : ℕ := Short.expand stream stride rawCell9228
noncomputable def rawCell9229 : ℕ := by
  run_tac
    let w := short (thin 28 0x740105ce014c440e21680933d024060555542551c44af1b49704e12b454a5d32eca740d94a3f728940a5b1794ad2f195a68e2e06a85bc35c0f67a1523fe2cc75059b7c8bb3281665502d0382a2ba38a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7609 : ℕ := Short.expand stream stride rawCell9229
noncomputable def rawCell9230 : ℕ := by
  run_tac
    let w := short (thin 40 0x43d0205ce028c440c21681733d01539d29c0c0a9289cbd457946aa12c9bce54a5b4b219a9702af2b4e4a5c90b4a238897c3692bc9c25b0a94b065d94681b2b47ee5c2814a82f295a5e32f4d1c530e58a37e280c3542ca1ae0bb408a91f51763842887fc510ea0ab6f914265028caa055870541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7610 : ℕ := Short.expand stream stride rawCell9230
noncomputable def rawCell9231 : ℕ := by
  run_tac
    let w := short (thin 10 0xca4018fbcae1fb9727eb2ccf045d475c1a35816a6502e8aa050bd10a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7611 : ℕ := Short.expand stream stride rawCell9231
noncomputable def rawCell9232 : ℕ := by
  run_tac
    let w := short (thin 10 0xc44018da4ae40d9723f72ccd645d1440ba8eb82adf22e8ca0509540a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7612 : ℕ := Short.expand stream stride rawCell9232
noncomputable def rawCell9233 : ℕ := by
  run_tac
    let w := short (thin 28 0x620105e6014fe00e1888093290247ac554d34a547ecaf8c69703692b47de5d0de14765d94af572890365b0fdcad3f595a4f62e0d645b9e08af2881531d704cd6059c578bb4f316701a2d1be4529940a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7613 : ℕ := Short.expand stream stride rawCell9233
noncomputable def rawCell9234 : ℕ := by
  run_tac
    let w := short (thin 40 0x4320205e6028fe00c18881732901503b29cf58a92394bda3a94669a54954254aaf4b21ce9707132b455e5c90dca28fd97d18d2bc6d25b0fbcb01bc286cbb2b5eae5c206ca81fb95a7eb2f49ec53444c038fd80c6b22c8f045b8d50a986b8364ea28a3ae011ac0ab8af1429e628e03455b7c8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7614 : ℕ := Short.expand stream stride rawCell9234
noncomputable def rawCell9235 : ℕ := by
  run_tac
    let w := short (thin 10 0xfe001c634ae65d972f572ce33c5d2690ba50416b15e2e93cc50c068a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7615 : ℕ := Short.expand stream stride rawCell9235
noncomputable def rawCell9236 : ℕ := by
  run_tac
    let w := short (thin 35 0xc4008bf40e1798043f8036622058ca406c0ecb53d62948e52a8d34aa8e74b815794a43728a3f659c634a91b49703ef2c46f0aa32eca27ab95881b2987ee559facab27b14f19e2e06a85dc35c132751689a42e1410589440ae8eb8166b02ae2bc5e2798a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7616 : ℕ := Short.expand stream stride rawCell9236
noncomputable def rawCell9237 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 7923)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7617 : ℕ := Short.expand stream stride rawCell9237
noncomputable def rawCell9238 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7615)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7618 : ℕ := Short.expand stream stride rawCell9238
noncomputable def rawCell9239 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7617)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7619 : ℕ := Short.expand stream stride rawCell9239
noncomputable def rawCell9240 : ℕ := by
  run_tac
    let w := short (thin 10 0xbe0019bccae1529727a12ce3f60d1400ba7c916a3fe2e875050bd40a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7620 : ℕ := Short.expand stream stride rawCell9240
noncomputable def rawCell9241 : ℕ := by
  run_tac
    let w := short (thin 10 0xb9c019c44ae2709722a52ce2260d3820ba28016acf42e87fc508ea0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7621 : ℕ := Short.expand stream stride rawCell9241
noncomputable def rawCell9242 : ℕ := by
  run_tac
    let w := short (thin 40 0x4010207c8028bcc0c1738172f8014c5f29df42592944bd30a2874752c915e54a58cb260697039d2b466a5c8dd4a219f2bd1fb2bce225b1bccb08c69463692b47de5c1384a815295a7a12f5f40531cd8a336814d11304a3f60b8e58a97e28364ba288a00513e48ab2881431d700cd6055b3d0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7622 : ℕ := Short.expand stream stride rawCell9242
noncomputable def rawCell9243 : ℕ := by
  run_tac
    let w := short (thin 10 0xbcc01c7ecae1b49723ef2ccf5c5d2178ba46e16a5102ea3ae009ac0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7623 : ℕ := Short.expand stream stride rawCell9243
noncomputable def rawCell9244 : ℕ := by
  run_tac
    let w := short (thin 35 0xb0008b440e1f20042f30365ce058be006b17cb57d0954a512aa8ea5ab034b819a94a37528867ca9c7eca93889706f32c631a5a0da4a21f79584e129854a559e84ab7d014e7ae2e072c5dbf141325d16885e2e11b858b820ae280156f922aca205e475c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7624 : ℕ := Short.expand stream stride rawCell9244
noncomputable def rawCell9245 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 7929)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7625 : ℕ := Short.expand stream stride rawCell9245
noncomputable def rawCell9246 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7619)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7626 : ℕ := Short.expand stream stride rawCell9246
noncomputable def rawCell9247 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7621)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7627 : ℕ := Short.expand stream stride rawCell9247
noncomputable def rawCell9248 : ℕ := by
  run_tac
    let w := short (thin 10 0xf90018cf94e3889726f32cd1945d4580ba89116ae082e8a0050be48a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7628 : ℕ := Short.expand stream stride rawCell9248
noncomputable def rawCell9249 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 7932)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7629 : ℕ := Short.expand stream stride rawCell9249
noncomputable def rawCell9250 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 7933)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7630 : ℕ := Short.expand stream stride rawCell9250
noncomputable def rawCell9251 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 7934)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7631 : ℕ := Short.expand stream stride rawCell9251
noncomputable def rawCell9252 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7629)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7632 : ℕ := Short.expand stream stride rawCell9252
noncomputable def rawCell9253 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5324)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7633 : ℕ := Short.expand stream stride rawCell9253
noncomputable def rawCell9254 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7627)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7634 : ℕ := Short.expand stream stride rawCell9254
noncomputable def rawCell9255 : ℕ := by
  run_tac
    let w := short (thin 10 0xccc018dd4ae2169727892ccec05d3f141a25d16a3ea2e870850b8f0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7635 : ℕ := Short.expand stream stride rawCell9255
noncomputable def rawCell9256 : ℕ := by
  run_tac
    let w := short (thin 10 0xc9c018cd4ae39297242d2cc9445d0e58ba7e282ad022e87d4508e10a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7636 : ℕ := Short.expand stream stride rawCell9256
noncomputable def rawCell9257 : ℕ := by
  run_tac
    let w := short (thin 28 0x5a0105a2014bf40e19380933302513d2d51ca553034af1ce9703352b46ea5d1c4ca715794a437288e4a5b10b4ad3c495b1d62e09445b9d80af1cb152fc504c974598d50bb86b8264ea2d1a04528fa8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7637 : ℕ := Short.expand stream stride rawCell9257
noncomputable def rawCell9258 : ℕ := by
  run_tac
    let w := short (thin 40 0x42e0205a2028bf40c19381733301503529e27a594244bd5289468e52c944e54aa54b23529707632b56be5cad74a260697c39d2bc66a5b0dd4b03899462af2b486e5c1c94a821695a7892f63ac531a38a338114c4a22c8ec05bbe20a93fd176fd6289f8a0112e8ab1aa1430d700c9d455b408a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7638 : ℕ := Short.expand stream stride rawCell9258
noncomputable def rawCell9259 : ℕ := by
  run_tac
    let w := short (thin 10 0xbf4018e74ae1579724372cdea45d444c1a8fd82a3542ea1ae0093a8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7639 : ℕ := Short.expand stream stride rawCell9259
noncomputable def rawCell9260 : ℕ := by
  run_tac
    let w := short (thin 35 0xb40090080e1688042fd03664e058ccc06c0d4b589e9550912a91ca5a9a94b85af94ab5d28981a598e74a919a9703752c4e265a0abca221b95872529885a559e24ab8eb14ef522e1f105d9fe8b37eb1691130623f6088e58ae7e28164ba2ac6a85e435c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7640 : ℕ := Short.expand stream stride rawCell9260
noncomputable def rawCell9261 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5321)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7641 : ℕ := Short.expand stream stride rawCell9261
noncomputable def rawCell9262 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7631)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7642 : ℕ := Short.expand stream stride rawCell9262
noncomputable def rawCell9263 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7633)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7643 : ℕ := Short.expand stream stride rawCell9263
noncomputable def rawCell9264 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7652)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7644 : ℕ := Short.expand stream stride rawCell9264
noncomputable def rawCell9265 : ℕ := by
  run_tac
    let w := short (thin 10 0xb4401b034ae19a9723752cc9ec5d1cd8ba36816a3962e9f8a0092e8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7645 : ℕ := Short.expand stream stride rawCell9265
noncomputable def rawCell9266 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5327)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7646 : ℕ := Short.expand stream stride rawCell9266
noncomputable def rawCell9267 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5329)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7647 : ℕ := Short.expand stream stride rawCell9267
noncomputable def rawCell9268 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5331)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7648 : ℕ := Short.expand stream stride rawCell9268
noncomputable def rawCell9269 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7654)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7649 : ℕ := Short.expand stream stride rawCell9269
noncomputable def rawCell9270 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7656)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7650 : ℕ := Short.expand stream stride rawCell9270
noncomputable def rawCell9271 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5334)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7651 : ℕ := Short.expand stream stride rawCell9271
noncomputable def rawCell9272 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7658)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7652 : ℕ := Short.expand stream stride rawCell9272
noncomputable def rawCell9273 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7664)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7653 : ℕ := Short.expand stream stride rawCell9273
noncomputable def rawCell9274 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7666)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7654 : ℕ := Short.expand stream stride rawCell9274
noncomputable def rawCell9275 : ℕ := by
  run_tac
    let w := short (thin 10 0x1008019a94ae5af972b5d2ce9a45d1a38ba38116af882e8ff450bf58a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7655 : ℕ := Short.expand stream stride rawCell9275
noncomputable def rawCell9276 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5338)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7656 : ℕ := Short.expand stream stride rawCell9276
noncomputable def rawCell9277 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5352)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7657 : ℕ := Short.expand stream stride rawCell9277
noncomputable def rawCell9278 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5354)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7658 : ℕ := Short.expand stream stride rawCell9278
noncomputable def rawCell9279 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5356)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7659 : ℕ := Short.expand stream stride rawCell9279
noncomputable def rawCell9280 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7668)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7660 : ℕ := Short.expand stream stride rawCell9280
noncomputable def rawCell9281 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5358)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7661 : ℕ := Short.expand stream stride rawCell9281
noncomputable def rawCell9282 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5360)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7662 : ℕ := Short.expand stream stride rawCell9282
noncomputable def rawCell9283 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7670)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7663 : ℕ := Short.expand stream stride rawCell9283
noncomputable def rawCell9284 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7681)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7664 : ℕ := Short.expand stream stride rawCell9284
noncomputable def rawCell9285 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5362)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7665 : ℕ := Short.expand stream stride rawCell9285
noncomputable def rawCell9286 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5374)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7666 : ℕ := Short.expand stream stride rawCell9286
noncomputable def rawCell9287 : ℕ := by
  run_tac
    let w := short (thin 10 0x110801a58cae4b6972efb2cead60d0038ba42816a9062e90ac50c1a0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7667 : ℕ := Short.expand stream stride rawCell9287
noncomputable def rawCell9288 : ℕ := by
  run_tac
    let w := short (thin 10 0x10f401a2bcae6f397296d2ceac20d2188ba00716b0342e920c50a158a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7668 : ℕ := Short.expand stream stride rawCell9288
noncomputable def rawCell9289 : ℕ := by
  run_tac
    let w := short (thin 28 0x820108020150c80e21e8094420248a4555728a518514fa3a9708af2b52c65d1a694755094aabd289bce5b25b4ad77d95a7962e2ac20bd5ac0f43115200e2cd0a059a1d0bb03d1669442d206852a418a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7669 : ℕ := Short.expand stream stride rawCell9289
noncomputable def rawCell9290 : ℕ := by
  run_tac
    let w := short (thin 40 0x86d0208020290c80c21e8174420146b451d148a92fd95d543286b94549904a4b299525289708e52b544e5caa54a230a2bd4752bd15e5b258cb034d286aa12b557a5c379ca84b695aefb2f4f2c53561403a7580d56104aad60ba128a9ab68367e428801c512140ab43a14207a28d28855c0d0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7670 : ℕ := Short.expand stream stride rawCell9290
noncomputable def rawCell9291 : ℕ := by
  run_tac
    let w := short (thin 10 0x10c801d1d4ae550972abd2cd5a05d0a88ba14516a8742e80f450a510a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7671 : ℕ := Short.expand stream stride rawCell9291
noncomputable def rawCell9292 : ℕ := by
  run_tac
    let w := short (thin 35 0x1040090b80e20080443203687a059108069ad155452294bf6529728aaa944b851394aa95288c28a9d1d4a94579709632c4d34aa2a84a255e958de72992da55bbecab3cb14ead02e10945dd5b4133f21682a22e051458a188ae0071568502ad0e85e01e8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7672 : ℕ := Short.expand stream stride rawCell9292
noncomputable def rawCell9293 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7689)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7673 : ℕ := Short.expand stream stride rawCell9293
noncomputable def rawCell9294 : ℕ := by
  run_tac
    let w := short (thin 10 0x10040198514e4579729632cc3445d2b48ba56516a8622e801c50a140a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7674 : ℕ := Short.expand stream stride rawCell9294
noncomputable def rawCell9295 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7692)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7675 : ℕ := Short.expand stream stride rawCell9295
noncomputable def rawCell9296 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7694)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7676 : ℕ := Short.expand stream stride rawCell9296
noncomputable def rawCell9297 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7701)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7677 : ℕ := Short.expand stream stride rawCell9297
noncomputable def rawCell9298 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7703)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7678 : ℕ := Short.expand stream stride rawCell9298
noncomputable def rawCell9299 : ℕ := by
  run_tac
    let w := short (thin 10 0x10b801a944ae513972a952ccf685d56141aa7582a84a2eaada009f90a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7679 : ℕ := Short.expand stream stride rawCell9299
noncomputable def rawCell9300 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7705)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7680 : ℕ := Short.expand stream stride rawCell9300
noncomputable def rawCell9301 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7707)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7681 : ℕ := Short.expand stream stride rawCell9301
noncomputable def rawCell9302 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7713)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7682 : ℕ := Short.expand stream stride rawCell9302
noncomputable def rawCell9303 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7715)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7683 : ℕ := Short.expand stream stride rawCell9303
noncomputable def rawCell9304 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7717)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7684 : ℕ := Short.expand stream stride rawCell9304
noncomputable def rawCell9305 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7719)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7685 : ℕ := Short.expand stream stride rawCell9305
noncomputable def rawCell9306 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7726)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7686 : ℕ := Short.expand stream stride rawCell9306
noncomputable def rawCell9307 : ℕ := by
  run_tac
    let w := short (thin 10 0x21b401aa194e6412b2ca654d57ead29f55a555aaafa75695eaa0bdf541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7687 : ℕ := Short.expand stream stride rawCell9307
noncomputable def rawCell9308 : ℕ := by
  run_tac
    let w := short (thin 10 0x11ec01a54cae4ad972ded2ce7be0d50741a39916a7482e8e1c50baf0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7688 : ℕ := Short.expand stream stride rawCell9308
noncomputable def rawCell9309 : ℕ := by
  run_tac
    let w := short (thin 10 0xfe401a1e4ae76f97295b2ce8ae0d1ca0baa0e82aed22e8e90509c38a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7689 : ℕ := Short.expand stream stride rawCell9309
noncomputable def rawCell9310 : ℕ := by
  run_tac
    let w := short (thin 28 0x760108ce0152580e1fc80947b02480255416ca51a094faa99708792b52a65d19d14753f94aaeb289dbe5b256cad6f695a60a2e28ae0bcf7c0f39415341d04ce64599d40bba4582673a2d1da4529d20a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7690 : ℕ := Short.expand stream stride rawCell9310
noncomputable def rawCell9311 : ℕ := by
  run_tac
    let w := short (thin 40 0x7070208ce0292580c1fc81747b01477c51d004a909695d0642860b6548398a48911524f09709152b57965caa04a23412bd5532bd0f25b254cb033a286a7f2b55d65c3b7ca84ad95aded2f4c14534e8c039ba80d45704a7be0b9be0a9a238366b428a83a011cc8ab3a814348b00ce7455bb48a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7691 : ℕ := Short.expand stream stride rawCell9311
noncomputable def rawCell9312 : ℕ := by
  run_tac
    let w := short (thin 10 0x125801d54cae53f972aeb2cd21c5d03f8ba07116a7502ea916009ce8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7692 : ℕ := Short.expand stream stride rawCell9312
noncomputable def rawCell9313 : ℕ := by
  run_tac
    let w := short (thin 35 0xec0092200e2338044960367f20591ec069df15540129425a52816caaa784b85e594aa81288d04a9d54ca943c9709532c4ce8aa29fca2575958edf2992b655b7b4ab30514e90e2e0df05dd11c1335a1680fe2e01c4589ca0aea0e8167322acea05e522c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7693 : ℕ := Short.expand stream stride rawCell9313
noncomputable def rawCell9314 : ℕ := by
  run_tac
    let w := short (thin 10 0x119c019a094e43c9729532cc0c85d2478ba47016a7282ea83a009cc8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7694 : ℕ := Short.expand stream stride rawCell9314
noncomputable def rawCell9315 : ℕ := by
  run_tac
    let w := short (thin 10 0x122001a784ae5e5972a812ccc905d4e8c1a9ba82a6f82ea88e009ad0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7695 : ℕ := Short.expand stream stride rawCell9315
noncomputable def rawCell9316 : ℕ := by
  run_tac
    let w := short (thin 10 0x1c1c0183214e0e62b224454eb245d00f55a007aaa599568166a095e541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7696 : ℕ := Short.expand stream stride rawCell9316
noncomputable def rawCell9317 : ℕ := by
  run_tac
    let w := short (thin 10 0x1e2c01bac94e44e2b2e4c54ceeead1ebd5a3e8aaadc956905aa0b61541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7697 : ℕ := Short.expand stream stride rawCell9317
noncomputable def rawCell9318 : ℕ := by
  run_tac
    let w := short (thin 10 0x18f801c174ae84697214e54d6945d2560ba8a016b2802ea3bc50900d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7698 : ℕ := Short.expand stream stride rawCell9318
noncomputable def rawCell9319 : ℕ := by
  run_tac
    let w := short (thin 10 0x16f401be84ae0302b308d2cd7345d41f0ba4ac16a41d56a50050c778a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7699 : ℕ := Short.expand stream stride rawCell9319
noncomputable def rawCell9320 : ℕ := by
  run_tac
    let w := short (thin 28 0x14c010cf4015b140e2de80963e02448a855f0ca546f14f58d2b0fa12b60ba5d4869473d628a96a5080c0ab4234ad0a729b47a2e17345bad28af83e1529582ce28059cf70bb7481673c02d083aa2ca00a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7700 : ℕ := Short.expand stream stride rawCell9320
noncomputable def rawCell9321 : ℕ := by
  run_tac
    let w := short (thin 40 0x7b8020cf4029b140c2de81763e014f6851c9150922d15d749286f86549148a4a5715246a2b10ab2b627a5cc79ca28de2bcb1a53df425b4174b090d2867ac5352d4ac01814884695a14e5768f4532d00a357214cb9a2c96945bc1b8a94951770b22892b0514500ab9ee142e9028e78055907541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7701 : ℕ := Short.expand stream stride rawCell9321
noncomputable def rawCell9322 : ℕ := by
  run_tac
    let w := short (thin 10 0x1b1401ac694e3d62b296a54e7845d3778ba76e16b3dc2e9d2050cf00a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7702 : ℕ := Short.expand stream stride rawCell9322
noncomputable def rawCell9323 : ℕ := by
  run_tac
    let w := short (thin 35 0x2980098bc0e33d0046c5036b7a0598f806bda1552454148b4529f0caaa3515889e94b1e728a378a9ac69497d097105d2c6434aa1eb1424b529806051a11a5585394ba3d14f3c22e20dc5da4a8b3859168dde2e1db858c1f0ae4ac1571402ae7b85e3a40a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7703 : ℕ := Short.expand stream stride rawCell9323
noncomputable def rawCell9324 : ℕ := by
  run_tac
    let w := short (thin 10 0x19e801c6f14e7d097305d2cda985d4f30ba99b16b07c2e92b050c500a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7704 : ℕ := Short.expand stream stride rawCell9324
noncomputable def rawCell9325 : ℕ := by
  run_tac
    let w := short (thin 10 0x18bc01a3514e89e9731e72ce2e05d2d00ba57216b06e2e925450c2c8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7705 : ℕ := Short.expand stream stride rawCell9325
noncomputable def rawCell9326 : ℕ := by
  run_tac
    let w := short (thin 10 0x1ee001ba494e4522b295c54cf12ad1fad5a3e0aaabfd568cc6a0afbd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7706 : ℕ := Short.expand stream stride rawCell9326
noncomputable def rawCell9327 : ℕ := by
  run_tac
    let w := short (thin 10 0x1e1001d5c14e4012b2e0a54cde6ad1d6d5a3b1aaab87568bdaa0adcd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7707 : ℕ := Short.expand stream stride rawCell9327
noncomputable def rawCell9328 : ℕ := by
  run_tac
    let w := short (thin 10 0x293401bb820e245432a6884e33aad464d5a8f9aab49956a406a0d55d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7708 : ℕ := Short.expand stream stride rawCell9328
noncomputable def rawCell9329 : ℕ := by
  run_tac
    let w := short (thin 10 0x1c4001c60cae8199723dc54db545d31c0ba0e1aaa0c9568116a0af9541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7709 : ℕ := Short.expand stream stride rawCell9329
noncomputable def rawCell9330 : ℕ := by
  run_tac
    let w := short (thin 28 0x1b6010aec0157a00e3b000962c02539d2d68c65545ecaf5d0970f2d2b54ba5d00814795c94ac672883e4ab446cad81995b1842e16305b86a0afaba152c662cd8e059852d5b6cd166da42d129aa2846d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7710 : ℕ := Short.expand stream stride rawCell9330
noncomputable def rawCell9331 : ℕ := by
  run_tac
    let w := short (thin 10 0x16dc01ae4cae63397325f2ce56c5d0fe0ba75616ad9a2e9b4850891d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7711 : ℕ := Short.expand stream stride rawCell9331
private noncomputable def wireM76R28S0 : ℕ × ℕ := ⟨(v1454 + ((v1456 + ((v1455 + ((v1457 + ((v1460 + ((v1461 + ((v1462 + ((v1463 + ((v1466 + ((v1467 + ((v1468 + ((v1469 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t7568 + ((t7569 + ((t7570 + ((t7571 + ((t7572 + ((t7573 + ((t7580 + ((t7581 + ((t7582 + ((t7584 + ((t7585 + ((t7586 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM76R28S0 : Bundle.Follows s 35184372088832 wireM76R28S0.1 wireM76R28S0.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM76R28S1 : ℕ × ℕ := ⟨(v1472 + ((v1473 + ((v1474 + ((v1475 + ((v1478 + ((v1479 + ((v1480 + ((v1481 + ((v1484 + ((v1485 + ((v1486 + ((v1487 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t7587 + ((t7588 + ((t7589 + ((t7591 + ((t7592 + ((t7593 + ((t7594 + ((t7595 + ((t7596 + ((t7597 + ((t7598 + ((t7599 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM76R28S1 : Bundle.Follows s 35184372088832 wireM76R28S1.1 wireM76R28S1.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM76R28S2 : ℕ × ℕ := ⟨(v1490 + ((v1491 + ((v1492 + ((v1493 + ((v1496 + ((v1497 + ((v1498 + ((v1499 + ((v1503 + ((v758 + ((v1502 + ((v757 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t7600 + ((t7601 + ((t7602 + ((t7603 + ((t7618 + ((t7619 + ((t7626 + ((t7627 + ((t7632 + ((t7633 + ((t7634 + ((t7641 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM76R28S2 : Bundle.Follows s 35184372088832 wireM76R28S2.1 wireM76R28S2.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM76R28S3 : ℕ × ℕ := ⟨(v1504 + ((v1505 + ((v1508 + ((v759 + ((v760 + ((v761 + ((v1509 + ((v1510 + ((v762 + ((v1511 + ((v1514 + ((v1515 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t7642 + ((t7643 + ((t7644 + ((t7646 + ((t7647 + ((t7648 + ((t7649 + ((t7650 + ((t7651 + ((t7652 + ((t7653 + ((t7654 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM76R28S3 : Bundle.Follows s 35184372088832 wireM76R28S3.1 wireM76R28S3.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM76R28S4 : ℕ × ℕ := ⟨(v763 + ((v769 + ((v770 + ((v771 + ((v1516 + ((v772 + ((v773 + ((v1517 + ((v1520 + ((v774 + ((v780 + ((v1521 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t7656 + ((t7657 + ((t7658 + ((t7659 + ((t7660 + ((t7661 + ((t7662 + ((t7663 + ((t7664 + ((t7665 + ((t7666 + ((t7673 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM76R28S4 : Bundle.Follows s 35184372088832 wireM76R28S4.1 wireM76R28S4.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM76R28S5 : ℕ × ℕ := ⟨(v1522 + ((v1523 + ((v1526 + ((v1527 + ((v1528 + ((v1529 + ((v1532 + ((v1533 + ((v1534 + ((v1535 + ((v1538 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t7675 + ((t7676 + ((t7677 + ((t7678 + ((t7680 + ((t7681 + ((t7682 + ((t7683 + ((t7684 + ((t7685 + ((t7686 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM76R28S5 : Bundle.Follows s 35184372088832 wireM76R28S5.1 wireM76R28S5.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM76R21S0 : ℕ × ℕ := ⟨(t6379 + ((t6385 + ((t6388 + ((t6389 + ((t6390 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t7617 + ((t7625 + ((t7629 + ((t7630 + ((t7631 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM76R21S0 : Bundle.Follows s 34359738368 wireM76R21S0.1 wireM76R21S0.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

lemma q7568 : Good s t7568 := Bundle.recover ready fiveMask_ok wiredM76R28S0 0 (by decide) t7568 p1454 (by decide +kernel) (by decide +kernel)
lemma q7569 : Good s t7569 := Bundle.recover ready fiveMask_ok wiredM76R28S0 5 (by decide) t7569 p1456 (by decide +kernel) (by decide +kernel)
lemma q7570 : Good s t7570 := Bundle.recover ready fiveMask_ok wiredM76R28S0 10 (by decide) t7570 p1455 (by decide +kernel) (by decide +kernel)
lemma q7571 : Good s t7571 := Bundle.recover ready fiveMask_ok wiredM76R28S0 15 (by decide) t7571 p1457 (by decide +kernel) (by decide +kernel)
lemma q7572 : Good s t7572 := Bundle.recover ready fiveMask_ok wiredM76R28S0 20 (by decide) t7572 p1460 (by decide +kernel) (by decide +kernel)
lemma q7573 : Good s t7573 := Bundle.recover ready fiveMask_ok wiredM76R28S0 25 (by decide) t7573 p1461 (by decide +kernel) (by decide +kernel)
lemma q7574 : Good s t7574 := shift hs t7574 37384536195072 0xa660074e50003001f470057d7000e00204c00583a001900226b00585e0013005fa70031a5001a005fb9003202001a005fce0032040015006245003333001a005fbd0032ea000100624a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7575 : Good s t7575 := shift hs t7575 37385542828033 0x6a40074e5000300156d0057d7000e00158b00583a00190018ba00585e001300544d0031a5001a0054d1003202001a00586300320400150058bf003333001a0058840032ea0001005c4c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7576 : Good s t7576 := shift hs t7576 37385542828064 0x6350074e5000300151b0057d7000e00190300583a001900158b00585e00130054b20031a5001a00585f003202001a0054d10032040015005c51003333001a0058bf0032ea00010058840033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7577 : Good s t7577 := shift hs t7577 37385542828032 0x1590074e500080006820057d700050006b30057fa001c00063500583a00090006a400585e00120019e500323f0015001d3a003192000a001916003290000f0016270031f4001800151b003202000d00156d003204001a0019700032a9000700163d00321e00050016280032480002001903003333001600158b0032ea000d0018ba0033b6000d0058ad0016ab00180054b20012d8001700544d00130d000f00585f0017b800090054d10013d100130058630017f600130058930017f4001b0054bd0013bb00130058880018260014005c5100235e00050058bf001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7578 : Good s t7578 := shift hs t7578 37385542828032 0x85200587b00100006820057d7000a0006b30057fa001800063500583a00170006a400585e000a00209700349f00070019e500323f0012001de20031ac001d001d4d0031a80003001d3a0031920012001d330031cd0009001dec0031ba001200163b0031a600180015350031a5000d0016b30031db00190016880031f90002001916003290001e0016270031f4000f00151b003202001600156d00320400100019700032a9000300163d00321e000d0016280032480018001903003333000800158b0032ea000d0018ba0033b6001d0058ad0016ab000600548700127c00030054940012fc00060054b20012d8001200544d00130d001700585a001a5b000900546f0015e2001b005848001a8900020054d10013d100020058630017f6000b0058930017f400010054bd0013bb0003005888001826000b005c5100235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7579 : Good s t7579 := shift hs t7579 37385542828032 0x1590074e500020006b70057e4001c0006820057d700040006b30057fa001b00063500583a00160006a400585e000d00209700349f00150019e500323f000a001de20031ac000a001d3a003192001500163b0031a600180016b30031db00050016880031f9000200191600329000130016270031f4000900151b003202001800156d00320400110019700032a9001400163d00321e0002001628003248000c001903003333000600158b0032ea000b0018ba0033b6000b0058ad0016ab00070058560016fc001800585a001a5b001b00546f0015e20013005848001a8900140054b900139a00180054b0001397001100585f0017b8000e0054d10013d1000b0058630017f6000b0058930017f4001c0054bd0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7580 : Good s t7580 := Bundle.recover ready fiveMask_ok wiredM76R28S0 30 (by decide) t7580 p1462 (by decide +kernel) (by decide +kernel)
lemma q7581 : Good s t7581 := Bundle.recover ready fiveMask_ok wiredM76R28S0 35 (by decide) t7581 p1463 (by decide +kernel) (by decide +kernel)
lemma q7582 : Good s t7582 := Bundle.recover ready fiveMask_ok wiredM76R28S0 40 (by decide) t7582 p1466 (by decide +kernel) (by decide +kernel)
lemma q7583 : Good s t7583 := shift hs t7583 37385542860800 0x6820074e500030019160057d7000e00151b00583a001900156d00585e00130054640031a5001a005872003202001a005885003204001500585f003333001a0054d10032ea00010058630033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7584 : Good s t7584 := Bundle.recover ready fiveMask_ok wiredM76R28S0 45 (by decide) t7584 p1467 (by decide +kernel) (by decide +kernel)
lemma q7585 : Good s t7585 := Bundle.recover ready fiveMask_ok wiredM76R28S0 50 (by decide) t7585 p1468 (by decide +kernel) (by decide +kernel)
lemma q7586 : Good s t7586 := Bundle.recover ready fiveMask_ok wiredM76R28S0 55 (by decide) t7586 p1469 (by decide +kernel) (by decide +kernel)
lemma q7587 : Good s t7587 := Bundle.recover ready fiveMask_ok wiredM76R28S1 0 (by decide) t7587 p1472 (by decide +kernel) (by decide +kernel)
lemma q7588 : Good s t7588 := Bundle.recover ready fiveMask_ok wiredM76R28S1 5 (by decide) t7588 p1473 (by decide +kernel) (by decide +kernel)
lemma q7589 : Good s t7589 := Bundle.recover ready fiveMask_ok wiredM76R28S1 10 (by decide) t7589 p1474 (by decide +kernel) (by decide +kernel)
lemma q7590 : Good s t7590 := shift hs t7590 37385543876608 0x6b70074e5000300163b0057d7000e0016b300583a001900168800585e00130058500031a5001a005487003202001a005494003204001500585a003333001a00546f0032ea00010058480033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7591 : Good s t7591 := Bundle.recover ready fiveMask_ok wiredM76R28S1 15 (by decide) t7591 p1475 (by decide +kernel) (by decide +kernel)
lemma q7592 : Good s t7592 := Bundle.recover ready fiveMask_ok wiredM76R28S1 20 (by decide) t7592 p1478 (by decide +kernel) (by decide +kernel)
lemma q7593 : Good s t7593 := Bundle.recover ready fiveMask_ok wiredM76R28S1 25 (by decide) t7593 p1479 (by decide +kernel) (by decide +kernel)
lemma q7594 : Good s t7594 := Bundle.recover ready fiveMask_ok wiredM76R28S1 30 (by decide) t7594 p1480 (by decide +kernel) (by decide +kernel)
lemma q7595 : Good s t7595 := Bundle.recover ready fiveMask_ok wiredM76R28S1 35 (by decide) t7595 p1481 (by decide +kernel) (by decide +kernel)
noncomputable def cells143 : List ℕ := [rawCell9152, rawCell9153, rawCell9154, rawCell9155, rawCell9156, rawCell9157, rawCell9158, rawCell9159, rawCell9160, rawCell9161, rawCell9162, rawCell9163, rawCell9164, rawCell9165, rawCell9166, rawCell9167, rawCell9168, rawCell9169, rawCell9170, rawCell9171, rawCell9172, rawCell9173, rawCell9174, rawCell9175, rawCell9176, rawCell9177, rawCell9178, rawCell9179, rawCell9180, rawCell9181, rawCell9182, rawCell9183, rawCell9184, rawCell9185, rawCell9186, rawCell9187, rawCell9188, rawCell9189, rawCell9190, rawCell9191, rawCell9192, rawCell9193, rawCell9194, rawCell9195, rawCell9196, rawCell9197, rawCell9198, rawCell9199, rawCell9200, rawCell9201, rawCell9202, rawCell9203, rawCell9204, rawCell9205, rawCell9206, rawCell9207, rawCell9208, rawCell9209, rawCell9210, rawCell9211, rawCell9212, rawCell9213, rawCell9214, rawCell9215]
noncomputable def group143 : Short.Bucket s stream stride := ⟨cells143,by decide +kernel,directPush (x:=rawCell9152) (by decide +kernel) q7532 (directPush (x:=rawCell9153) (by decide +kernel) q7533 (directPush (x:=rawCell9154) (by decide +kernel) q7534 (directPush (x:=rawCell9155) (by decide +kernel) q7535 (directPush (x:=rawCell9156) (by decide +kernel) q7536 (directPush (x:=rawCell9157) (by decide +kernel) q7537 (directPush (x:=rawCell9158) (by decide +kernel) q7538 (directPush (x:=rawCell9159) (by decide +kernel) q7539 (directPush (x:=rawCell9160) (by decide +kernel) q7540 (directPush (x:=rawCell9161) (by decide +kernel) q7541 (directPush (x:=rawCell9162) (by decide +kernel) q7542 (directPush (x:=rawCell9163) (by decide +kernel) q7543 (directPush (x:=rawCell9164) (by decide +kernel) q7544 (directPush (x:=rawCell9165) (by decide +kernel) q7545 (directPush (x:=rawCell9166) (by decide +kernel) q7546 (directPush (x:=rawCell9167) (by decide +kernel) q7547 (directPush (x:=rawCell9168) (by decide +kernel) q7548 (directPush (x:=rawCell9169) (by decide +kernel) q7549 (directPush (x:=rawCell9170) (by decide +kernel) q7550 (directPush (x:=rawCell9171) (by decide +kernel) q7551 (directPush (x:=rawCell9172) (by decide +kernel) q7552 (directPush (x:=rawCell9173) (by decide +kernel) q7553 (directPush (x:=rawCell9174) (by decide +kernel) q7554 (directPush (x:=rawCell9175) (by decide +kernel) q7555 (directPush (x:=rawCell9176) (by decide +kernel) q7556 (directPush (x:=rawCell9177) (by decide +kernel) q7557 (directPush (x:=rawCell9178) (by decide +kernel) q7558 (directPush (x:=rawCell9179) (by decide +kernel) q7559 (directPush (x:=rawCell9180) (by decide +kernel) q7560 (directPush (x:=rawCell9181) (by decide +kernel) q7561 (directPush (x:=rawCell9182) (by decide +kernel) q7562 (directPush (x:=rawCell9183) (by decide +kernel) q7563 (directPush (x:=rawCell9184) (by decide +kernel) q7564 (directPush (x:=rawCell9185) (by decide +kernel) q7565 (directPush (x:=rawCell9186) (by decide +kernel) q7566 (directPush (x:=rawCell9187) (by decide +kernel) q7567 (directPush (x:=rawCell9188) (by decide +kernel) q7568 (directPush (x:=rawCell9189) (by decide +kernel) q7569 (directPush (x:=rawCell9190) (by decide +kernel) q7570 (directPush (x:=rawCell9191) (by decide +kernel) q7571 (directPush (x:=rawCell9192) (by decide +kernel) q7572 (directPush (x:=rawCell9193) (by decide +kernel) q7573 (directPush (x:=rawCell9194) (by decide +kernel) q7574 (directPush (x:=rawCell9195) (by decide +kernel) q7575 (directPush (x:=rawCell9196) (by decide +kernel) q7576 (directPush (x:=rawCell9197) (by decide +kernel) q7577 (directPush (x:=rawCell9198) (by decide +kernel) q7578 (directPush (x:=rawCell9199) (by decide +kernel) q7579 (directPush (x:=rawCell9200) (by decide +kernel) q7580 (directPush (x:=rawCell9201) (by decide +kernel) q7581 (directPush (x:=rawCell9202) (by decide +kernel) q7582 (directPush (x:=rawCell9203) (by decide +kernel) q7583 (directPush (x:=rawCell9204) (by decide +kernel) q7584 (directPush (x:=rawCell9205) (by decide +kernel) q7585 (directPush (x:=rawCell9206) (by decide +kernel) q7586 (directPush (x:=rawCell9207) (by decide +kernel) q7587 (directPush (x:=rawCell9208) (by decide +kernel) q7588 (directPush (x:=rawCell9209) (by decide +kernel) q7589 (directPush (x:=rawCell9210) (by decide +kernel) q7590 (directPush (x:=rawCell9211) (by decide +kernel) q7591 (directPush (x:=rawCell9212) (by decide +kernel) q7592 (directPush (x:=rawCell9213) (by decide +kernel) q7593 (directPush (x:=rawCell9214) (by decide +kernel) q7594 (directPush (x:=rawCell9215) (by decide +kernel) q7595 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q7596 : Good s t7596 := Bundle.recover ready fiveMask_ok wiredM76R28S1 40 (by decide) t7596 p1484 (by decide +kernel) (by decide +kernel)
lemma q7597 : Good s t7597 := Bundle.recover ready fiveMask_ok wiredM76R28S1 45 (by decide) t7597 p1485 (by decide +kernel) (by decide +kernel)
lemma q7598 : Good s t7598 := Bundle.recover ready fiveMask_ok wiredM76R28S1 50 (by decide) t7598 p1486 (by decide +kernel) (by decide +kernel)
lemma q7599 : Good s t7599 := Bundle.recover ready fiveMask_ok wiredM76R28S1 55 (by decide) t7599 p1487 (by decide +kernel) (by decide +kernel)
lemma q7600 : Good s t7600 := Bundle.recover ready fiveMask_ok wiredM76R28S2 0 (by decide) t7600 p1490 (by decide +kernel) (by decide +kernel)
lemma q7601 : Good s t7601 := Bundle.recover ready fiveMask_ok wiredM76R28S2 5 (by decide) t7601 p1491 (by decide +kernel) (by decide +kernel)
lemma q7602 : Good s t7602 := Bundle.recover ready fiveMask_ok wiredM76R28S2 10 (by decide) t7602 p1492 (by decide +kernel) (by decide +kernel)
lemma q7603 : Good s t7603 := Bundle.recover ready fiveMask_ok wiredM76R28S2 15 (by decide) t7603 p1493 (by decide +kernel) (by decide +kernel)
lemma q7604 : Good s t7604 := shift hs t7604 37385576382464 0x8520074e50003001d4d0057d7000e001d3300583a0019001dec00585e0013005dd70031a5001a005e01003202001a005e0e003204001500603d003333001a005e300032ea00010060120033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7605 : Good s t7605 := shift hs t7605 37386616569856 0x9670074e500030023720057d7000e00231600583a00190023cb00585e00130061b60031a5001a0061ac003202001a0061bb00320400150063ec003333001a0061c70032ea00010063e10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7606 : Good s t7606 := shift hs t7606 37417755082754 0x43b0074e50003000e9c0057d7000e000dbd00583a001900111c00585e0013004e040031a5001a004d63003202001a005337003204001500529e003333001a0052600032ea00010057f70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7607 : Good s t7607 := shift hs t7607 37417755082785 0x33d0074e50003000c1e0057d7000e000dbe00583a0019000dbd00585e001300492f0031a5001a004d8e003202001a004d6300320400150052d6003333001a00529e0032ea00010052600033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7608 : Good s t7608 := shift hs t7608 37417755082816 0x42d0074e50003000d3c0057d7000e000fce00583a0019000dbe00585e0013004d390031a5001a005209003202001a004d8e003204001500573b003333001a0052d60032ea000100529e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7609 : Good s t7609 := shift hs t7609 37417755082784 0x740074e500080002e70057d700050003110057fa001c00042d00583a000900033d00585e00120015c700323f001500101c003192000a000e54003290000f000c800031f40018000d3c003202000d000c1e003204001a0011290032a90007000ed900321e0005000cc70032480002000fce0033330016000dbe0032ea000d000dbd0033b6000d004ed60016ab0018004d390012d8001700492f00130d000f0052090017b80009004d8e0013d10013004d630017f600130052880017f4001b004eb70013bb0013004e37001826001400573b00235e00050052d6001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7610 : Good s t7610 := shift hs t7610 37417755082784 0x43d00587b00100002e70057d7000a0003110057fa001800042d00583a001700033d00585e000a00149a00349f00070015c700323f0012000fdf0031ac001d000f230031a8000300101c00319200120011bf0031cd0009000f820031ba0012000c660031a60018000c230031a5000d000e5e0031db0019000ce20031f90002000e54003290001e000c800031f4000f000d3c0032020016000c1e00320400100011290032a90003000ed900321e000d000cc70032480018000fce0033330008000dbe0032ea000d000dbd0033b6001d004ed60016ab0006004d5a00127c00030048a60012fc0006004d390012d8001200492f00130d0017005210001a5b0009004d840015e2001b004d51001a890002004d8e0013d10002004d630017f6000b0052880017f40001004eb70013bb0003004e37001826000b00573b00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7611 : Good s t7611 := shift hs t7611 37417755083777 0x3290074e50003000cc30057d7000e000cc700583a0019000ec100585e0013004f500031a5001a0049af003202001a004ee70032040015004eb7003333001a004e370032ea00010053310033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7612 : Good s t7612 := shift hs t7612 37417755083808 0x3110074e50003000c800057d7000e000ed900583a0019000cc700585e0013004ee80031a5001a004e17003202001a0049af0032040015005288003333001a004eb70032ea0001004e370033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7613 : Good s t7613 := shift hs t7613 37417755083776 0x620074e500080002f30057d700050003f80057fa001c00031100583a000900032900585e001200196d00323f00150018e4003192000a0013c9003290000f0013920031f40018000c80003202000d000cc3003204001a0017530032a9000700112900321e00050012770032480002000ed90033330016000cc70032ea000d000ec10033b6000d004e0a0016ab0018004ee80012d80017004f5000130d000f004e170017b800090049af0013d10013004ee70017f6001300543e0017f4001b0050820013bb001300539c001826001400528800235e0005004eb7001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7614 : Good s t7614 := shift hs t7614 37417755083776 0x43200587b00100002f30057d7000a0003f80057fa001800031100583a001700032900585e000a0012e900349f000700196d00323f0012000f3e0031ac001d0015060031a800030018e4003192001200101c0031cd000900102a0031ba0012000c9a0031a60018000e550031a5000d000c230031db0019000ce70031f900020013c9003290001e0013920031f4000f000c800032020016000cc300320400100017530032a9000300112900321e000d0012770032480018000ed90033330008000cc70032ea000d000ec10033b6001d004e0a0016ab000600494d00127c00030049c10012fc0006004ee80012d80012004f5000130d0017004d39001a5b000900492f0015e2001b004e04001a8900020049af0013d10002004ee70017f6000b00543e0017f400010050820013bb000300539c001826000b00528800235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7615 : Good s t7615 := shift hs t7615 37417755084800 0x3f80074e500030013920057d7000e00112900583a001900127700585e001300545e0031a5001a005061003202001a005093003204001500543e003333001a0050820032ea000100539c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7616 : Good s t7616 := shift hs t7616 37417755083776 0x620074e500020002fd0057e4001c0002f30057d700040003f80057fa001b00031100583a001600032900585e000d0012e900349f001500196d00323f000a000f3e0031ac000a0018e40031920015000c9a0031a60018000c230031db0005000ce70031f900020013c900329000130013920031f40009000c800032020018000cc300320400110017530032a9001400112900321e0002001277003248000c000ed90033330006000cc70032ea000b000ec10033b6000b004e0a0016ab000700545e0016fc0018004d39001a5b001b00492f0015e20013004e04001a89001400506100139a00180050930013970011004e170017b8000e0049af0013d1000b004ee70017f6000b00543e0017f4001c0050820013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7617 : Good s t7617 := Bundle.recover ready fiveMask_ok wiredM76R21S0 0 (by decide) t7617 q6379 (by decide +kernel) (by decide +kernel)
lemma q7618 : Good s t7618 := Bundle.recover ready fiveMask_ok wiredM76R28S2 20 (by decide) t7618 p1496 (by decide +kernel) (by decide +kernel)
lemma q7619 : Good s t7619 := Bundle.recover ready fiveMask_ok wiredM76R28S2 25 (by decide) t7619 p1497 (by decide +kernel) (by decide +kernel)
lemma q7620 : Good s t7620 := shift hs t7620 37417755115521 0x2f80074e50003000e450057d7000e000c1e00583a0019000e9c00585e00130049c10031a5001a004e0f003202001a0053580032040015004d8e003333001a004d630032ea00010053370033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7621 : Good s t7621 := shift hs t7621 37417755115552 0x2e70074e50003000e540057d7000e000d3c00583a0019000c1e00585e001300494d0031a5001a005293003202001a004e0f0032040015005209003333001a004d8e0032ea0001004d630033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7622 : Good s t7622 := shift hs t7622 37417755115520 0x40100587b00100003e40057d7000a0002f30057fa00180002e700583a00170002f800585e000a0010fb00349f000700129c00323f0012000ff40031ac001d0018a10031a800030015060031920012000f230031cd0009000f7d0031ba00120010d20031a60018000c9a0031a5000d000c660031db0019000c860031f90002001736003290001e0013c90031f4000f000e540032020016000e4500320400100013920032a90003000c8000321e000d000cc30032480018000d3c0033330008000c1e0032ea000d000e9c0033b6001d00535f0016ab0006004f2a00127c0003004ef70012fc000600494d0012d800120049c100130d0017004d5a001a5b00090048a60015e2001b004dec001a890002004e0f0013d100020053580017f6000b004e170017f400010049af0013bb0003004ee7001826000b00520900235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7623 : Good s t7623 := shift hs t7623 37417755116544 0x2f30074e500030013c90057d7000e000c8000583a0019000cc300585e0013004f660031a5001a004fbe003202001a004ffd0032040015004e17003333001a0049af0032ea0001004ee70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7624 : Good s t7624 := shift hs t7624 37417755115520 0x580074e500020002d10057e4001c0003e40057d700040002f30057fa001b0002e700583a00160002f800585e000d0010fb00349f001500129c00323f000a000ff40031ac000a00150600319200150010d20031a60018000c660031db0005000c860031f9000200173600329000130013c90031f40009000e540032020018000e4500320400110013920032a90014000c8000321e0002000cc3003248000c000d3c0033330006000c1e0032ea000b000e9c0033b6000b00535f0016ab0007004f660016fc0018004d5a001a5b001b0048a60015e20013004dec001a890014004fbe00139a0018004ffd00139700110052930017b8000e004e0f0013d1000b0053580017f6000b004e170017f4001c0049af0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7625 : Good s t7625 := Bundle.recover ready fiveMask_ok wiredM76R21S0 5 (by decide) t7625 q6385 (by decide +kernel) (by decide +kernel)
lemma q7626 : Good s t7626 := Bundle.recover ready fiveMask_ok wiredM76R28S2 30 (by decide) t7626 p1498 (by decide +kernel) (by decide +kernel)
lemma q7627 : Good s t7627 := Bundle.recover ready fiveMask_ok wiredM76R28S2 35 (by decide) t7627 p1499 (by decide +kernel) (by decide +kernel)
lemma q7628 : Good s t7628 := shift hs t7628 37417755148288 0x3e40074e500030017360057d7000e000e5400583a0019000e4500585e0013004ff40031a5001a00543f003202001a0054200032040015005293003333001a004e0f0032ea00010053580033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7629 : Good s t7629 := Bundle.recover ready fiveMask_ok wiredM76R21S0 10 (by decide) t7629 q6388 (by decide +kernel) (by decide +kernel)
lemma q7630 : Good s t7630 := Bundle.recover ready fiveMask_ok wiredM76R21S0 15 (by decide) t7630 q6389 (by decide +kernel) (by decide +kernel)
lemma q7631 : Good s t7631 := Bundle.recover ready fiveMask_ok wiredM76R21S0 20 (by decide) t7631 q6390 (by decide +kernel) (by decide +kernel)
lemma q7632 : Good s t7632 := Bundle.recover ready fiveMask_ok wiredM76R28S2 40 (by decide) t7632 p1503 (by decide +kernel) (by decide +kernel)
lemma q7633 : Good s t7633 := Bundle.recover ready fiveMask_ok wiredM76R28S2 45 (by decide) t7633 p758 (by decide +kernel) (by decide +kernel)
lemma q7634 : Good s t7634 := Bundle.recover ready fiveMask_ok wiredM76R28S2 50 (by decide) t7634 p1502 (by decide +kernel) (by decide +kernel)
lemma q7635 : Good s t7635 := shift hs t7635 37417756131329 0x3330074e50003000c860057d7000e000ce200583a0019000e9000585e0013004f3f0031a5001a0048a6003202001a004dec0032040015004d84003333001a004d510032ea00010052ad0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7636 : Good s t7636 := shift hs t7636 37417756131360 0x3270074e50003000c660057d7000e000e5e00583a0019000ce200585e0013004de00031a5001a004d5a003202001a0048a60032040015005210003333001a004d840032ea0001004d510033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7637 : Good s t7637 := shift hs t7637 37417756131328 0x5a0074e500080002d10057d700050002fd0057fa001c00032700583a000900033300585e001200136a00323f0015000f3e003192000a0010d2003290000f000c9a0031f40018000c66003202000d000c86003204001a000e550032a90007000c2300321e0005000ce70032480002000e5e0033330016000ce20032ea000d000e900033b6000d00547a0016ab0018004de00012d80017004f3f00130d000f004d5a0017b800090048a60013d10013004dec0017f60013004d390017f4001b00492f0013bb0013004e04001826001400521000235e0005004d84001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7638 : Good s t7638 := shift hs t7638 37417756131328 0x42e00587b00100002d10057d7000a0002fd0057fa001800032700583a001700033300585e000a0012e600349f000700136a00323f00120013140031ac001d000ff40031a80003000f3e0031920012000fdf0031cd00090010160031ba0012000e1e0031a60018000e7d0031a5000d00107b0031db001900107a0031f900020010d2003290001e000c9a0031f4000f000c660032020016000c860032040010000e550032a90003000c2300321e000d000ce70032480018000e5e0033330008000ce20032ea000d000e900033b6001d00547a0016ab0006004ed600127c0003004f100012fc0006004de00012d80012004f3f00130d0017005353001a5b0009004f8c0015e2001b00537a001a8900020048a60013d10002004dec0017f6000b004d390017f4000100492f0013bb0003004e04001826000b00521000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7639 : Good s t7639 := shift hs t7639 37417756132352 0x2fd0074e50003000c9a0057d7000e000c2300583a0019000ce700585e00130053380031a5001a00494d003202001a0049c10032040015004d39003333001a00492f0032ea0001004e040033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7640 : Good s t7640 := shift hs t7640 37417756131328 0x5a0074e500020004020057e4001c0002d10057d700040002fd0057fa001b00032700583a001600033300585e000d0012e600349f001500136a00323f000a0013140031ac000a000f3e0031920015000e1e0031a6001800107b0031db000500107a0031f900020010d20032900013000c9a0031f40009000c660032020018000c860032040011000e550032a90014000c2300321e0002000ce7003248000c000e5e0033330006000ce20032ea000b000e900033b6000b00547a0016ab00070053380016fc0018005353001a5b001b004f8c0015e2001300537a001a89001400494d00139a00180049c10013970011004d5a0017b8000e0048a60013d1000b004dec0017f6000b004d390017f4001c00492f0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7641 : Good s t7641 := Bundle.recover ready fiveMask_ok wiredM76R28S2 55 (by decide) t7641 p757 (by decide +kernel) (by decide +kernel)
lemma q7642 : Good s t7642 := Bundle.recover ready fiveMask_ok wiredM76R28S3 0 (by decide) t7642 p1504 (by decide +kernel) (by decide +kernel)
lemma q7643 : Good s t7643 := Bundle.recover ready fiveMask_ok wiredM76R28S3 5 (by decide) t7643 p1505 (by decide +kernel) (by decide +kernel)
lemma q7644 : Good s t7644 := Bundle.recover ready fiveMask_ok wiredM76R28S3 10 (by decide) t7644 p1508 (by decide +kernel) (by decide +kernel)
lemma q7645 : Good s t7645 := shift hs t7645 37417756164096 0x2d10074e500030010d20057d7000e000c6600583a0019000c8600585e0013004e0a0031a5001a004f2a003202001a004ef70032040015004d5a003333001a0048a60032ea0001004dec0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7646 : Good s t7646 := Bundle.recover ready fiveMask_ok wiredM76R28S3 15 (by decide) t7646 p759 (by decide +kernel) (by decide +kernel)
lemma q7647 : Good s t7647 := Bundle.recover ready fiveMask_ok wiredM76R28S3 20 (by decide) t7647 p760 (by decide +kernel) (by decide +kernel)
lemma q7648 : Good s t7648 := Bundle.recover ready fiveMask_ok wiredM76R28S3 25 (by decide) t7648 p761 (by decide +kernel) (by decide +kernel)
lemma q7649 : Good s t7649 := Bundle.recover ready fiveMask_ok wiredM76R28S3 30 (by decide) t7649 p1509 (by decide +kernel) (by decide +kernel)
lemma q7650 : Good s t7650 := Bundle.recover ready fiveMask_ok wiredM76R28S3 35 (by decide) t7650 p1510 (by decide +kernel) (by decide +kernel)
lemma q7651 : Good s t7651 := Bundle.recover ready fiveMask_ok wiredM76R28S3 40 (by decide) t7651 p762 (by decide +kernel) (by decide +kernel)
lemma q7652 : Good s t7652 := Bundle.recover ready fiveMask_ok wiredM76R28S3 45 (by decide) t7652 p1511 (by decide +kernel) (by decide +kernel)
lemma q7653 : Good s t7653 := Bundle.recover ready fiveMask_ok wiredM76R28S3 50 (by decide) t7653 p1514 (by decide +kernel) (by decide +kernel)
lemma q7654 : Good s t7654 := Bundle.recover ready fiveMask_ok wiredM76R28S3 55 (by decide) t7654 p1515 (by decide +kernel) (by decide +kernel)
lemma q7655 : Good s t7655 := shift hs t7655 37417757179904 0x4020074e50003000e1e0057d7000e00107b00583a001900107a00585e00130055f80031a5001a004ed6003202001a004f100032040015005353003333001a004f8c0032ea000100537a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7656 : Good s t7656 := Bundle.recover ready fiveMask_ok wiredM76R28S4 0 (by decide) t7656 p763 (by decide +kernel) (by decide +kernel)
lemma q7657 : Good s t7657 := Bundle.recover ready fiveMask_ok wiredM76R28S4 5 (by decide) t7657 p769 (by decide +kernel) (by decide +kernel)
lemma q7658 : Good s t7658 := Bundle.recover ready fiveMask_ok wiredM76R28S4 10 (by decide) t7658 p770 (by decide +kernel) (by decide +kernel)
lemma q7659 : Good s t7659 := Bundle.recover ready fiveMask_ok wiredM76R28S4 15 (by decide) t7659 p771 (by decide +kernel) (by decide +kernel)
noncomputable def cells144 : List ℕ := [rawCell9216, rawCell9217, rawCell9218, rawCell9219, rawCell9220, rawCell9221, rawCell9222, rawCell9223, rawCell9224, rawCell9225, rawCell9226, rawCell9227, rawCell9228, rawCell9229, rawCell9230, rawCell9231, rawCell9232, rawCell9233, rawCell9234, rawCell9235, rawCell9236, rawCell9237, rawCell9238, rawCell9239, rawCell9240, rawCell9241, rawCell9242, rawCell9243, rawCell9244, rawCell9245, rawCell9246, rawCell9247, rawCell9248, rawCell9249, rawCell9250, rawCell9251, rawCell9252, rawCell9253, rawCell9254, rawCell9255, rawCell9256, rawCell9257, rawCell9258, rawCell9259, rawCell9260, rawCell9261, rawCell9262, rawCell9263, rawCell9264, rawCell9265, rawCell9266, rawCell9267, rawCell9268, rawCell9269, rawCell9270, rawCell9271, rawCell9272, rawCell9273, rawCell9274, rawCell9275, rawCell9276, rawCell9277, rawCell9278, rawCell9279]
noncomputable def group144 : Short.Bucket s stream stride := ⟨cells144,by decide +kernel,directPush (x:=rawCell9216) (by decide +kernel) q7596 (directPush (x:=rawCell9217) (by decide +kernel) q7597 (directPush (x:=rawCell9218) (by decide +kernel) q7598 (directPush (x:=rawCell9219) (by decide +kernel) q7599 (directPush (x:=rawCell9220) (by decide +kernel) q7600 (directPush (x:=rawCell9221) (by decide +kernel) q7601 (directPush (x:=rawCell9222) (by decide +kernel) q7602 (directPush (x:=rawCell9223) (by decide +kernel) q7603 (directPush (x:=rawCell9224) (by decide +kernel) q7604 (directPush (x:=rawCell9225) (by decide +kernel) q7605 (directPush (x:=rawCell9226) (by decide +kernel) q7606 (directPush (x:=rawCell9227) (by decide +kernel) q7607 (directPush (x:=rawCell9228) (by decide +kernel) q7608 (directPush (x:=rawCell9229) (by decide +kernel) q7609 (directPush (x:=rawCell9230) (by decide +kernel) q7610 (directPush (x:=rawCell9231) (by decide +kernel) q7611 (directPush (x:=rawCell9232) (by decide +kernel) q7612 (directPush (x:=rawCell9233) (by decide +kernel) q7613 (directPush (x:=rawCell9234) (by decide +kernel) q7614 (directPush (x:=rawCell9235) (by decide +kernel) q7615 (directPush (x:=rawCell9236) (by decide +kernel) q7616 (directPush (x:=rawCell9237) (by decide +kernel) q7617 (directPush (x:=rawCell9238) (by decide +kernel) q7618 (directPush (x:=rawCell9239) (by decide +kernel) q7619 (directPush (x:=rawCell9240) (by decide +kernel) q7620 (directPush (x:=rawCell9241) (by decide +kernel) q7621 (directPush (x:=rawCell9242) (by decide +kernel) q7622 (directPush (x:=rawCell9243) (by decide +kernel) q7623 (directPush (x:=rawCell9244) (by decide +kernel) q7624 (directPush (x:=rawCell9245) (by decide +kernel) q7625 (directPush (x:=rawCell9246) (by decide +kernel) q7626 (directPush (x:=rawCell9247) (by decide +kernel) q7627 (directPush (x:=rawCell9248) (by decide +kernel) q7628 (directPush (x:=rawCell9249) (by decide +kernel) q7629 (directPush (x:=rawCell9250) (by decide +kernel) q7630 (directPush (x:=rawCell9251) (by decide +kernel) q7631 (directPush (x:=rawCell9252) (by decide +kernel) q7632 (directPush (x:=rawCell9253) (by decide +kernel) q7633 (directPush (x:=rawCell9254) (by decide +kernel) q7634 (directPush (x:=rawCell9255) (by decide +kernel) q7635 (directPush (x:=rawCell9256) (by decide +kernel) q7636 (directPush (x:=rawCell9257) (by decide +kernel) q7637 (directPush (x:=rawCell9258) (by decide +kernel) q7638 (directPush (x:=rawCell9259) (by decide +kernel) q7639 (directPush (x:=rawCell9260) (by decide +kernel) q7640 (directPush (x:=rawCell9261) (by decide +kernel) q7641 (directPush (x:=rawCell9262) (by decide +kernel) q7642 (directPush (x:=rawCell9263) (by decide +kernel) q7643 (directPush (x:=rawCell9264) (by decide +kernel) q7644 (directPush (x:=rawCell9265) (by decide +kernel) q7645 (directPush (x:=rawCell9266) (by decide +kernel) q7646 (directPush (x:=rawCell9267) (by decide +kernel) q7647 (directPush (x:=rawCell9268) (by decide +kernel) q7648 (directPush (x:=rawCell9269) (by decide +kernel) q7649 (directPush (x:=rawCell9270) (by decide +kernel) q7650 (directPush (x:=rawCell9271) (by decide +kernel) q7651 (directPush (x:=rawCell9272) (by decide +kernel) q7652 (directPush (x:=rawCell9273) (by decide +kernel) q7653 (directPush (x:=rawCell9274) (by decide +kernel) q7654 (directPush (x:=rawCell9275) (by decide +kernel) q7655 (directPush (x:=rawCell9276) (by decide +kernel) q7656 (directPush (x:=rawCell9277) (by decide +kernel) q7657 (directPush (x:=rawCell9278) (by decide +kernel) q7658 (directPush (x:=rawCell9279) (by decide +kernel) q7659 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q7660 : Good s t7660 := Bundle.recover ready fiveMask_ok wiredM76R28S4 20 (by decide) t7660 p1516 (by decide +kernel) (by decide +kernel)
lemma q7661 : Good s t7661 := Bundle.recover ready fiveMask_ok wiredM76R28S4 25 (by decide) t7661 p772 (by decide +kernel) (by decide +kernel)
lemma q7662 : Good s t7662 := Bundle.recover ready fiveMask_ok wiredM76R28S4 30 (by decide) t7662 p773 (by decide +kernel) (by decide +kernel)
lemma q7663 : Good s t7663 := Bundle.recover ready fiveMask_ok wiredM76R28S4 35 (by decide) t7663 p1517 (by decide +kernel) (by decide +kernel)
lemma q7664 : Good s t7664 := Bundle.recover ready fiveMask_ok wiredM76R28S4 40 (by decide) t7664 p1520 (by decide +kernel) (by decide +kernel)
lemma q7665 : Good s t7665 := Bundle.recover ready fiveMask_ok wiredM76R28S4 45 (by decide) t7665 p774 (by decide +kernel) (by decide +kernel)
lemma q7666 : Good s t7666 := Bundle.recover ready fiveMask_ok wiredM76R28S4 50 (by decide) t7666 p780 (by decide +kernel) (by decide +kernel)
lemma q7667 : Good s t7667 := shift hs t7667 37417788637185 0x4420074e50003000f7d0057d7000e000f8200583a001900124900585e0013004b790031a5001a004b96003202001a004fb70032040015005012003333001a004fba0032ea00010053c30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7668 : Good s t7668 := shift hs t7668 37417788637216 0x43d0074e50003000f230057d7000e0011bf00583a0019000f8200585e0013004b740031a5001a004fc0003202001a004b9600320400150053a9003333001a0050120032ea0001004fba0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7669 : Good s t7669 := shift hs t7669 37417788637184 0x820074e500080004010057d700050004320057fa001c00043d00583a000900044200585e00120019e900323f0015001b61003192000a0018a1003290000f0015060031f40018000f23003202000d000f7d003204001a0018e40032a9000700101c00321e000500102a00324800020011bf0033330016000f820032ea000d0012490033b6000d004f5a0016ab0018004b740012d80017004b7900130d000f004fc00017b80009004b960013d10013004fb70017f60013004fc90017f4001b004bcc0013bb001300503100182600140053a900235e0005005012001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7670 : Good s t7670 := shift hs t7670 37417788637184 0x86d00587b00100004010057d7000a0004320057fa001800043d00583a001700044200585e000a0018f100349f00070019e900323f0012001b920031ac001d001ada0031a80003001b610031920012001bd80031cd0009001bea0031ba0012000ff40031a60018000f3e0031a5000d000fdf0031db00190010160031f900020018a1003290001e0015060031f4000f000f230032020016000f7d00320400100018e40032a9000300101c00321e000d00102a00324800180011bf0033330008000f820032ea000d0012490033b6001d004f5a0016ab0006004b8600127c0003004b390012fc0006004b740012d80012004b7900130d0017004fb4001a5b0009004b7a0015e2001b004f81001a890002004b960013d10002004fb70017f6000b004fc90017f40001004bcc0013bb0003005031001826000b0053a900235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7671 : Good s t7671 := shift hs t7671 37417788638208 0x4320074e500030015060057d7000e00101c00583a001900102a00585e00130050f70031a5001a004ce0003202001a004cd40032040015004fc9003333001a004bcc0032ea00010050310033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7672 : Good s t7672 := shift hs t7672 37417788637184 0x820074e5000200042e0057e4001c0004010057d700040004320057fa001b00043d00583a001600044200585e000d0018f100349f00150019e900323f000a001b920031ac000a001b610031920015000ff40031a60018000fdf0031db00050010160031f900020018a100329000130015060031f40009000f230032020018000f7d00320400110018e40032a9001400101c00321e000200102a003248000c0011bf0033330006000f820032ea000b0012490033b6000b004f5a0016ab00070050f70016fc0018004fb4001a5b001b004b7a0015e20013004f81001a890014004ce000139a0018004cd40013970011004fc00017b8000e004b960013d1000b004fb70017f6000b004fc90017f4001c004bcc0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7673 : Good s t7673 := Bundle.recover ready fiveMask_ok wiredM76R28S4 55 (by decide) t7673 p1521 (by decide +kernel) (by decide +kernel)
lemma q7674 : Good s t7674 := shift hs t7674 37417788669952 0x4010074e500030018a10057d7000e000f2300583a0019000f7d00585e0013004c600031a5001a0050f8003202001a0050f40032040015004fc0003333001a004b960032ea0001004fb70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7675 : Good s t7675 := Bundle.recover ready fiveMask_ok wiredM76R28S5 0 (by decide) t7675 p1522 (by decide +kernel) (by decide +kernel)
lemma q7676 : Good s t7676 := Bundle.recover ready fiveMask_ok wiredM76R28S5 5 (by decide) t7676 p1523 (by decide +kernel) (by decide +kernel)
lemma q7677 : Good s t7677 := Bundle.recover ready fiveMask_ok wiredM76R28S5 10 (by decide) t7677 p1526 (by decide +kernel) (by decide +kernel)
lemma q7678 : Good s t7678 := Bundle.recover ready fiveMask_ok wiredM76R28S5 15 (by decide) t7678 p1527 (by decide +kernel) (by decide +kernel)
lemma q7679 : Good s t7679 := shift hs t7679 37417789685760 0x42e0074e50003000ff40057d7000e000fdf00583a001900101600585e0013004f690031a5001a004b86003202001a004b390032040015004fb4003333001a004b7a0032ea0001004f810033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7680 : Good s t7680 := Bundle.recover ready fiveMask_ok wiredM76R28S5 20 (by decide) t7680 p1528 (by decide +kernel) (by decide +kernel)
lemma q7681 : Good s t7681 := Bundle.recover ready fiveMask_ok wiredM76R28S5 25 (by decide) t7681 p1529 (by decide +kernel) (by decide +kernel)
lemma q7682 : Good s t7682 := Bundle.recover ready fiveMask_ok wiredM76R28S5 30 (by decide) t7682 p1532 (by decide +kernel) (by decide +kernel)
lemma q7683 : Good s t7683 := Bundle.recover ready fiveMask_ok wiredM76R28S5 35 (by decide) t7683 p1533 (by decide +kernel) (by decide +kernel)
lemma q7684 : Good s t7684 := Bundle.recover ready fiveMask_ok wiredM76R28S5 40 (by decide) t7684 p1534 (by decide +kernel) (by decide +kernel)
lemma q7685 : Good s t7685 := Bundle.recover ready fiveMask_ok wiredM76R28S5 45 (by decide) t7685 p1535 (by decide +kernel) (by decide +kernel)
lemma q7686 : Good s t7686 := Bundle.recover ready fiveMask_ok wiredM76R28S5 50 (by decide) t7686 p1538 (by decide +kernel) (by decide +kernel)
lemma q7687 : Good s t7687 := shift hs t7687 37417822191616 0x86d0074e50003001ada0057d7000e001bd800583a0019001bea00585e0013005bba0031a5001a005b99003202001a005bb00032040015005e2e003333001a005bd50032ea0001005e190033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7688 : Good s t7688 := shift hs t7688 37418828824577 0x47b0074e50003000f750057d7000e000f7900583a00190011c200585e0013004ab30031a5001a004ad2003202001a004f280032040015004f33003333001a004f160032ea00010052ed0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7689 : Good s t7689 := shift hs t7689 37418828824608 0x3f90074e50003000f080057d7000e00123b00583a0019000f7900585e0013004aef0031a5001a004f23003202001a004ad200320400150052f8003333001a004f330032ea0001004f160033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7690 : Good s t7690 := shift hs t7690 37418828824576 0x760074e500080004670057d700050004960057fa001c0003f900583a000900047b00585e001200199800323f00150015f2003192000a0018d8003290000f0015750031f40018000f08003202000d000f75003204001a0018d10032a9000700100b00321e0005001041003248000200123b0033330016000f790032ea000d0011c20033b6000d004e940016ab0018004aef0012d80017004ab300130d000f004f230017b80009004ad20013d10013004f280017f60013004f370017f4001b004b090013bb0013004f2c00182600140052f800235e0005004f33001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7691 : Good s t7691 := shift hs t7691 37418828824576 0x70700587b00100004670057d7000a0004960057fa00180003f900583a001700047b00585e000a00195500349f000700199800323f00120016c40031ac001d0015fb0031a800030015f2003192001200167d0031cd00090016b90031ba0012000fbc0031a60018000f560031a5000d0010b10031db001900100c0031f900020018d8003290001e0015750031f4000f000f080032020016000f7500320400100018d10032a9000300100b00321e000d001041003248001800123b0033330008000f790032ea000d0011c20033b6001d004e940016ab0006004a9500127c0003004a7e0012fc0006004aef0012d80012004ab300130d0017004f0b001a5b0009004ae70015e2001b004ee9001a890002004ad20013d10002004f280017f6000b004f370017f40001004b090013bb0003004f2c001826000b0052f800235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7692 : Good s t7692 := shift hs t7692 37418828825600 0x4960074e500030015750057d7000e00100b00583a001900104100585e00130050160031a5001a004c0e003202001a004c000032040015004f37003333001a004b090032ea0001004f2c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7693 : Good s t7693 := shift hs t7693 37418828824576 0x760074e500020004880057e4001c0004670057d700040004960057fa001b0003f900583a001600047b00585e000d00195500349f001500199800323f000a0016c40031ac000a0015f20031920015000fbc0031a600180010b10031db000500100c0031f900020018d800329000130015750031f40009000f080032020018000f7500320400110018d10032a9001400100b00321e0002001041003248000c00123b0033330006000f790032ea000b0011c20033b6000b004e940016ab00070050160016fc0018004f0b001a5b001b004ae70015e20013004ee9001a890014004c0e00139a0018004c000013970011004f230017b8000e004ad20013d1000b004f280017f6000b004f370017f4001c004b090013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7694 : Good s t7694 := shift hs t7694 37418828857344 0x4670074e500030018d80057d7000e000f0800583a0019000f7500585e0013004bc10031a5001a00501e003202001a004fff0032040015004f23003333001a004ad20032ea0001004f280033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7695 : Good s t7695 := shift hs t7695 37418829873152 0x4880074e50003000fbc0057d7000e0010b100583a001900100c00585e0013004eb30031a5001a004a95003202001a004a7e0032040015004f0b003333001a004ae70032ea0001004ee90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7696 : Good s t7696 := shift hs t7696 37418862379008 0x7070074e500030015fb0057d7000e00167d00583a00190016b900585e00130056580031a5001a005679003202001a0056620032040015005927003333001a0056b40032ea00010059170033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7697 : Good s t7697 := shift hs t7697 37419902566400 0x78b0074e50003001cf00057d7000e0019e500583a0019001cbd00585e0013005a160031a5001a005a32003202001a005a430032040015005d3f003333001a005a710032ea0001005d1d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7698 : Good s t7698 := shift hs t7698 37452114821121 0x63e0074e500030012fa0057d7000e00131200583a001900163e00585e00130051340031a5001a00503b003202001a00542f00320400150054cf003333001a00547e0032ea000100585c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7699 : Good s t7699 := shift hs t7699 37452114821152 0x5bd0074e5000300129c0057d7000e0015c700583a001900131200585e001300515c0031a5001a0053cd003202001a00503b0032040015005869003333001a0054cf0032ea000100547e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7700 : Good s t7700 := shift hs t7700 37452114821120 0x14c0074e5000800067a0057d700050006c50057fa001c0005bd00583a000900063e00585e00120022a700323f0015001d5a003192000a001e75003290000f001b240031f4001800129c003202000d0012fa003204001a001ea40032a9000700196d00321e0005001a4c00324800020015c700333300160013120032ea000d00163e0033b6000d0055cc0016ab001800515c0012d8001700513400130d000f0053cd0017b8000900503b0013d1001300542f0017f6001300557d0017f4001b0052d70013bb001300556f001826001400586900235e00050054cf001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7701 : Good s t7701 := shift hs t7701 37452114821120 0x7b800587b001000067a0057d7000a0006c50057fa00180005bd00583a001700063e00585e000a001d4b00349f00070022a700323f00120019f10031ac001d001ce00031a80003001d5a00319200120019e90031cd0009001a450031ba0012001a010031a600180013210031a5000d00136a0031db00190013bf0031f90002001e75003290001e001b240031f4000f00129c00320200160012fa0032040010001ea40032a9000300196d00321e000d001a4c00324800180015c700333300080013120032ea000d00163e0033b6001d0055cc0016ab000600512f00127c00030051010012fc000600515c0012d8001200513400130d00170053c6001a5b00090050240015e2001b0053e8001a89000200503b0013d1000200542f0017f6000b00557d0017f400010052d70013bb000300556f001826000b00586900235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7702 : Good s t7702 := shift hs t7702 37452114822144 0x6c50074e50003001b240057d7000e00196d00583a0019001a4c00585e00130055700031a5001a00527e003202001a0052fd003204001500557d003333001a0052d70032ea000100556f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7703 : Good s t7703 := shift hs t7703 37452114821120 0x14c0074e5000200062f0057e4001c00067a0057d700040006c50057fa001b0005bd00583a001600063e00585e000d001d4b00349f00150022a700323f000a0019f10031ac000a001d5a0031920015001a010031a6001800136a0031db00050013bf0031f90002001e750032900013001b240031f4000900129c00320200180012fa0032040011001ea40032a9001400196d00321e0002001a4c003248000c0015c700333300060013120032ea000b00163e0033b6000b0055cc0016ab00070055700016fc00180053c6001a5b001b0050240015e200130053e8001a89001400527e00139a00180052fd00139700110053cd0017b8000e00503b0013d1000b00542f0017f6000b00557d0017f4001c0052d70013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7704 : Good s t7704 := shift hs t7704 37452114853888 0x67a0074e50003001e750057d7000e00129c00583a00190012fa00585e00130052350031a5001a005575003202001a00552a00320400150053cd003333001a00503b0032ea000100542f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7705 : Good s t7705 := shift hs t7705 37452115869696 0x62f0074e50003001a010057d7000e00136a00583a00190013bf00585e00130054470031a5001a00512f003202001a00510100320400150053c6003333001a0050240032ea00010053e80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7706 : Good s t7706 := shift hs t7706 37452148375552 0x7b80074e50003001ce00057d7000e0019e900583a0019001a4500585e0013005a1f0031a5001a005a50003202001a005a3b0032040015005c59003333001a00598c0032ea0001005c520033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7707 : Good s t7707 := shift hs t7707 37453188562944 0x7840074e5000300204f0057d7000e00199800583a0019001c9c00585e00130059d40031a5001a005a08003202001a005a0c0032040015005c1e003333001a0059510032ea0001005c140033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7708 : Good s t7708 := shift hs t7708 37486474559488 0xa4d0074e500030027d20057d7000e0022a700583a001900259600585e0013005f290031a5001a005f24003202001a005f5400320400150060a7003333001a005f5c0032ea00010061060033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7709 : Good s t7709 := shift hs t7709 38482906972162 0x7100074e5000300138d0057d7000e0012e500583a001900178500585e00130052640031a5001a0051c7003202001a00573c00320400150056bf003333001a0056a00032ea0001005c4d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7710 : Good s t7710 := shift hs t7710 38482906972192 0x1b60074e500080005760057d700050005e80057fa001c00076000583a000900062c00585e001200149a00323f00150014fd003192000a001389003290000f00109c0031f40018001262003202000d000ffa003204001a0015a70032a9000700142800321e00050010ff003248000200169000333300160013590032ea000d0012e50033b6000d0054510016ab001800511b0012d80017004c6300130d000f0056490017b800090051c20013d100130051c70017f600130057000017f4001b00525c0013bb00130052610018260014005b0100235e00050056e8001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7711 : Good s t7711 := shift hs t7711 38482906973185 0x5b70074e500030010950057d7000e0010ff00583a00190013fb00585e00130054ea0031a5001a004d8b003202001a0052e5003204001500525c003333001a0052610032ea000100577e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
