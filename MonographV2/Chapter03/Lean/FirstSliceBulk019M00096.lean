module
public import FirstSliceBulk019M00095
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
noncomputable def rawCell11966 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5584)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10339 : ℕ := Short.expand stream stride rawCell11966
noncomputable def rawCell11967 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6456)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10340 : ℕ := Short.expand stream stride rawCell11967
noncomputable def rawCell11968 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5585)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10341 : ℕ := Short.expand stream stride rawCell11968
noncomputable def rawCell11969 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4362)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10342 : ℕ := Short.expand stream stride rawCell11969
noncomputable def rawCell11970 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6457)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10343 : ℕ := Short.expand stream stride rawCell11970
noncomputable def rawCell11971 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6458)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10344 : ℕ := Short.expand stream stride rawCell11971
noncomputable def rawCell11972 : ℕ := by
  run_tac
    let w := short (thin 10 0x25d401c9914e89a2b32f454c46f0d41955a830aaa24786a0bea0897e01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10345 : ℕ := Short.expand stream stride rawCell11972
noncomputable def rawCell11973 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5587)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10346 : ℕ := Short.expand stream stride rawCell11973
noncomputable def rawCell11974 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5588)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10347 : ℕ := Short.expand stream stride rawCell11974
noncomputable def rawCell11975 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4363)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10348 : ℕ := Short.expand stream stride rawCell11975
noncomputable def rawCell11976 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4414)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10349 : ℕ := Short.expand stream stride rawCell11976
noncomputable def rawCell11977 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4364)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10350 : ℕ := Short.expand stream stride rawCell11977
noncomputable def rawCell11978 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4365)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10351 : ℕ := Short.expand stream stride rawCell11978
noncomputable def rawCell11979 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4367)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10352 : ℕ := Short.expand stream stride rawCell11979
noncomputable def rawCell11980 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4415)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10353 : ℕ := Short.expand stream stride rawCell11980
noncomputable def rawCell11981 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4368)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10354 : ℕ := Short.expand stream stride rawCell11981
noncomputable def rawCell11982 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4369)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10355 : ℕ := Short.expand stream stride rawCell11982
noncomputable def rawCell11983 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4370)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10356 : ℕ := Short.expand stream stride rawCell11983
noncomputable def rawCell11984 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4371)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10357 : ℕ := Short.expand stream stride rawCell11984
noncomputable def rawCell11985 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4372)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10358 : ℕ := Short.expand stream stride rawCell11985
noncomputable def rawCell11986 : ℕ := by
  run_tac
    let w := short (thin 10 0x134b5198e6ae2f9d7263bace9cb0d0042baaafc2a6e0aeaaff009a52a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10359 : ℕ := Short.expand stream stride rawCell11986
noncomputable def rawCell11987 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6460)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10360 : ℕ := Short.expand stream stride rawCell11987
noncomputable def rawCell11988 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6461)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10361 : ℕ := Short.expand stream stride rawCell11988
noncomputable def rawCell11989 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6462)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10362 : ℕ := Short.expand stream stride rawCell11989
noncomputable def rawCell11990 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6463)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10363 : ℕ := Short.expand stream stride rawCell11990
noncomputable def rawCell11991 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6464)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10364 : ℕ := Short.expand stream stride rawCell11991
noncomputable def rawCell11992 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6465)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10365 : ℕ := Short.expand stream stride rawCell11992
noncomputable def rawCell11993 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6466)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10366 : ℕ := Short.expand stream stride rawCell11993
noncomputable def rawCell11994 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6467)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10367 : ℕ := Short.expand stream stride rawCell11994
noncomputable def rawCell11995 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6468)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10368 : ℕ := Short.expand stream stride rawCell11995
noncomputable def rawCell11996 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6469)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10369 : ℕ := Short.expand stream stride rawCell11996
noncomputable def rawCell11997 : ℕ := by
  run_tac
    let w := short (thin 10 0xa60018b7cae3659726692ce6085d4ea0ba9af16a72b568d5ea09ab541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10370 : ℕ := Short.expand stream stride rawCell11997
noncomputable def rawCell11998 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 7782)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10371 : ℕ := Short.expand stream stride rawCell11998
noncomputable def rawCell11999 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 7783)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10372 : ℕ := Short.expand stream stride rawCell11999
noncomputable def rawCell12000 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5591)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10373 : ℕ := Short.expand stream stride rawCell12000
noncomputable def rawCell12001 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 7784)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10374 : ℕ := Short.expand stream stride rawCell12001
noncomputable def rawCell12002 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 7785)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10375 : ℕ := Short.expand stream stride rawCell12002
noncomputable def rawCell12003 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5594)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10376 : ℕ := Short.expand stream stride rawCell12003
noncomputable def rawCell12004 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 7786)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10377 : ℕ := Short.expand stream stride rawCell12004
noncomputable def rawCell12005 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5596)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10378 : ℕ := Short.expand stream stride rawCell12005
noncomputable def rawCell12006 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 7787)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10379 : ℕ := Short.expand stream stride rawCell12006
noncomputable def rawCell12007 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5598)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10380 : ℕ := Short.expand stream stride rawCell12007
noncomputable def rawCell12008 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 7788)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10381 : ℕ := Short.expand stream stride rawCell12008
noncomputable def rawCell12009 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5600)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10382 : ℕ := Short.expand stream stride rawCell12009
noncomputable def rawCell12010 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10383 : ℕ := Short.expand stream stride rawCell12010
noncomputable def rawCell12011 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 7789)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10384 : ℕ := Short.expand stream stride rawCell12011
noncomputable def rawCell12012 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 7790)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10385 : ℕ := Short.expand stream stride rawCell12012
noncomputable def rawCell12013 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 7791)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10386 : ℕ := Short.expand stream stride rawCell12013
noncomputable def rawCell12014 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 7792)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10387 : ℕ := Short.expand stream stride rawCell12014
noncomputable def rawCell12015 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5606)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10388 : ℕ := Short.expand stream stride rawCell12015
noncomputable def rawCell12016 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5607)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10389 : ℕ := Short.expand stream stride rawCell12016
noncomputable def rawCell12017 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5608)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10390 : ℕ := Short.expand stream stride rawCell12017
noncomputable def rawCell12018 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5609)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10391 : ℕ := Short.expand stream stride rawCell12018
noncomputable def rawCell12019 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5610)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10392 : ℕ := Short.expand stream stride rawCell12019
noncomputable def rawCell12020 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5611)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10393 : ℕ := Short.expand stream stride rawCell12020
noncomputable def rawCell12021 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5612)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10394 : ℕ := Short.expand stream stride rawCell12021
noncomputable def rawCell12022 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5613)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10395 : ℕ := Short.expand stream stride rawCell12022
noncomputable def rawCell12023 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5614)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10396 : ℕ := Short.expand stream stride rawCell12023
noncomputable def rawCell12024 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5619)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10397 : ℕ := Short.expand stream stride rawCell12024
noncomputable def rawCell12025 : ℕ := by
  run_tac
    let w := short (thin 10 0xf3801af04ae63d9732272ce74c5d4fb8ba373aaa729568dcaa0bf4541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10398 : ℕ := Short.expand stream stride rawCell12025
noncomputable def rawCell12026 : ℕ := by
  run_tac
    let w := short (thin 10 0xb5c019c1cae64d972c7b2cd4505d5058ba9f716a771568e52a09b9541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10399 : ℕ := Short.expand stream stride rawCell12026
noncomputable def rawCell12027 : ℕ := by
  run_tac
    let w := short (thin 10 0xf3401af44ae93b972c9b2ce7745d1b755aa0b16af8b568ee2a09ca541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10400 : ℕ := Short.expand stream stride rawCell12027
noncomputable def rawCell12028 : ℕ := by
  run_tac
    let w := short (thin 28 0x3f010532014ac00e1e68092d7024f6f2d4afca52d84af332970bd12b4e0e5d3c1ca763e94a77928a4ee5b326cad63d95b43c2e27745ba8a0af36ea934162ce7dc599c355ba2216740e2d1f16a29dc541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10401 : ℕ := Short.expand stream stride rawCell12028
noncomputable def rawCell12029 : ℕ := by
  run_tac
    let w := short (thin 40 0x643020532028ac00c1e68172d70154b729dede5916295d28828657e5498b4a494e95234797066d2b57b65c9d1ca25b097c6652bd7a25b1c1cb0783946c7d2b4ef25c49dca864d95ac7b2f6878534de0a353d14d3ba2c94505b994549a1017738428a82c514fb8ab386a8344428e81c55be2d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10402 : ℕ := Short.expand stream stride rawCell12029
noncomputable def rawCell12030 : ℕ := by
  run_tac
    let w := short (thin 10 0xaf4019a8cae3bc972bfd2ce9e45d2ad8ba9fe16b4442ea81c509ad541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10403 : ℕ := Short.expand stream stride rawCell12030
noncomputable def rawCell12031 : ℕ := by
  run_tac
    let w := short (thin 10 0xac0019994ae63e9727792ce88c5d4fc0ba55b16a70d56a88850d038a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10404 : ℕ := Short.expand stream stride rawCell12031
noncomputable def rawCell12032 : ℕ := by
  run_tac
    let w := short (thin 28 0x2f01056e014f400e1580092bd024aad2d5784a50a514f1862b06652b4d465d2ab94778394afb72898fa5b1de4ad5fe95b2b42e288c5bd3c8af9f8152ab62ce7f859a0bd5b062aa681d550e1aa2d110a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10405 : ℕ := Short.expand stream stride rawCell12032
noncomputable def rawCell12033 : ℕ := by
  run_tac
    let w := short (thin 40 0x60b02056e028f400c1580172bd014ebf29d55a5910915d2a9286bc2548afca4989952330970b2f2b4cda5c9ac4a214a2bc30c53ccca5b1a8cb0557286f072b5f6e5c31f4a83bc95abfd2f6568532948a34f514d4462ca9e45bcee8a95141773a628956c514ff0ab417a820c550d03aa59c3541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10406 : ℕ := Short.expand stream stride rawCell12033
noncomputable def rawCell12034 : ℕ := by
  run_tac
    let w := short (thin 10 0xf40018c314e783972fb72cd01aad03f55a09baaa82f56818aa0a07541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10407 : ℕ := Short.expand stream stride rawCell12034
noncomputable def rawCell12035 : ℕ := by
  run_tac
    let w := short (thin 35 0x5e008a800e15b8043d0036560058af406bafcb5556954424529784aa9984b833694a6b1288528a98c31493329706a32c555caa3c1ca27db958c7d298ef255aff4ab95a14e80d5627745da8a0b39d31680fd56026ea8cfc0ae55b1573fc2ad05eae031541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10408 : ℕ := Short.expand stream stride rawCell12035
noncomputable def rawCell12036 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 7841)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10409 : ℕ := Short.expand stream stride rawCell12036
noncomputable def rawCell12037 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5631)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10410 : ℕ := Short.expand stream stride rawCell12037
noncomputable def rawCell12038 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5632)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10411 : ℕ := Short.expand stream stride rawCell12038
noncomputable def rawCell12039 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5633)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10412 : ℕ := Short.expand stream stride rawCell12039
noncomputable def rawCell12040 : ℕ := by
  run_tac
    let w := short (thin 10 0xa6401ad84ae5e89727072cd4a45d1c055a9eb16a6dd56a82c50cfb8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10413 : ℕ := Short.expand stream stride rawCell12040
noncomputable def rawCell12041 : ℕ := by
  run_tac
    let w := short (thin 28 0x340107c2014adc0e14c8092a3024a0d2d4aa4a52b694f14a2b0b612b582a5d0c314733294a6a32897a25b1c1cad5e095a68d5614a45ba7a8af380a933d62ccd76a9cfc0bb55b1673fc2d0dbaa2d058a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10414 : ℕ := Short.expand stream stride rawCell12041
noncomputable def rawCell12042 : ℕ := by
  run_tac
    let w := short (thin 40 0x6560207c2028adc0c14c8172a3014d0b29d41a5914c95d66f286552548a20a49259527999706612b4d1e5c9c0ca256d2bc29453d6c25b3054b01862866652b4d465c2f44a838395abc12f4d1aa35398a3a3514ca522c93d45bcde0a953d17733e28a7ac511aed4b9f8142ab628e7f8559b7541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10415 : ℕ := Short.expand stream stride rawCell12042
noncomputable def rawCell12043 : ℕ := by
  run_tac
    let w := short (thin 10 0xadc018a514e3329726a32cea7c5d00755a04faab3f02e956c50cff0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10416 : ℕ := Short.expand stream stride rawCell12043
noncomputable def rawCell12044 : ℕ := by
  run_tac
    let w := short (thin 35 0x68008ab80e1f08042b7036532058a8c06b42cb5506954532528aa4aabcccb834794a7032895b4a98a51495b0970c152c4618aa1994a2351958bd1298e0e55af04ab346a8f53e2e26f05da9e8b399f16801d56013ea89c054e9eb1566bb52e7e05e2ad8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10417 : ℕ := Short.expand stream stride rawCell12044
noncomputable def rawCell12045 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 7847)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10418 : ℕ := Short.expand stream stride rawCell12045
noncomputable def rawCell12046 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5641)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10419 : ℕ := Short.expand stream stride rawCell12046
noncomputable def rawCell12047 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5642)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10420 : ℕ := Short.expand stream stride rawCell12047
noncomputable def rawCell12048 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5643)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10421 : ℕ := Short.expand stream stride rawCell12048
noncomputable def rawCell12049 : ℕ := by
  run_tac
    let w := short (thin 10 0xf8401ab694e5b0972c152cc0e2ad22bd5a460aaa70156a7ac509aed41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10422 : ℕ := Short.expand stream stride rawCell12049
noncomputable def rawCell12050 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 7850)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10423 : ℕ := Short.expand stream stride rawCell12050
noncomputable def rawCell12051 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 7852)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10424 : ℕ := Short.expand stream stride rawCell12051
noncomputable def rawCell12052 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 8043)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10425 : ℕ := Short.expand stream stride rawCell12052
noncomputable def rawCell12053 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5647)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10426 : ℕ := Short.expand stream stride rawCell12053
noncomputable def rawCell12054 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5648)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10427 : ℕ := Short.expand stream stride rawCell12054
noncomputable def rawCell12055 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5649)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10428 : ℕ := Short.expand stream stride rawCell12055
noncomputable def rawCell12056 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5650)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10429 : ℕ := Short.expand stream stride rawCell12056
noncomputable def rawCell12057 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5651)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10430 : ℕ := Short.expand stream stride rawCell12057
noncomputable def rawCell12058 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5652)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10431 : ℕ := Short.expand stream stride rawCell12058
noncomputable def rawCell12059 : ℕ := by
  run_tac
    let w := short (thin 10 0xb58019c0cae3a3972be52ce9585d29e8ba99f16b4202ea70850987d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10432 : ℕ := Short.expand stream stride rawCell12059
noncomputable def rawCell12060 : ℕ := by
  run_tac
    let w := short (thin 10 0xb3c019a3cae5ed9727472ce8145d4de0ba53d16a65156a84050ce10a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10433 : ℕ := Short.expand stream stride rawCell12060
noncomputable def rawCell12061 : ℕ := by
  run_tac
    let w := short (thin 28 0x3c01055c014a800e1678092d6024a992d4848a53cccaf33097068f2b4e065d2cbca733694a6b12897b65b1d1cad5f295a68f5628145bd2b0af9bc152a7a2ce67c59cee8bb5141673a62d0ca2a2d080a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10434 : ℕ := Short.expand stream stride rawCell12061
noncomputable def rawCell12062 : ℕ := by
  run_tac
    let w := short (thin 40 0x67402055c028a800c1678172d6014f8f29d5325933195d299286424548b14a497b1525bd970b6d2b5f8e5cc0aca279997c6612bcd1e5b1c0cb059794666d2b4d625c2f6ca83a395abe52f4d1ea350f0a3a0c14d40a2ca9585b9c5549019ab67ad5094f4514cf8ab9dd142a2828e74c55994541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10435 : ℕ := Short.expand stream stride rawCell12062
noncomputable def rawCell12063 : ℕ := by
  run_tac
    let w := short (thin 10 0xa80019984ae3369726b12ccbd6ad2948ba4f516b3ba2e945050ce98a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10436 : ℕ := Short.expand stream stride rawCell12063
noncomputable def rawCell12064 : ℕ := by
  run_tac
    let w := short (thin 35 0x78008f9c0e1570042a003659e058b5806be3cb554c954cc6528848aaadecb87e394b02b289e66599984a93479707032c565e5a19b4a2358958bdb298e8e55af94ab347a8e5eb560e2aad80cd533d6aa8a522e13d458cde0ae53d15733e2ae7745e28a0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10437 : ℕ := Short.expand stream stride rawCell12064
noncomputable def rawCell12065 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5658)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10438 : ℕ := Short.expand stream stride rawCell12065
noncomputable def rawCell12066 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5659)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10439 : ℕ := Short.expand stream stride rawCell12066
noncomputable def rawCell12067 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5660)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10440 : ℕ := Short.expand stream stride rawCell12067
noncomputable def rawCell12068 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5661)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10441 : ℕ := Short.expand stream stride rawCell12068
noncomputable def rawCell12069 : ℕ := by
  run_tac
    let w := short (thin 10 0xab801bcccae3479727032ce5685d5398baa3516b3782e94f450ccf8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10442 : ℕ := Short.expand stream stride rawCell12069
noncomputable def rawCell12070 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5663)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10443 : ℕ := Short.expand stream stride rawCell12070
noncomputable def rawCell12071 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5664)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10444 : ℕ := Short.expand stream stride rawCell12071
noncomputable def rawCell12072 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5665)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10445 : ℕ := Short.expand stream stride rawCell12072
noncomputable def rawCell12073 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5666)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10446 : ℕ := Short.expand stream stride rawCell12073
noncomputable def rawCell12074 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3054)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10447 : ℕ := Short.expand stream stride rawCell12074
noncomputable def rawCell12075 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5667)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10448 : ℕ := Short.expand stream stride rawCell12075
noncomputable def rawCell12076 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5668)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10449 : ℕ := Short.expand stream stride rawCell12076
noncomputable def rawCell12077 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5669)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10450 : ℕ := Short.expand stream stride rawCell12077
noncomputable def rawCell12078 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5670)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10451 : ℕ := Short.expand stream stride rawCell12078
noncomputable def rawCell12079 : ℕ := by
  run_tac
    let w := short (thin 10 0xf9c01adecae7e397302b2cceb2ad50f0baa0c16a715568066a09eb541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10452 : ℕ := Short.expand stream stride rawCell12079
noncomputable def rawCell12080 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5672)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10453 : ℕ := Short.expand stream stride rawCell12080
noncomputable def rawCell12081 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5674)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10454 : ℕ := Short.expand stream stride rawCell12081
noncomputable def rawCell12082 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5675)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10455 : ℕ := Short.expand stream stride rawCell12082
noncomputable def rawCell12083 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5676)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10456 : ℕ := Short.expand stream stride rawCell12083
noncomputable def rawCell12084 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3065)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10457 : ℕ := Short.expand stream stride rawCell12084
noncomputable def rawCell12085 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3066)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10458 : ℕ := Short.expand stream stride rawCell12085
noncomputable def rawCell12086 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5677)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10459 : ℕ := Short.expand stream stride rawCell12086
noncomputable def rawCell12087 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5678)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10460 : ℕ := Short.expand stream stride rawCell12087
noncomputable def rawCell12088 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5679)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10461 : ℕ := Short.expand stream stride rawCell12088
noncomputable def rawCell12089 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5680)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10462 : ℕ := Short.expand stream stride rawCell12089
noncomputable def rawCell12090 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5681)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10463 : ℕ := Short.expand stream stride rawCell12090
noncomputable def rawCell12091 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5682)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10464 : ℕ := Short.expand stream stride rawCell12091
noncomputable def rawCell12092 : ℕ := by
  run_tac
    let w := short (thin 10 0x19680192594e29d2b2c1e54c726ad0e9d5a5acaaab15569696a0c93541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10465 : ℕ := Short.expand stream stride rawCell12092
noncomputable def rawCell12093 : ℕ := by
  run_tac
    let w := short (thin 10 0x190c0194414e62d2b253a54c66ead2e2d5a1d3aab1cb56962aa0ad2d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10466 : ℕ := Short.expand stream stride rawCell12093
noncomputable def rawCell12094 : ℕ := by
  run_tac
    let w := short (thin 28 0x165010cac01582c0e32180965a024e48555bd50533794f2a92b051053492cad2f09472bf28a6265098b4ab14e94d60f29af0756066eab8e4d4f5c5a923a754d6b2a9ae6d5b1d7aa6b85552396a2ac5541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10467 : ℕ := Short.expand stream stride rawCell12094
noncomputable def rawCell12095 : ℕ := by
  run_tac
    let w := short (thin 40 0x30960cac02982c0c32181765a01556a51dc90a940b21d838406dea849cfd04c13a122992b0424534b14ac97b14266f2bc55253ca20ab1259505e128657e534c4cac31694829d29ac1e575e0ea30d1543192a8c337548726abaa9d491abab6aef50874ea12d654b5cda823af50d70aa5c72d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10468 : ℕ := Short.expand stream stride rawCell12095
noncomputable def rawCell12096 : ℕ := by
  run_tac
    let w := short (thin 10 0x182c0195494e2bf2b262654d546ad0f755a1efaaab9b56875ea0ae1541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10469 : ℕ := Short.expand stream stride rawCell12096
noncomputable def rawCell12097 : ℕ := by
  run_tac
    let w := short (thin 35 0x2ca0099d00e32b00460b036c8605996806d5a95572429502c829bd50a94c9582c528a5ec5099bca99549492882b0496545784aa15f942313298c5a518a74a5b0794b783a8eaa356154ead8d5d53577aa83dd5607bea8ae2d4e1d3a96b5952d736ae0ebd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10470 : ℕ := Short.expand stream stride rawCell12097
noncomputable def rawCell12098 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 5689)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10471 : ℕ := Short.expand stream stride rawCell12098
noncomputable def rawCell12099 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4373)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10472 : ℕ := Short.expand stream stride rawCell12099
noncomputable def rawCell12100 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4374)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10473 : ℕ := Short.expand stream stride rawCell12100
noncomputable def rawCell12101 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6470)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10474 : ℕ := Short.expand stream stride rawCell12101
noncomputable def rawCell12102 : ℕ := by
  run_tac
    let w := short (thin 10 0x195801b3794e2882b249654c612ad2bb55a5caaaab8b56874ea0ad6541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10475 : ℕ := Short.expand stream stride rawCell12102
noncomputable def rawCell12103 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4376)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10476 : ℕ := Short.expand stream stride rawCell12103
noncomputable def rawCell12104 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4377)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10477 : ℕ := Short.expand stream stride rawCell12104
noncomputable def rawCell12105 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4378)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10478 : ℕ := Short.expand stream stride rawCell12105
noncomputable def rawCell12106 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4379)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10479 : ℕ := Short.expand stream stride rawCell12106
noncomputable def rawCell12107 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6471)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10480 : ℕ := Short.expand stream stride rawCell12107
noncomputable def rawCell12108 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4380)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10481 : ℕ := Short.expand stream stride rawCell12108
noncomputable def rawCell12109 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4381)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t10482 : ℕ := Short.expand stream stride rawCell12109
private noncomputable def wireM96R24S0 : ℕ × ℕ := ⟨(t4762 + ((t4763 + ((t4765 + ((t4766 + ((t4769 + ((t4772 + ((t4774 + ((t4776 + ((t4778 + ((t4779 + ((t4784 + ((t4785 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t10339 + ((t10341 + ((t10346 + ((t10347 + ((t10373 + ((t10376 + ((t10378 + ((t10380 + ((t10382 + ((t10383 + ((t10388 + ((t10389 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM96R24S0 : Bundle.Follows s 1099511627776 wireM96R24S0.1 wireM96R24S0.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM96R24S1 : ℕ × ℕ := ⟨(t4786 + ((t4787 + ((t4788 + ((t4789 + ((t4790 + ((t4791 + ((t4792 + ((t4795 + ((t4807 + ((t4808 + ((t4809 + ((t4817 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t10390 + ((t10391 + ((t10392 + ((t10393 + ((t10394 + ((t10395 + ((t10396 + ((t10397 + ((t10410 + ((t10411 + ((t10412 + ((t10419 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM96R24S1 : Bundle.Follows s 1099511627776 wireM96R24S1.1 wireM96R24S1.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM96R24S2 : ℕ × ℕ := ⟨(t4818 + ((t4819 + ((t4823 + ((t4824 + ((t4825 + ((t4826 + ((t4827 + ((t4828 + ((t4834 + ((t4835 + ((t4836 + ((t4837 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t10420 + ((t10421 + ((t10426 + ((t10427 + ((t10428 + ((t10429 + ((t10430 + ((t10431 + ((t10438 + ((t10439 + ((t10440 + ((t10441 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM96R24S2 : Bundle.Follows s 1099511627776 wireM96R24S2.1 wireM96R24S2.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM96R24S3 : ℕ × ℕ := ⟨(t4839 + ((t4840 + ((t4841 + ((t4842 + ((t4843 + ((t4844 + ((t4845 + ((t4846 + ((t4848 + ((t4850 + ((t4851 + ((t4852 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t10443 + ((t10444 + ((t10445 + ((t10446 + ((t10448 + ((t10449 + ((t10450 + ((t10451 + ((t10453 + ((t10454 + ((t10455 + ((t10456 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM96R24S3 : Bundle.Follows s 1099511627776 wireM96R24S3.1 wireM96R24S3.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM96R24S4 : ℕ × ℕ := ⟨(t4853 + ((t4854 + ((t4855 + ((t4856 + ((t4857 + ((t4858 + ((t4865 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t10459 + ((t10460 + ((t10461 + ((t10462 + ((t10463 + ((t10464 + ((t10471 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM96R24S4 : Bundle.Follows s 1099511627776 wireM96R24S4.1 wireM96R24S4.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM96R28S0 : ℕ × ℕ := ⟨(t5374 + ((t3907 + ((t5375 + ((t5376 + ((t3908 + ((t3956 + ((t3909 + ((t3910 + ((t3912 + ((t3957 + ((t3913 + ((t3914 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t10340 + ((t10342 + ((t10343 + ((t10344 + ((t10348 + ((t10349 + ((t10350 + ((t10351 + ((t10352 + ((t10353 + ((t10354 + ((t10355 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM96R28S0 : Bundle.Follows s 35184372088832 wireM96R28S0.1 wireM96R28S0.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM96R28S1 : ℕ × ℕ := ⟨(t3915 + ((t3916 + ((t3917 + ((t5378 + ((t5379 + ((t5380 + ((t5381 + ((t5382 + ((t5383 + ((t5384 + ((t5385 + ((t5386 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t10356 + ((t10357 + ((t10358 + ((t10360 + ((t10361 + ((t10362 + ((t10363 + ((t10364 + ((t10365 + ((t10366 + ((t10367 + ((t10368 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM96R28S1 : Bundle.Follows s 35184372088832 wireM96R28S1.1 wireM96R28S1.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM96R28S2 : ℕ × ℕ := ⟨(t5387 + ((t2749 + ((t2760 + ((t2761 + ((t3918 + ((t3919 + ((t5388 + ((t3921 + ((t3922 + ((t3923 + ((t3924 + ((t5389 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t10369 + ((t10447 + ((t10457 + ((t10458 + ((t10472 + ((t10473 + ((t10474 + ((t10476 + ((t10477 + ((t10478 + ((t10479 + ((t10480 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM96R28S2 : Bundle.Follows s 35184372088832 wireM96R28S2.1 wireM96R28S2.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM96R28S3 : ℕ × ℕ := ⟨(t3925 + ((t3926 + (0 <<< 5)) <<< 5)), (t10481 + ((t10482 + (0 <<< 5)) <<< 5))⟩

private theorem wiredM96R28S3 : Bundle.Follows s 35184372088832 wireM96R28S3.1 wireM96R28S3.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM96R18S0 : ℕ × ℕ := ⟨(t6238 + ((t6239 + ((t6240 + ((t6241 + ((t6242 + ((t6243 + ((t6244 + ((t6245 + ((t6246 + ((t6247 + ((t6248 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t10371 + ((t10372 + ((t10374 + ((t10375 + ((t10377 + ((t10379 + ((t10381 + ((t10384 + ((t10385 + ((t10386 + ((t10387 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM96R18S0 : Bundle.Follows s 1073741824 wireM96R18S0.1 wireM96R18S0.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM96R15S0 : ℕ × ℕ := ⟨(t6297 + ((t6303 + ((t6306 + ((t6308 + ((t6495 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t10409 + ((t10418 + ((t10423 + ((t10424 + ((t10425 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM96R15S0 : Bundle.Follows s 33554432 wireM96R15S0.1 wireM96R15S0.2 :=
  Bundle.follow readyGate15 (by decide +kernel) (by decide +kernel)

lemma q10339 : Good s t10339 := Bundle.recover ready fiveMask_ok wiredM96R24S0 0 (by decide) t10339 q4762 (by decide +kernel) (by decide +kernel)
lemma q10340 : Good s t10340 := Bundle.recover ready fiveMask_ok wiredM96R28S0 0 (by decide) t10340 q5374 (by decide +kernel) (by decide +kernel)
noncomputable def cells186 : List ℕ := [rawCell11904, rawCell11905, rawCell11906, rawCell11907, rawCell11908, rawCell11909, rawCell11910, rawCell11911, rawCell11912, rawCell11913, rawCell11914, rawCell11915, rawCell11916, rawCell11917, rawCell11918, rawCell11919, rawCell11920, rawCell11921, rawCell11922, rawCell11923, rawCell11924, rawCell11925, rawCell11926, rawCell11927, rawCell11928, rawCell11929, rawCell11930, rawCell11931, rawCell11932, rawCell11933, rawCell11934, rawCell11935, rawCell11936, rawCell11937, rawCell11938, rawCell11939, rawCell11940, rawCell11941, rawCell11942, rawCell11943, rawCell11944, rawCell11945, rawCell11946, rawCell11947, rawCell11948, rawCell11949, rawCell11950, rawCell11951, rawCell11952, rawCell11953, rawCell11954, rawCell11955, rawCell11956, rawCell11957, rawCell11958, rawCell11959, rawCell11960, rawCell11961, rawCell11962, rawCell11963, rawCell11964, rawCell11965, rawCell11966, rawCell11967]
noncomputable def group186 : Short.Bucket s stream stride := ⟨cells186,by decide +kernel,directPush (x:=rawCell11904) (by decide +kernel) q10277 (directPush (x:=rawCell11905) (by decide +kernel) q10278 (directPush (x:=rawCell11906) (by decide +kernel) q10279 (directPush (x:=rawCell11907) (by decide +kernel) q10280 (directPush (x:=rawCell11908) (by decide +kernel) q10281 (directPush (x:=rawCell11909) (by decide +kernel) q10282 (directPush (x:=rawCell11910) (by decide +kernel) q10283 (directPush (x:=rawCell11911) (by decide +kernel) q10284 (directPush (x:=rawCell11912) (by decide +kernel) q10285 (directPush (x:=rawCell11913) (by decide +kernel) q10286 (directPush (x:=rawCell11914) (by decide +kernel) q10287 (directPush (x:=rawCell11915) (by decide +kernel) q10288 (directPush (x:=rawCell11916) (by decide +kernel) q10289 (directPush (x:=rawCell11917) (by decide +kernel) q10290 (directPush (x:=rawCell11918) (by decide +kernel) q10291 (directPush (x:=rawCell11919) (by decide +kernel) q10292 (directPush (x:=rawCell11920) (by decide +kernel) q10293 (directPush (x:=rawCell11921) (by decide +kernel) q10294 (directPush (x:=rawCell11922) (by decide +kernel) q10295 (directPush (x:=rawCell11923) (by decide +kernel) q10296 (directPush (x:=rawCell11924) (by decide +kernel) q10297 (directPush (x:=rawCell11925) (by decide +kernel) q10298 (directPush (x:=rawCell11926) (by decide +kernel) q10299 (directPush (x:=rawCell11927) (by decide +kernel) q10300 (directPush (x:=rawCell11928) (by decide +kernel) q10301 (directPush (x:=rawCell11929) (by decide +kernel) q10302 (directPush (x:=rawCell11930) (by decide +kernel) q10303 (directPush (x:=rawCell11931) (by decide +kernel) q10304 (directPush (x:=rawCell11932) (by decide +kernel) q10305 (directPush (x:=rawCell11933) (by decide +kernel) q10306 (directPush (x:=rawCell11934) (by decide +kernel) q10307 (directPush (x:=rawCell11935) (by decide +kernel) q10308 (directPush (x:=rawCell11936) (by decide +kernel) q10309 (directPush (x:=rawCell11937) (by decide +kernel) q10310 (directPush (x:=rawCell11938) (by decide +kernel) q10311 (directPush (x:=rawCell11939) (by decide +kernel) q10312 (directPush (x:=rawCell11940) (by decide +kernel) q10313 (directPush (x:=rawCell11941) (by decide +kernel) q10314 (directPush (x:=rawCell11942) (by decide +kernel) q10315 (directPush (x:=rawCell11943) (by decide +kernel) q10316 (directPush (x:=rawCell11944) (by decide +kernel) q10317 (directPush (x:=rawCell11945) (by decide +kernel) q10318 (directPush (x:=rawCell11946) (by decide +kernel) q10319 (directPush (x:=rawCell11947) (by decide +kernel) q10320 (directPush (x:=rawCell11948) (by decide +kernel) q10321 (directPush (x:=rawCell11949) (by decide +kernel) q10322 (directPush (x:=rawCell11950) (by decide +kernel) q10323 (directPush (x:=rawCell11951) (by decide +kernel) q10324 (directPush (x:=rawCell11952) (by decide +kernel) q10325 (directPush (x:=rawCell11953) (by decide +kernel) q10326 (directPush (x:=rawCell11954) (by decide +kernel) q10327 (directPush (x:=rawCell11955) (by decide +kernel) q10328 (directPush (x:=rawCell11956) (by decide +kernel) q10329 (directPush (x:=rawCell11957) (by decide +kernel) q10330 (directPush (x:=rawCell11958) (by decide +kernel) q10331 (directPush (x:=rawCell11959) (by decide +kernel) q10332 (directPush (x:=rawCell11960) (by decide +kernel) q10333 (directPush (x:=rawCell11961) (by decide +kernel) q10334 (directPush (x:=rawCell11962) (by decide +kernel) q10335 (directPush (x:=rawCell11963) (by decide +kernel) q10336 (directPush (x:=rawCell11964) (by decide +kernel) q10337 (directPush (x:=rawCell11965) (by decide +kernel) q10338 (directPush (x:=rawCell11966) (by decide +kernel) q10339 (directPush (x:=rawCell11967) (by decide +kernel) q10340 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q10341 : Good s t10341 := Bundle.recover ready fiveMask_ok wiredM96R24S0 5 (by decide) t10341 q4763 (by decide +kernel) (by decide +kernel)
lemma q10342 : Good s t10342 := Bundle.recover ready fiveMask_ok wiredM96R28S0 5 (by decide) t10342 q3907 (by decide +kernel) (by decide +kernel)
lemma q10343 : Good s t10343 := Bundle.recover ready fiveMask_ok wiredM96R28S0 10 (by decide) t10343 q5375 (by decide +kernel) (by decide +kernel)
lemma q10344 : Good s t10344 := Bundle.recover ready fiveMask_ok wiredM96R28S0 15 (by decide) t10344 q5376 (by decide +kernel) (by decide +kernel)
lemma q10345 : Good s t10345 := shift hs t10345 36283985428480 0x9750074e50003001ec90057d7000e001e3100583a0019001f1100585e00130062410031a5001a005e8d003202001a005e8b0032040015006249003333001a005e8a0032ea00010062550033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10346 : Good s t10346 := Bundle.recover ready fiveMask_ok wiredM96R24S0 10 (by decide) t10346 q4765 (by decide +kernel) (by decide +kernel)
lemma q10347 : Good s t10347 := Bundle.recover ready fiveMask_ok wiredM96R24S0 15 (by decide) t10347 q4766 (by decide +kernel) (by decide +kernel)
lemma q10348 : Good s t10348 := Bundle.recover ready fiveMask_ok wiredM96R28S0 20 (by decide) t10348 q3908 (by decide +kernel) (by decide +kernel)
lemma q10349 : Good s t10349 := Bundle.recover ready fiveMask_ok wiredM96R28S0 25 (by decide) t10349 q3956 (by decide +kernel) (by decide +kernel)
lemma q10350 : Good s t10350 := Bundle.recover ready fiveMask_ok wiredM96R28S0 30 (by decide) t10350 q3909 (by decide +kernel) (by decide +kernel)
lemma q10351 : Good s t10351 := Bundle.recover ready fiveMask_ok wiredM96R28S0 35 (by decide) t10351 q3910 (by decide +kernel) (by decide +kernel)
lemma q10352 : Good s t10352 := Bundle.recover ready fiveMask_ok wiredM96R28S0 40 (by decide) t10352 q3912 (by decide +kernel) (by decide +kernel)
lemma q10353 : Good s t10353 := Bundle.recover ready fiveMask_ok wiredM96R28S0 45 (by decide) t10353 q3957 (by decide +kernel) (by decide +kernel)
lemma q10354 : Good s t10354 := Bundle.recover ready fiveMask_ok wiredM96R28S0 50 (by decide) t10354 q3913 (by decide +kernel) (by decide +kernel)
lemma q10355 : Good s t10355 := Bundle.recover ready fiveMask_ok wiredM96R28S0 55 (by decide) t10355 q3914 (by decide +kernel) (by decide +kernel)
lemma q10356 : Good s t10356 := Bundle.recover ready fiveMask_ok wiredM96R28S1 0 (by decide) t10356 q3915 (by decide +kernel) (by decide +kernel)
lemma q10357 : Good s t10357 := Bundle.recover ready fiveMask_ok wiredM96R28S1 5 (by decide) t10357 q3916 (by decide +kernel) (by decide +kernel)
lemma q10358 : Good s t10358 := Bundle.recover ready fiveMask_ok wiredM96R28S1 10 (by decide) t10358 q3917 (by decide +kernel) (by decide +kernel)
lemma q10359 : Good s t10359 := shift hs t10359 36284017934336 0x30000074e50003002e4a0057d7000e002e2700583a0019002e4b00585e0013006b980031a5001a006bf9003202001a006bd50032040015006f61003333001a006be50032ea0001006f3b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10360 : Good s t10360 := Bundle.recover ready fiveMask_ok wiredM96R28S1 15 (by decide) t10360 q5378 (by decide +kernel) (by decide +kernel)
lemma q10361 : Good s t10361 := Bundle.recover ready fiveMask_ok wiredM96R28S1 20 (by decide) t10361 q5379 (by decide +kernel) (by decide +kernel)
lemma q10362 : Good s t10362 := Bundle.recover ready fiveMask_ok wiredM96R28S1 25 (by decide) t10362 q5380 (by decide +kernel) (by decide +kernel)
lemma q10363 : Good s t10363 := Bundle.recover ready fiveMask_ok wiredM96R28S1 30 (by decide) t10363 q5381 (by decide +kernel) (by decide +kernel)
lemma q10364 : Good s t10364 := Bundle.recover ready fiveMask_ok wiredM96R28S1 35 (by decide) t10364 q5382 (by decide +kernel) (by decide +kernel)
lemma q10365 : Good s t10365 := Bundle.recover ready fiveMask_ok wiredM96R28S1 40 (by decide) t10365 q5383 (by decide +kernel) (by decide +kernel)
lemma q10366 : Good s t10366 := Bundle.recover ready fiveMask_ok wiredM96R28S1 45 (by decide) t10366 q5384 (by decide +kernel) (by decide +kernel)
lemma q10367 : Good s t10367 := Bundle.recover ready fiveMask_ok wiredM96R28S1 50 (by decide) t10367 q5385 (by decide +kernel) (by decide +kernel)
lemma q10368 : Good s t10368 := Bundle.recover ready fiveMask_ok wiredM96R28S1 55 (by decide) t10368 q5386 (by decide +kernel) (by decide +kernel)
lemma q10369 : Good s t10369 := Bundle.recover ready fiveMask_ok wiredM96R28S2 0 (by decide) t10369 q5387 (by decide +kernel) (by decide +kernel)
lemma q10370 : Good s t10370 := shift hs t10370 36284957459489 0x2980074e50003000c3b0057d7000e000e3100583a0019000e0000585e00130055110031a5001a005563003202001a00553e00320400150059f0003333001a0059b20032ea00010059b10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10371 : Good s t10371 := Bundle.recover ready fiveMask_ok wiredM96R18S0 0 (by decide) t10371 q6238 (by decide +kernel) (by decide +kernel)
lemma q10372 : Good s t10372 := Bundle.recover ready fiveMask_ok wiredM96R18S0 5 (by decide) t10372 q6239 (by decide +kernel) (by decide +kernel)
lemma q10373 : Good s t10373 := Bundle.recover ready fiveMask_ok wiredM96R24S0 20 (by decide) t10373 q4769 (by decide +kernel) (by decide +kernel)
lemma q10374 : Good s t10374 := Bundle.recover ready fiveMask_ok wiredM96R18S0 10 (by decide) t10374 q6240 (by decide +kernel) (by decide +kernel)
lemma q10375 : Good s t10375 := Bundle.recover ready fiveMask_ok wiredM96R18S0 15 (by decide) t10375 q6241 (by decide +kernel) (by decide +kernel)
lemma q10376 : Good s t10376 := Bundle.recover ready fiveMask_ok wiredM96R24S0 25 (by decide) t10376 q4772 (by decide +kernel) (by decide +kernel)
lemma q10377 : Good s t10377 := Bundle.recover ready fiveMask_ok wiredM96R18S0 20 (by decide) t10377 q6242 (by decide +kernel) (by decide +kernel)
lemma q10378 : Good s t10378 := Bundle.recover ready fiveMask_ok wiredM96R24S0 30 (by decide) t10378 q4774 (by decide +kernel) (by decide +kernel)
lemma q10379 : Good s t10379 := Bundle.recover ready fiveMask_ok wiredM96R18S0 25 (by decide) t10379 q6243 (by decide +kernel) (by decide +kernel)
lemma q10380 : Good s t10380 := Bundle.recover ready fiveMask_ok wiredM96R24S0 35 (by decide) t10380 q4776 (by decide +kernel) (by decide +kernel)
lemma q10381 : Good s t10381 := Bundle.recover ready fiveMask_ok wiredM96R18S0 30 (by decide) t10381 q6244 (by decide +kernel) (by decide +kernel)
lemma q10382 : Good s t10382 := Bundle.recover ready fiveMask_ok wiredM96R24S0 40 (by decide) t10382 q4778 (by decide +kernel) (by decide +kernel)
lemma q10383 : Good s t10383 := Bundle.recover ready fiveMask_ok wiredM96R24S0 45 (by decide) t10383 q4779 (by decide +kernel) (by decide +kernel)
lemma q10384 : Good s t10384 := Bundle.recover ready fiveMask_ok wiredM96R18S0 35 (by decide) t10384 q6245 (by decide +kernel) (by decide +kernel)
lemma q10385 : Good s t10385 := Bundle.recover ready fiveMask_ok wiredM96R18S0 40 (by decide) t10385 q6246 (by decide +kernel) (by decide +kernel)
lemma q10386 : Good s t10386 := Bundle.recover ready fiveMask_ok wiredM96R18S0 45 (by decide) t10386 q6247 (by decide +kernel) (by decide +kernel)
lemma q10387 : Good s t10387 := Bundle.recover ready fiveMask_ok wiredM96R18S0 50 (by decide) t10387 q6248 (by decide +kernel) (by decide +kernel)
lemma q10388 : Good s t10388 := Bundle.recover ready fiveMask_ok wiredM96R24S0 50 (by decide) t10388 q4784 (by decide +kernel) (by decide +kernel)
lemma q10389 : Good s t10389 := Bundle.recover ready fiveMask_ok wiredM96R24S0 55 (by decide) t10389 q4785 (by decide +kernel) (by decide +kernel)
lemma q10390 : Good s t10390 := Bundle.recover ready fiveMask_ok wiredM96R24S1 0 (by decide) t10390 q4786 (by decide +kernel) (by decide +kernel)
lemma q10391 : Good s t10391 := Bundle.recover ready fiveMask_ok wiredM96R24S1 5 (by decide) t10391 q4787 (by decide +kernel) (by decide +kernel)
lemma q10392 : Good s t10392 := Bundle.recover ready fiveMask_ok wiredM96R24S1 10 (by decide) t10392 q4788 (by decide +kernel) (by decide +kernel)
lemma q10393 : Good s t10393 := Bundle.recover ready fiveMask_ok wiredM96R24S1 15 (by decide) t10393 q4789 (by decide +kernel) (by decide +kernel)
lemma q10394 : Good s t10394 := Bundle.recover ready fiveMask_ok wiredM96R24S1 20 (by decide) t10394 q4790 (by decide +kernel) (by decide +kernel)
lemma q10395 : Good s t10395 := Bundle.recover ready fiveMask_ok wiredM96R24S1 25 (by decide) t10395 q4791 (by decide +kernel) (by decide +kernel)
lemma q10396 : Good s t10396 := Bundle.recover ready fiveMask_ok wiredM96R24S1 30 (by decide) t10396 q4792 (by decide +kernel) (by decide +kernel)
lemma q10397 : Good s t10397 := Bundle.recover ready fiveMask_ok wiredM96R24S1 35 (by decide) t10397 q4795 (by decide +kernel) (by decide +kernel)
lemma q10398 : Good s t10398 := shift hs t10398 36284991012866 0x3ce0074e500030010ac0057d7000e00110900583a00190013df00585e00130055620031a5001a005586003202001a0059ce00320400150059ef003333001a0059cd0032ea0001005e430033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10399 : Good s t10399 := shift hs t10399 36284991012897 0x2d70074e50003000e4f0057d7000e00111900583a001900110900585e00130050a30031a5001a00559a003202001a0055860032040015005a13003333001a0059ef0032ea00010059cd0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10400 : Good s t10400 := shift hs t10400 36284991012928 0x3cd0074e500030010b40057d7000e00140700583a001900111900585e001300556c0031a5001a0059c9003202001a00559a0032040015005e20003333001a005a130032ea00010059ef0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10401 : Good s t10401 := shift hs t10401 36284991012896 0x3f0074e500080002990057d700050002b00057fa001c0003cd00583a00090002d700585e001200128300323f0015001856003192000a00107c003290000f000dfe0031f400180010b4003202000d000e4f003204001a00124f0032a9000700110a00321e0005000e88003248000200140700333300160011190032ea000d0011090033b6000d0055ad0016ab001800556c0012d800170050a300130d000f0059c90017b8000900559a0013d100130055860017f600130059e10017f4001b0055b10013bb00130055960018260014005e2000235e0005005a13001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10402 : Good s t10402 := shift hs t10402 36284991012896 0x64300587b00100002990057d7000a0002b00057fa00180003cd00583a00170002d700585e000a00152700349f000700128300323f001200185c0031ac001d00181f0031a800030018560031920012001bc40031cd00090018340031ba0012000e130031a60018000e020031a5000d0010b90031db0019000e6f0031f9000200107c003290001e000dfe0031f4000f0010b40032020016000e4f003204001000124f0032a9000300110a00321e000d000e88003248001800140700333300080011190032ea000d0011090033b6001d0055ad0016ab000600554b00127c00030050cc0012fc000600556c0012d800120050a300130d0017005983001a5b000900559f0015e2001b005551001a89000200559a0013d100020055860017f6000b0059e10017f400010055b10013bb0003005596001826000b005e2000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10403 : Good s t10403 := shift hs t10403 36284991013889 0x2bd0074e50003000e1d0057d7000e000e8800583a00190010ca00585e00130056080031a5001a0050ea003202001a00558d00320400150055b1003333001a0055960032ea00010059b50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10404 : Good s t10404 := shift hs t10404 36284991013920 0x2b00074e50003000dfe0057d7000e00110a00583a0019000e8800585e00130055b20031a5001a005587003202001a0050ea00320400150059e1003333001a0055b10032ea00010055960033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def cells187 : List ℕ := [rawCell11968, rawCell11969, rawCell11970, rawCell11971, rawCell11972, rawCell11973, rawCell11974, rawCell11975, rawCell11976, rawCell11977, rawCell11978, rawCell11979, rawCell11980, rawCell11981, rawCell11982, rawCell11983, rawCell11984, rawCell11985, rawCell11986, rawCell11987, rawCell11988, rawCell11989, rawCell11990, rawCell11991, rawCell11992, rawCell11993, rawCell11994, rawCell11995, rawCell11996, rawCell11997, rawCell11998, rawCell11999, rawCell12000, rawCell12001, rawCell12002, rawCell12003, rawCell12004, rawCell12005, rawCell12006, rawCell12007, rawCell12008, rawCell12009, rawCell12010, rawCell12011, rawCell12012, rawCell12013, rawCell12014, rawCell12015, rawCell12016, rawCell12017, rawCell12018, rawCell12019, rawCell12020, rawCell12021, rawCell12022, rawCell12023, rawCell12024, rawCell12025, rawCell12026, rawCell12027, rawCell12028, rawCell12029, rawCell12030, rawCell12031]
noncomputable def group187 : Short.Bucket s stream stride := ⟨cells187,by decide +kernel,directPush (x:=rawCell11968) (by decide +kernel) q10341 (directPush (x:=rawCell11969) (by decide +kernel) q10342 (directPush (x:=rawCell11970) (by decide +kernel) q10343 (directPush (x:=rawCell11971) (by decide +kernel) q10344 (directPush (x:=rawCell11972) (by decide +kernel) q10345 (directPush (x:=rawCell11973) (by decide +kernel) q10346 (directPush (x:=rawCell11974) (by decide +kernel) q10347 (directPush (x:=rawCell11975) (by decide +kernel) q10348 (directPush (x:=rawCell11976) (by decide +kernel) q10349 (directPush (x:=rawCell11977) (by decide +kernel) q10350 (directPush (x:=rawCell11978) (by decide +kernel) q10351 (directPush (x:=rawCell11979) (by decide +kernel) q10352 (directPush (x:=rawCell11980) (by decide +kernel) q10353 (directPush (x:=rawCell11981) (by decide +kernel) q10354 (directPush (x:=rawCell11982) (by decide +kernel) q10355 (directPush (x:=rawCell11983) (by decide +kernel) q10356 (directPush (x:=rawCell11984) (by decide +kernel) q10357 (directPush (x:=rawCell11985) (by decide +kernel) q10358 (directPush (x:=rawCell11986) (by decide +kernel) q10359 (directPush (x:=rawCell11987) (by decide +kernel) q10360 (directPush (x:=rawCell11988) (by decide +kernel) q10361 (directPush (x:=rawCell11989) (by decide +kernel) q10362 (directPush (x:=rawCell11990) (by decide +kernel) q10363 (directPush (x:=rawCell11991) (by decide +kernel) q10364 (directPush (x:=rawCell11992) (by decide +kernel) q10365 (directPush (x:=rawCell11993) (by decide +kernel) q10366 (directPush (x:=rawCell11994) (by decide +kernel) q10367 (directPush (x:=rawCell11995) (by decide +kernel) q10368 (directPush (x:=rawCell11996) (by decide +kernel) q10369 (directPush (x:=rawCell11997) (by decide +kernel) q10370 (directPush (x:=rawCell11998) (by decide +kernel) q10371 (directPush (x:=rawCell11999) (by decide +kernel) q10372 (directPush (x:=rawCell12000) (by decide +kernel) q10373 (directPush (x:=rawCell12001) (by decide +kernel) q10374 (directPush (x:=rawCell12002) (by decide +kernel) q10375 (directPush (x:=rawCell12003) (by decide +kernel) q10376 (directPush (x:=rawCell12004) (by decide +kernel) q10377 (directPush (x:=rawCell12005) (by decide +kernel) q10378 (directPush (x:=rawCell12006) (by decide +kernel) q10379 (directPush (x:=rawCell12007) (by decide +kernel) q10380 (directPush (x:=rawCell12008) (by decide +kernel) q10381 (directPush (x:=rawCell12009) (by decide +kernel) q10382 (directPush (x:=rawCell12010) (by decide +kernel) q10383 (directPush (x:=rawCell12011) (by decide +kernel) q10384 (directPush (x:=rawCell12012) (by decide +kernel) q10385 (directPush (x:=rawCell12013) (by decide +kernel) q10386 (directPush (x:=rawCell12014) (by decide +kernel) q10387 (directPush (x:=rawCell12015) (by decide +kernel) q10388 (directPush (x:=rawCell12016) (by decide +kernel) q10389 (directPush (x:=rawCell12017) (by decide +kernel) q10390 (directPush (x:=rawCell12018) (by decide +kernel) q10391 (directPush (x:=rawCell12019) (by decide +kernel) q10392 (directPush (x:=rawCell12020) (by decide +kernel) q10393 (directPush (x:=rawCell12021) (by decide +kernel) q10394 (directPush (x:=rawCell12022) (by decide +kernel) q10395 (directPush (x:=rawCell12023) (by decide +kernel) q10396 (directPush (x:=rawCell12024) (by decide +kernel) q10397 (directPush (x:=rawCell12025) (by decide +kernel) q10398 (directPush (x:=rawCell12026) (by decide +kernel) q10399 (directPush (x:=rawCell12027) (by decide +kernel) q10400 (directPush (x:=rawCell12028) (by decide +kernel) q10401 (directPush (x:=rawCell12029) (by decide +kernel) q10402 (directPush (x:=rawCell12030) (by decide +kernel) q10403 (directPush (x:=rawCell12031) (by decide +kernel) q10404 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q10405 : Good s t10405 := shift hs t10405 36284991013888 0x2f0074e500080002b70057d700050003d00057fa001c0002b000583a00090002bd00585e001200102200323f0015001b78003192000a0016e1003290000f00171d0031f40018000dfe003202000d000e1d003204001a001aee0032a9000700124f00321e00050012a7003248000200110a0033330016000e880032ea000d0010ca0033b6000d0054e90016ab00180055b20012d8001700560800130d000f0055870017b800090050ea0013d1001300558d0017f60013005a720017f4001b0056bd0013bb0013005a6900182600140059e100235e00050055b1001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10406 : Good s t10406 := shift hs t10406 36284991013888 0x60b00587b00100002b70057d7000a0003d00057fa00180002b000583a00170002bd00585e000a00122b00349f000700102200323f00120017a90031ac001d0018400031a80003001b7800319200120018560031cd00090018aa0031ba0012000dfc0031a600180010630031a5000d000e020031db0019000e240031f900020016e1003290001e00171d0031f4000f000dfe0032020016000e1d0032040010001aee0032a9000300124f00321e000d0012a7003248001800110a0033330008000e880032ea000d0010ca0033b6001d0054e90016ab00060050b800127c00030050840012fc00060055b20012d8001200560800130d001700556c001a5b00090050a30015e2001b005562001a8900020050ea0013d1000200558d0017f6000b005a720017f400010056bd0013bb0003005a69001826000b0059e100235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10407 : Good s t10407 := shift hs t10407 36284991014912 0x3d00074e5000300171d0057d7000e00124f00583a00190012a700585e0013005a610031a5001a0056d9003202001a0056f60032040015005a72003333001a0056bd0032ea0001005a690033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10408 : Good s t10408 := shift hs t10408 36284991013888 0x2f0074e500020002a00057e4001c0002b70057d700040003d00057fa001b0002b000583a00160002bd00585e000d00122b00349f001500102200323f000a0017a90031ac000a001b780031920015000dfc0031a60018000e020031db0005000e240031f900020016e1003290001300171d0031f40009000dfe0032020018000e1d0032040011001aee0032a9001400124f00321e00020012a7003248000c00110a0033330006000e880032ea000b0010ca0033b6000b0054e90016ab0007005a610016fc001800556c001a5b001b0050a30015e20013005562001a8900140056d900139a00180056f600139700110055870017b8000e0050ea0013d1000b00558d0017f6000b005a720017f4001c0056bd0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10409 : Good s t10409 := Bundle.recover ready fiveMask_ok wiredM96R15S0 0 (by decide) t10409 q6297 (by decide +kernel) (by decide +kernel)
lemma q10410 : Good s t10410 := Bundle.recover ready fiveMask_ok wiredM96R24S1 40 (by decide) t10410 q4807 (by decide +kernel) (by decide +kernel)
lemma q10411 : Good s t10411 := Bundle.recover ready fiveMask_ok wiredM96R24S1 45 (by decide) t10411 q4808 (by decide +kernel) (by decide +kernel)
lemma q10412 : Good s t10412 := Bundle.recover ready fiveMask_ok wiredM96R24S1 50 (by decide) t10412 q4809 (by decide +kernel) (by decide +kernel)
lemma q10413 : Good s t10413 := shift hs t10413 36284991045664 0x2990074e5000300107c0057d7000e0010b400583a0019000e4f00585e00130050b80031a5001a0059db003202001a00557a00320400150059c9003333001a00559a0032ea00010055860033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10414 : Good s t10414 := shift hs t10414 36284991045632 0x340074e500080003e10057d700050002b70057fa001c00029900583a00090002a300585e0012000fd200323f0015001840003192000a001b04003290000f0016e10031f4001800107c003202000d0010d6003204001a00171d0032a90007000dfe00321e0005000e1d00324800020010b40033330016000e4f0032ea000d0010ac0033b6000d0059a10016ab00180050b80012d8001700508400130d000f0059db0017b8000900557a0013d100130059b80017f600130055870017f4001b0050ea0013bb001300558d00182600140059c900235e000500559a001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10415 : Good s t10415 := shift hs t10415 36284991045632 0x65600587b00100003e10057d7000a0002b70057fa001800029900583a00170002a300585e000a00115100349f0007000fd200323f00120018300031ac001d001c060031a80003001840003192001200181f0031cd00090017e20031ba00120012650031a60018000dfc0031a5000d000e130031db0019000e4d0031f90002001b04003290001e0016e10031f4000f00107c00320200160010d6003204001000171d0032a90003000dfe00321e000d000e1d00324800180010b40033330008000e4f0032ea000d0010ac0033b6001d0059a10016ab000600560200127c00030055c40012fc00060050b80012d8001200508400130d001700554b001a5b00090050cc0015e2001b00552e001a89000200557a0013d100020059b80017f6000b0055870017f400010050ea0013bb000300558d001826000b0059c900235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10416 : Good s t10416 := shift hs t10416 36284991046656 0x2b70074e500030016e10057d7000e000dfe00583a0019000e1d00585e001300562e0031a5001a005669003202001a0056aa0032040015005587003333001a0050ea0032ea000100558d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10417 : Good s t10417 := shift hs t10417 36284991045632 0x340074e500020002ae0057e4001c0003e10057d700040002b70057fa001b00029900583a00160002a300585e000d00115100349f0015000fd200323f000a0018300031ac000a00184000319200150012650031a60018000e130031db0005000e4d0031f90002001b0400329000130016e10031f4000900107c00320200180010d6003204001100171d0032a90014000dfe00321e0002000e1d003248000c0010b40033330006000e4f0032ea000b0010ac0033b6000b0059a10016ab000700562e0016fc001800554b001a5b001b0050cc0015e2001300552e001a89001400566900139a00180056aa00139700110059db0017b8000e00557a0013d1000b0059b80017f6000b0055870017f4001c0050ea0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10418 : Good s t10418 := Bundle.recover ready fiveMask_ok wiredM96R15S0 5 (by decide) t10418 q6303 (by decide +kernel) (by decide +kernel)
lemma q10419 : Good s t10419 := Bundle.recover ready fiveMask_ok wiredM96R24S1 55 (by decide) t10419 q4817 (by decide +kernel) (by decide +kernel)
lemma q10420 : Good s t10420 := Bundle.recover ready fiveMask_ok wiredM96R24S2 0 (by decide) t10420 q4818 (by decide +kernel) (by decide +kernel)
lemma q10421 : Good s t10421 := Bundle.recover ready fiveMask_ok wiredM96R24S2 5 (by decide) t10421 q4819 (by decide +kernel) (by decide +kernel)
lemma q10422 : Good s t10422 := shift hs t10422 36284991078400 0x3e10074e50003001b040057d7000e00107c00583a00190010d600585e00130056930031a5001a005ab2003202001a005abb00320400150059db003333001a00557a0032ea00010059b80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10423 : Good s t10423 := Bundle.recover ready fiveMask_ok wiredM96R15S0 10 (by decide) t10423 q6306 (by decide +kernel) (by decide +kernel)
lemma q10424 : Good s t10424 := Bundle.recover ready fiveMask_ok wiredM96R15S0 15 (by decide) t10424 q6308 (by decide +kernel) (by decide +kernel)
lemma q10425 : Good s t10425 := Bundle.recover ready fiveMask_ok wiredM96R15S0 20 (by decide) t10425 q6495 (by decide +kernel) (by decide +kernel)
lemma q10426 : Good s t10426 := Bundle.recover ready fiveMask_ok wiredM96R24S2 10 (by decide) t10426 q4823 (by decide +kernel) (by decide +kernel)
lemma q10427 : Good s t10427 := Bundle.recover ready fiveMask_ok wiredM96R24S2 15 (by decide) t10427 q4824 (by decide +kernel) (by decide +kernel)
lemma q10428 : Good s t10428 := Bundle.recover ready fiveMask_ok wiredM96R24S2 20 (by decide) t10428 q4825 (by decide +kernel) (by decide +kernel)
lemma q10429 : Good s t10429 := Bundle.recover ready fiveMask_ok wiredM96R24S2 25 (by decide) t10429 q4826 (by decide +kernel) (by decide +kernel)
lemma q10430 : Good s t10430 := Bundle.recover ready fiveMask_ok wiredM96R24S2 30 (by decide) t10430 q4827 (by decide +kernel) (by decide +kernel)
lemma q10431 : Good s t10431 := Bundle.recover ready fiveMask_ok wiredM96R24S2 35 (by decide) t10431 q4828 (by decide +kernel) (by decide +kernel)
lemma q10432 : Good s t10432 := shift hs t10432 36284992061441 0x2d60074e50003000e4d0057d7000e000e6f00583a00190010be00585e00130055e50031a5001a0050cc003202001a00552e003204001500559f003333001a0055510032ea000100596a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10433 : Good s t10433 := shift hs t10433 36284992061472 0x2cf0074e50003000e130057d7000e0010b900583a0019000e6f00585e00130055940031a5001a00554b003202001a0050cc0032040015005983003333001a00559f0032ea00010055510033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10434 : Good s t10434 := shift hs t10434 36284992061440 0x3c0074e500080002ae0057d700050002a00057fa001c0002cf00583a00090002d600585e001200101800323f00150017a9003192000a001265003290000f000dfc0031f40018000e13003202000d000e4d003204001a0010630032a90007000e0200321e0005000e2400324800020010b90033330016000e6f0032ea000d0010be0033b6000d0059a20016ab00180055940012d800170055e500130d000f00554b0017b800090050cc0013d1001300552e0017f6001300556c0017f4001b0050a30013bb0013005562001826001400598300235e000500559f001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10435 : Good s t10435 := shift hs t10435 36284992061440 0x67400587b00100002ae0057d7000a0002a00057fa00180002cf00583a00170002d600585e000a00129300349f000700101800323f0012001bfa0031ac001d0018300031a800030017a9003192001200185c0031cd000900188d0031ba00120010890031a600180010820031a5000d0012af0031db00190012e10031f90002001265003290001e000dfc0031f4000f000e130032020016000e4d00320400100010630032a90003000e0200321e000d000e2400324800180010b90033330008000e6f0032ea000d0010be0033b6001d0059a20016ab00060055ad00127c000300559b0012fc00060055940012d800120055e500130d00170059e5001a5b00090056740015e2001b005a31001a8900020050cc0013d1000200552e0017f6000b00556c0017f400010050a30013bb0003005562001826000b00598300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10436 : Good s t10436 := shift hs t10436 36284992062464 0x2a00074e50003000dfc0057d7000e000e0200583a0019000e2400585e00130059500031a5001a0050b8003202001a005084003204001500556c003333001a0050a30032ea00010055620033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10437 : Good s t10437 := shift hs t10437 36284992061440 0x3c0074e500020003e70057e4001c0002ae0057d700040002a00057fa001b0002cf00583a00160002d600585e000d00129300349f001500101800323f000a001bfa0031ac000a0017a900319200150010890031a600180012af0031db00050012e10031f900020012650032900013000dfc0031f40009000e130032020018000e4d00320400110010630032a90014000e0200321e0002000e24003248000c0010b90033330006000e6f0032ea000b0010be0033b6000b0059a20016ab00070059500016fc00180059e5001a5b001b0056740015e20013005a31001a8900140050b800139a0018005084001397001100554b0017b8000e0050cc0013d1000b00552e0017f6000b00556c0017f4001c0050a30013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10438 : Good s t10438 := Bundle.recover ready fiveMask_ok wiredM96R24S2 40 (by decide) t10438 q4834 (by decide +kernel) (by decide +kernel)
lemma q10439 : Good s t10439 := Bundle.recover ready fiveMask_ok wiredM96R24S2 45 (by decide) t10439 q4835 (by decide +kernel) (by decide +kernel)
lemma q10440 : Good s t10440 := Bundle.recover ready fiveMask_ok wiredM96R24S2 50 (by decide) t10440 q4836 (by decide +kernel) (by decide +kernel)
lemma q10441 : Good s t10441 := Bundle.recover ready fiveMask_ok wiredM96R24S2 55 (by decide) t10441 q4837 (by decide +kernel) (by decide +kernel)
lemma q10442 : Good s t10442 := shift hs t10442 36284992094208 0x2ae0074e500030012650057d7000e000e1300583a0019000e4d00585e00130054e90031a5001a005602003202001a0055c4003204001500554b003333001a0050cc0032ea000100552e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10443 : Good s t10443 := Bundle.recover ready fiveMask_ok wiredM96R24S3 0 (by decide) t10443 q4839 (by decide +kernel) (by decide +kernel)
lemma q10444 : Good s t10444 := Bundle.recover ready fiveMask_ok wiredM96R24S3 5 (by decide) t10444 q4840 (by decide +kernel) (by decide +kernel)
lemma q10445 : Good s t10445 := Bundle.recover ready fiveMask_ok wiredM96R24S3 10 (by decide) t10445 q4841 (by decide +kernel) (by decide +kernel)
lemma q10446 : Good s t10446 := Bundle.recover ready fiveMask_ok wiredM96R24S3 15 (by decide) t10446 q4842 (by decide +kernel) (by decide +kernel)
lemma q10447 : Good s t10447 := Bundle.recover ready fiveMask_ok wiredM96R28S2 5 (by decide) t10447 q2749 (by decide +kernel) (by decide +kernel)
lemma q10448 : Good s t10448 := Bundle.recover ready fiveMask_ok wiredM96R24S3 20 (by decide) t10448 q4843 (by decide +kernel) (by decide +kernel)
lemma q10449 : Good s t10449 := Bundle.recover ready fiveMask_ok wiredM96R24S3 25 (by decide) t10449 q4844 (by decide +kernel) (by decide +kernel)
lemma q10450 : Good s t10450 := Bundle.recover ready fiveMask_ok wiredM96R24S3 30 (by decide) t10450 q4845 (by decide +kernel) (by decide +kernel)
lemma q10451 : Good s t10451 := Bundle.recover ready fiveMask_ok wiredM96R24S3 35 (by decide) t10451 q4846 (by decide +kernel) (by decide +kernel)
lemma q10452 : Good s t10452 := shift hs t10452 36284993110016 0x3e70074e500030010890057d7000e0012af00583a00190012e100585e0013005a070031a5001a0055ad003202001a00559b00320400150059e5003333001a0056740032ea0001005a310033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10453 : Good s t10453 := Bundle.recover ready fiveMask_ok wiredM96R24S3 40 (by decide) t10453 q4848 (by decide +kernel) (by decide +kernel)
lemma q10454 : Good s t10454 := Bundle.recover ready fiveMask_ok wiredM96R24S3 45 (by decide) t10454 q4850 (by decide +kernel) (by decide +kernel)
lemma q10455 : Good s t10455 := Bundle.recover ready fiveMask_ok wiredM96R24S3 50 (by decide) t10455 q4851 (by decide +kernel) (by decide +kernel)
lemma q10456 : Good s t10456 := Bundle.recover ready fiveMask_ok wiredM96R24S3 55 (by decide) t10456 q4852 (by decide +kernel) (by decide +kernel)
lemma q10457 : Good s t10457 := Bundle.recover ready fiveMask_ok wiredM96R28S2 10 (by decide) t10457 q2760 (by decide +kernel) (by decide +kernel)
lemma q10458 : Good s t10458 := Bundle.recover ready fiveMask_ok wiredM96R28S2 15 (by decide) t10458 q2761 (by decide +kernel) (by decide +kernel)
lemma q10459 : Good s t10459 := Bundle.recover ready fiveMask_ok wiredM96R24S4 0 (by decide) t10459 q4853 (by decide +kernel) (by decide +kernel)
lemma q10460 : Good s t10460 := Bundle.recover ready fiveMask_ok wiredM96R24S4 5 (by decide) t10460 q4854 (by decide +kernel) (by decide +kernel)
lemma q10461 : Good s t10461 := Bundle.recover ready fiveMask_ok wiredM96R24S4 10 (by decide) t10461 q4855 (by decide +kernel) (by decide +kernel)
lemma q10462 : Good s t10462 := Bundle.recover ready fiveMask_ok wiredM96R24S4 15 (by decide) t10462 q4856 (by decide +kernel) (by decide +kernel)
lemma q10463 : Good s t10463 := Bundle.recover ready fiveMask_ok wiredM96R24S4 20 (by decide) t10463 q4857 (by decide +kernel) (by decide +kernel)
lemma q10464 : Good s t10464 := Bundle.recover ready fiveMask_ok wiredM96R24S4 25 (by decide) t10464 q4858 (by decide +kernel) (by decide +kernel)
lemma q10465 : Good s t10465 := shift hs t10465 36285024567297 0x65a0074e500030017e20057d7000e00183400583a0019001ba600585e00130058240031a5001a00582e003202001a005c070032040015005be5003333001a005c000032ea0001005f810033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10466 : Good s t10466 := shift hs t10466 36285024567328 0x6430074e5000300181f0057d7000e001bc400583a001900183400585e00130057f60031a5001a005c20003202001a00582e0032040015005f40003333001a005be50032ea0001005c000033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10467 : Good s t10467 := shift hs t10467 36285024567296 0x1650074e500080006560057d7000500060b0057fa001c00064300583a000900065a00585e0012001cbb00323f0015002757003192000a001c06003290000f0018400031f4001800181f003202000d0017e2003204001a001b780032a9000700185600321e00050018aa0032480002001bc400333300160018340032ea000d001ba60033b6000d005dde0016ab00180057f60012d8001700582400130d000f005c200017b8000900582e0013d10013005c070017f60013005c280017f4001b0058320013bb0013005c1d0018260014005f4000235e0005005be5001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10468 : Good s t10468 := shift hs t10468 36285024567296 0xafc00587b00100006560057d7000a00060b0057fa001800064300583a001700065a00585e000a00204c00349f0007001cbb00323f00120028780031ac001d00289a0031a8000300275700319200120027a10031cd00090028890031ba00120018300031a600180017a90031a5000d00185c0031db001900188d0031f90002001c06003290001e0018400031f4000f00181f00320200160017e20032040010001b780032a9000300185600321e000d0018aa0032480018001bc400333300080018340032ea000d001ba60033b6001d005dde0016ab00060057fd00127c00030057ed0012fc00060057f60012d8001200582400130d0017005bae001a5b00090058060015e2001b005bd2001a89000200582e0013d10002005c070017f6000b005c280017f400010058320013bb0003005c1d001826000b005f4000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def cells188 : List ℕ := [rawCell12032, rawCell12033, rawCell12034, rawCell12035, rawCell12036, rawCell12037, rawCell12038, rawCell12039, rawCell12040, rawCell12041, rawCell12042, rawCell12043, rawCell12044, rawCell12045, rawCell12046, rawCell12047, rawCell12048, rawCell12049, rawCell12050, rawCell12051, rawCell12052, rawCell12053, rawCell12054, rawCell12055, rawCell12056, rawCell12057, rawCell12058, rawCell12059, rawCell12060, rawCell12061, rawCell12062, rawCell12063, rawCell12064, rawCell12065, rawCell12066, rawCell12067, rawCell12068, rawCell12069, rawCell12070, rawCell12071, rawCell12072, rawCell12073, rawCell12074, rawCell12075, rawCell12076, rawCell12077, rawCell12078, rawCell12079, rawCell12080, rawCell12081, rawCell12082, rawCell12083, rawCell12084, rawCell12085, rawCell12086, rawCell12087, rawCell12088, rawCell12089, rawCell12090, rawCell12091, rawCell12092, rawCell12093, rawCell12094, rawCell12095]
noncomputable def group188 : Short.Bucket s stream stride := ⟨cells188,by decide +kernel,directPush (x:=rawCell12032) (by decide +kernel) q10405 (directPush (x:=rawCell12033) (by decide +kernel) q10406 (directPush (x:=rawCell12034) (by decide +kernel) q10407 (directPush (x:=rawCell12035) (by decide +kernel) q10408 (directPush (x:=rawCell12036) (by decide +kernel) q10409 (directPush (x:=rawCell12037) (by decide +kernel) q10410 (directPush (x:=rawCell12038) (by decide +kernel) q10411 (directPush (x:=rawCell12039) (by decide +kernel) q10412 (directPush (x:=rawCell12040) (by decide +kernel) q10413 (directPush (x:=rawCell12041) (by decide +kernel) q10414 (directPush (x:=rawCell12042) (by decide +kernel) q10415 (directPush (x:=rawCell12043) (by decide +kernel) q10416 (directPush (x:=rawCell12044) (by decide +kernel) q10417 (directPush (x:=rawCell12045) (by decide +kernel) q10418 (directPush (x:=rawCell12046) (by decide +kernel) q10419 (directPush (x:=rawCell12047) (by decide +kernel) q10420 (directPush (x:=rawCell12048) (by decide +kernel) q10421 (directPush (x:=rawCell12049) (by decide +kernel) q10422 (directPush (x:=rawCell12050) (by decide +kernel) q10423 (directPush (x:=rawCell12051) (by decide +kernel) q10424 (directPush (x:=rawCell12052) (by decide +kernel) q10425 (directPush (x:=rawCell12053) (by decide +kernel) q10426 (directPush (x:=rawCell12054) (by decide +kernel) q10427 (directPush (x:=rawCell12055) (by decide +kernel) q10428 (directPush (x:=rawCell12056) (by decide +kernel) q10429 (directPush (x:=rawCell12057) (by decide +kernel) q10430 (directPush (x:=rawCell12058) (by decide +kernel) q10431 (directPush (x:=rawCell12059) (by decide +kernel) q10432 (directPush (x:=rawCell12060) (by decide +kernel) q10433 (directPush (x:=rawCell12061) (by decide +kernel) q10434 (directPush (x:=rawCell12062) (by decide +kernel) q10435 (directPush (x:=rawCell12063) (by decide +kernel) q10436 (directPush (x:=rawCell12064) (by decide +kernel) q10437 (directPush (x:=rawCell12065) (by decide +kernel) q10438 (directPush (x:=rawCell12066) (by decide +kernel) q10439 (directPush (x:=rawCell12067) (by decide +kernel) q10440 (directPush (x:=rawCell12068) (by decide +kernel) q10441 (directPush (x:=rawCell12069) (by decide +kernel) q10442 (directPush (x:=rawCell12070) (by decide +kernel) q10443 (directPush (x:=rawCell12071) (by decide +kernel) q10444 (directPush (x:=rawCell12072) (by decide +kernel) q10445 (directPush (x:=rawCell12073) (by decide +kernel) q10446 (directPush (x:=rawCell12074) (by decide +kernel) q10447 (directPush (x:=rawCell12075) (by decide +kernel) q10448 (directPush (x:=rawCell12076) (by decide +kernel) q10449 (directPush (x:=rawCell12077) (by decide +kernel) q10450 (directPush (x:=rawCell12078) (by decide +kernel) q10451 (directPush (x:=rawCell12079) (by decide +kernel) q10452 (directPush (x:=rawCell12080) (by decide +kernel) q10453 (directPush (x:=rawCell12081) (by decide +kernel) q10454 (directPush (x:=rawCell12082) (by decide +kernel) q10455 (directPush (x:=rawCell12083) (by decide +kernel) q10456 (directPush (x:=rawCell12084) (by decide +kernel) q10457 (directPush (x:=rawCell12085) (by decide +kernel) q10458 (directPush (x:=rawCell12086) (by decide +kernel) q10459 (directPush (x:=rawCell12087) (by decide +kernel) q10460 (directPush (x:=rawCell12088) (by decide +kernel) q10461 (directPush (x:=rawCell12089) (by decide +kernel) q10462 (directPush (x:=rawCell12090) (by decide +kernel) q10463 (directPush (x:=rawCell12091) (by decide +kernel) q10464 (directPush (x:=rawCell12092) (by decide +kernel) q10465 (directPush (x:=rawCell12093) (by decide +kernel) q10466 (directPush (x:=rawCell12094) (by decide +kernel) q10467 (directPush (x:=rawCell12095) (by decide +kernel) q10468 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q10469 : Good s t10469 := shift hs t10469 36285024568320 0x60b0074e500030018400057d7000e00185600583a00190018aa00585e0013005bac0031a5001a005849003202001a00584a0032040015005c28003333001a0058320032ea0001005c1d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10470 : Good s t10470 := shift hs t10470 36285024567296 0x1650074e500020006740057e4001c0006560057d7000400060b0057fa001b00064300583a001600065a00585e000d00204c00349f0015001cbb00323f000a0028780031ac000a00275700319200150018300031a6001800185c0031db000500188d0031f90002001c0600329000130018400031f4000900181f00320200180017e20032040011001b780032a9001400185600321e00020018aa003248000c001bc400333300060018340032ea000b001ba60033b6000b005dde0016ab0007005bac0016fc0018005bae001a5b001b0058060015e20013005bd2001a89001400584900139a001800584a0013970011005c200017b8000e00582e0013d1000b005c070017f6000b005c280017f4001c0058320013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10471 : Good s t10471 := Bundle.recover ready fiveMask_ok wiredM96R24S4 30 (by decide) t10471 q4865 (by decide +kernel) (by decide +kernel)
lemma q10472 : Good s t10472 := Bundle.recover ready fiveMask_ok wiredM96R28S2 20 (by decide) t10472 q3918 (by decide +kernel) (by decide +kernel)
lemma q10473 : Good s t10473 := Bundle.recover ready fiveMask_ok wiredM96R28S2 25 (by decide) t10473 q3919 (by decide +kernel) (by decide +kernel)
lemma q10474 : Good s t10474 := Bundle.recover ready fiveMask_ok wiredM96R28S2 30 (by decide) t10474 q5388 (by decide +kernel) (by decide +kernel)
lemma q10475 : Good s t10475 := shift hs t10475 36285024600064 0x6560074e50003001c060057d7000e00181f00583a00190017e200585e00130057df0031a5001a005bd1003202001a005c250032040015005c20003333001a00582e0032ea0001005c070033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q10476 : Good s t10476 := Bundle.recover ready fiveMask_ok wiredM96R28S2 35 (by decide) t10476 q3921 (by decide +kernel) (by decide +kernel)
lemma q10477 : Good s t10477 := Bundle.recover ready fiveMask_ok wiredM96R28S2 40 (by decide) t10477 q3922 (by decide +kernel) (by decide +kernel)
lemma q10478 : Good s t10478 := Bundle.recover ready fiveMask_ok wiredM96R28S2 45 (by decide) t10478 q3923 (by decide +kernel) (by decide +kernel)
lemma q10479 : Good s t10479 := Bundle.recover ready fiveMask_ok wiredM96R28S2 50 (by decide) t10479 q3924 (by decide +kernel) (by decide +kernel)
lemma q10480 : Good s t10480 := Bundle.recover ready fiveMask_ok wiredM96R28S2 55 (by decide) t10480 q5389 (by decide +kernel) (by decide +kernel)
lemma q10481 : Good s t10481 := Bundle.recover ready fiveMask_ok wiredM96R28S3 0 (by decide) t10481 q3925 (by decide +kernel) (by decide +kernel)
lemma q10482 : Good s t10482 := Bundle.recover ready fiveMask_ok wiredM96R28S3 5 (by decide) t10482 q3926 (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
