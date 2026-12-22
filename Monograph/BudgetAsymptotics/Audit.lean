module

import all BudgetAsymptotics.Asymptotic
import all BudgetAsymptotics.Capacity
import all BudgetAsymptotics.Cost
import all BudgetAsymptotics.Counts
import all BudgetAsymptotics.Degree
import all BudgetAsymptotics.Differential
import all BudgetAsymptotics.Dyadic
import all BudgetAsymptotics.Exact
import all BudgetAsymptotics.Gates
import all BudgetAsymptotics.Horner
import all BudgetAsymptotics.Lengths
import all BudgetAsymptotics.Limits
import all BudgetAsymptotics.LocalImage
import all BudgetAsymptotics.Loss
import all BudgetAsymptotics.Main
import all BudgetAsymptotics.Moments
import all BudgetAsymptotics.Phase
import all BudgetAsymptotics.Placement
import all BudgetAsymptotics.Profiles
import all BudgetAsymptotics.Quadratic
import all BudgetAsymptotics.Reciprocal
import all BudgetAsymptotics.Room
import all BudgetAsymptotics.Rounded
import all BudgetAsymptotics.Segment
import all BudgetAsymptotics.Selection
import all BudgetAsymptotics.Signal
import all BudgetAsymptotics.Units
import Lean

open Lean Elab Command

set_option maxHeartbeats 0
set_option format.width 1000000

-- Include private proofs, constructors and compiler-generated helpers.
run_cmd do
  let env ← getEnv
  let localMod := fun n => (`BudgetAsymptotics).isPrefixOf n
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless localMod mod do continue
    logInfo m!"MODULE {mod} {data.constants.size}"
    for info in data.constants do
      let name := info.name
      let axs ← collectAxioms name
      unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains ·) do
        throwError "unexpected axioms: {name} {axs}"
      let deps := info.getUsedConstantsAsSet.toList.filter fun c =>
        match env.getModuleIdxFor? c with
        | some i => localMod env.header.moduleNames[i]! ||
            (`MatrixCertificates).isPrefixOf env.header.moduleNames[i]! ||
            (`Connections).isPrefixOf env.header.moduleNames[i]!
        | none => false
      let line := (← findDeclarationRanges? name).map (·.selectionRange.pos.line)
      let row := Json.mkObj [
        ("module", toJson mod.toString), ("name", toJson name.toString),
        ("line", toJson line), ("theorem", toJson info.isTheorem),
        ("axioms", toJson (axs.map Name.toString)),
        ("uses", toJson ((deps.mergeSort Name.lt).map Name.toString))]
      logInfo m!"DECL {row.compress}"
      elabCommand (← `(#print axioms $(mkIdent name)))
