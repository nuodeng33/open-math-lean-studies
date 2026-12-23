module

import all LocalFlags.Actual
import all LocalFlags.Budgets
import all LocalFlags.ChoiceRank
import all LocalFlags.Composition
import all LocalFlags.Costs
import all LocalFlags.Counts
import all LocalFlags.Data
import all LocalFlags.Density
import all LocalFlags.High
import all LocalFlags.Lift
import all LocalFlags.Main
import all LocalFlags.Ordinary
import all LocalFlags.Pairs
import all LocalFlags.Positive
import all LocalFlags.Readings
import all LocalFlags.Residue
import all LocalFlags.Restrictions
import all LocalFlags.Selection
import all LocalFlags.Specialize
import Lean

open Lean Elab Command

set_option maxHeartbeats 0
set_option format.width 1000000

-- Include private proofs, constructors and compiler-generated helpers.
run_cmd do
  let env ← getEnv
  let localMod := fun n => (`LocalFlags).isPrefixOf n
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
            (`ReverseBounds).isPrefixOf env.header.moduleNames[i]! ||
            (`CutRanks).isPrefixOf env.header.moduleNames[i]! ||
            (`Variations).isPrefixOf env.header.moduleNames[i]! ||
            (`Specialization).isPrefixOf env.header.moduleNames[i]! ||
            (`ProjectiveSections).isPrefixOf env.header.moduleNames[i]! ||
            (`MatrixCertificates).isPrefixOf env.header.moduleNames[i]! ||
            (`BudgetAsymptotics).isPrefixOf env.header.moduleNames[i]! ||
            (`TaperedConstruction).isPrefixOf env.header.moduleNames[i]! ||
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
