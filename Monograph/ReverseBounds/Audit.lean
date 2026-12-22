module

import all ReverseBounds.Apply
import all ReverseBounds.Axis
import all ReverseBounds.Band
import all ReverseBounds.Capped
import all ReverseBounds.Charge
import all ReverseBounds.Count
import all ReverseBounds.Energy
import all ReverseBounds.Filled
import all ReverseBounds.Frontier
import all ReverseBounds.Histogram
import all ReverseBounds.History
import all ReverseBounds.Independent
import all ReverseBounds.Ledger
import all ReverseBounds.Loss
import all ReverseBounds.Main
import all ReverseBounds.Obstruction
import all ReverseBounds.Over
import all ReverseBounds.Packets
import all ReverseBounds.Pair
import all ReverseBounds.Parameters
import all ReverseBounds.Pivots
import all ReverseBounds.Point
import all ReverseBounds.Profile
import all ReverseBounds.Quarter
import all ReverseBounds.Reciprocal
import all ReverseBounds.Restricted
import all ReverseBounds.Scale
import all ReverseBounds.Stable
import all ReverseBounds.Threshold
import all ReverseBounds.Truncate
import all ReverseBounds.TruncatedEnergy
import Lean

open Lean Elab Command

set_option maxHeartbeats 0
set_option format.width 1000000

-- Include private proofs, constructors and compiler-generated helpers.
run_cmd do
  let env ← getEnv
  let localMod := fun n => (`ReverseBounds).isPrefixOf n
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
