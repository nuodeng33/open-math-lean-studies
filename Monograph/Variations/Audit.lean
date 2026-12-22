module

import all Variations.Anchors
import all Variations.Blocks
import all Variations.Budget
import all Variations.Charges
import all Variations.ChooseGate
import all Variations.Codimension
import all Variations.Collect
import all Variations.Count
import all Variations.Degrees
import all Variations.Differentiate
import all Variations.Echelon
import all Variations.Energy
import all Variations.Expand
import all Variations.Forced
import all Variations.Freeze
import all Variations.Growth
import all Variations.Integer
import all Variations.Isolation
import all Variations.Ladder
import all Variations.Lift
import all Variations.Main
import all Variations.PairRows
import all Variations.PairStep
import all Variations.RobustGrowth
import all Variations.Route
import all Variations.Rows
import all Variations.Scales
import all Variations.SelectRows
import all Variations.Split
import all Variations.Subset
import all Variations.TangentCut
import Lean

open Lean Elab Command

set_option maxHeartbeats 0
set_option format.width 1000000

-- Include private proofs, constructors and compiler-generated helpers.
run_cmd do
  let env ← getEnv
  let localMod := fun n => (`Variations).isPrefixOf n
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
