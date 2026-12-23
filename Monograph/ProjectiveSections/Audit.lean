module

import all ProjectiveSections.Affine
import all ProjectiveSections.Axes
import all ProjectiveSections.Coordinates
import all ProjectiveSections.Cover
import all ProjectiveSections.Density
import all ProjectiveSections.Differentials
import all ProjectiveSections.Dominate
import all ProjectiveSections.Generic
import all ProjectiveSections.Ground
import all ProjectiveSections.Interpolate
import all ProjectiveSections.Main
import all ProjectiveSections.Minimal
import all ProjectiveSections.Original
import all ProjectiveSections.Pair
import all ProjectiveSections.Rank
import all ProjectiveSections.Reduction
import all ProjectiveSections.Segre
import all ProjectiveSections.Survival
import all ProjectiveSections.Vary
import Lean

open Lean Elab Command

set_option maxHeartbeats 0
set_option format.width 1000000

-- Include private proofs, constructors and compiler-generated helpers.
run_cmd do
  let env ← getEnv
  let localMod := fun n => (`ProjectiveSections).isPrefixOf n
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
