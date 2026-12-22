module

import all ShiftProfiles.Anchored
import all ShiftProfiles.Approx
import all ShiftProfiles.Assign
import all ShiftProfiles.Branch
import all ShiftProfiles.Ceiling
import all ShiftProfiles.Choice
import all ShiftProfiles.Convex
import all ShiftProfiles.Eventually
import all ShiftProfiles.Exceptional
import all ShiftProfiles.Finite
import all ShiftProfiles.FirstPair
import all ShiftProfiles.Fit
import all ShiftProfiles.Frame
import all ShiftProfiles.Geometric
import all ShiftProfiles.Increment
import all ShiftProfiles.Ladder
import all ShiftProfiles.Last
import all ShiftProfiles.Limits
import all ShiftProfiles.Main
import all ShiftProfiles.Obstruction
import all ShiftProfiles.Potential
import all ShiftProfiles.Prefix
import all ShiftProfiles.Pressure
import all ShiftProfiles.Profit
import all ShiftProfiles.Response
import all ShiftProfiles.Rounding
import all ShiftProfiles.Rows
import all ShiftProfiles.Score
import all ShiftProfiles.Shift
import all ShiftProfiles.Slots
import all ShiftProfiles.Split
import all ShiftProfiles.Terminal
import all ShiftProfiles.Transfer
import all ShiftProfiles.Trim
import all ShiftProfiles.Uniform
import Lean

open Lean Elab Command

set_option maxHeartbeats 0
set_option format.width 1000000

-- Include private proofs, constructors and compiler-generated helpers.
run_cmd do
  let env ← getEnv
  let localMod := fun n => (`ShiftProfiles).isPrefixOf n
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
