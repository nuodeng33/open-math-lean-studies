module

import all TaperedConstruction.Advance
import all TaperedConstruction.AllDirections
import all TaperedConstruction.Available
import all TaperedConstruction.BaseValues
import all TaperedConstruction.Block
import all TaperedConstruction.Bounds
import all TaperedConstruction.Budget
import all TaperedConstruction.Build
import all TaperedConstruction.Cells
import all TaperedConstruction.Columns
import all TaperedConstruction.Degree
import all TaperedConstruction.Directions
import all TaperedConstruction.Fit
import all TaperedConstruction.Forward
import all TaperedConstruction.Gates
import all TaperedConstruction.Geometry
import all TaperedConstruction.Layer
import all TaperedConstruction.Layout
import all TaperedConstruction.Limits
import all TaperedConstruction.Main
import all TaperedConstruction.Mass
import all TaperedConstruction.Overhead
import all TaperedConstruction.Pack
import all TaperedConstruction.Powers
import all TaperedConstruction.Prefix
import all TaperedConstruction.Produce
import all TaperedConstruction.Rank
import all TaperedConstruction.Readout
import all TaperedConstruction.Ready
import all TaperedConstruction.Realize
import all TaperedConstruction.Request
import all TaperedConstruction.Round
import all TaperedConstruction.Row
import all TaperedConstruction.Rows
import all TaperedConstruction.Series
import all TaperedConstruction.Subtraction
import all TaperedConstruction.Tail
import all TaperedConstruction.Through
import all TaperedConstruction.Tools
import all TaperedConstruction.Upper
import all TaperedConstruction.Variation
import all TaperedConstruction.Widths
import all TaperedConstruction.Window
import Lean

open Lean Elab Command

set_option maxHeartbeats 0
set_option format.width 1000000

-- Include private proofs, constructors and compiler-generated helpers.
run_cmd do
  let env ← getEnv
  let localMod := fun n => (`TaperedConstruction).isPrefixOf n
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
