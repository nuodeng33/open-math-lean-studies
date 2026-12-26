module
import all PairBBound.Change
import all PairBBound.Charts
import all PairBBound.Displacement
import all PairBBound.Large
import all PairBBound.LargeSolve
import all PairBBound.Linear
import all PairBBound.Mixed
import all PairBBound.Projection
import all PairBBound.Reciprocal
import all PairBBound.Residual
import all PairBBound.Scaled
import all PairBBound.Shear
import all PairBBound.Small
import all PairBBound.Wedge
import all PairBSmooth.Control
import all PairBSmooth.Distance
import all PairBSmooth.Lower
import all PairBSmooth.Matrix
import all PairBSmooth.Obstruction
import all PairBSmooth.Recover
import all PairBSmooth.Render
import all PairBSmooth.Rows
import all PairBSmooth.Upper
import all PairBSmooth.Visible
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let targets : Array String := #["PairBBound.Change", "PairBBound.Charts", "PairBBound.Displacement", "PairBBound.Large", "PairBBound.LargeSolve", "PairBBound.Linear", "PairBBound.Mixed", "PairBBound.Projection", "PairBBound.Reciprocal", "PairBBound.Residual", "PairBBound.Scaled", "PairBBound.Shear", "PairBBound.Small", "PairBBound.Wedge", "PairBSmooth.Control", "PairBSmooth.Distance", "PairBSmooth.Lower", "PairBSmooth.Matrix", "PairBSmooth.Obstruction", "PairBSmooth.Recover", "PairBSmooth.Render", "PairBSmooth.Rows", "PairBSmooth.Upper", "PairBSmooth.Visible"]
  let mut found := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless targets.contains mod.toString do continue
    found := found + 1
    logInfo m!"MODULE {mod} {data.constants.size}"
    for info in data.constants do
      let name := info.name
      let axs ← collectAxioms name
      unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains ·) do
        throwError "unexpected axioms: {name} {axs}"
      let row := Json.mkObj [
        ("module", toJson mod.toString), ("name", toJson name.toString),
        ("theorem", toJson info.isTheorem),
        ("axioms", toJson (axs.map Name.toString))]
      logInfo m!"DECL {row.compress}"
      elabCommand (← `(#print axioms $(mkIdent name)))
  unless found == targets.size do throwError "missing imports: {found} of {targets.size}"
