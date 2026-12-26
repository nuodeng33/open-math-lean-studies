import Ch4.Singular
import Ch4.RegularCoordinates
import Ch4.RegularLower
import Ch4.Fixed
import Ch4.Regular
import Ch4.Sharp
import Ch4.BFinite
import Ch4.Reciprocal
import Ch4.Bounds
import Ch4.Projected
import Ch4.Uniform
import Ch4.ShortFactor
import Ch4.SixRows
import Ch4.Dense
import Ch4.DropSphere
import Ch4.Projective
import Ch4.DropPlanes
import StructureCompetition.SemiGeometry
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let targets : Array String := #["Ch4.Singular", "Ch4.RegularCoordinates", "Ch4.RegularLower", "Ch4.Fixed", "Ch4.Regular", "Ch4.Sharp", "Ch4.BFinite", "Ch4.Reciprocal", "Ch4.Bounds", "Ch4.Projected", "Ch4.Uniform", "Ch4.ShortFactor", "Ch4.SixRows", "Ch4.Dense", "Ch4.DropSphere", "Ch4.Projective", "Ch4.DropPlanes", "StructureCompetition.SemiGeometry"]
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
