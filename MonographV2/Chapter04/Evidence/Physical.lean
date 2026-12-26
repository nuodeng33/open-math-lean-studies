import Ch4.LiteralSphere
import Ch4.FiniteHistory
import Ch4.DeletePairs
import Prop47FrameCoreCompatibility
import DropUnion.ACPolynomialFlags
import Prop47ActualDiskBoundary
import Prop47ActualSphereFiber
import Prop47ActualGaugeReadout
import Prop47ActualFrame32Homeo
import Prop47ActualDiskFrameLift
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let targets : Array String := #["Ch4.LiteralSphere", "Ch4.FiniteHistory", "Ch4.DeletePairs", "Prop47FrameCoreCompatibility", "DropUnion.ACPolynomialFlags", "Prop47ActualDiskBoundary", "Prop47ActualSphereFiber", "Prop47ActualGaugeReadout", "Prop47ActualFrame32Homeo", "Prop47ActualDiskFrameLift"]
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
