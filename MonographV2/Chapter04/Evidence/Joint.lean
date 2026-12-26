import Ch4.TrueCharts
import Ch4.Alternatives
import Ch4.Triple
import Ch4.PolynomialAvoid
import Ch4.Cone
import Ch4.Maximum
import Ch4.Comparison
import Prop47ActualClosedOutput
import Prop47ActualWireOutput
import Ch4.Projection
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let targets : Array String := #["Ch4.TrueCharts", "Ch4.Alternatives", "Ch4.Triple", "Ch4.PolynomialAvoid", "Ch4.Cone", "Ch4.Maximum", "Ch4.Comparison", "Prop47ActualClosedOutput", "Prop47ActualWireOutput", "Ch4.Projection"]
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
