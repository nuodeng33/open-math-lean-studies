module
import all NW252.Block0019
import all NW252.Block0020
import all NW252.Block0021
import all NW252.Block0022
import all NW252.Block0023
import all NW252.Block0024
import all NW252.Block0025
import all NW252.Block0026
import all NW252.Block0027
import all NW252.Block0028
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`NW252.Block0019, `NW252.Block0020, `NW252.Block0021, `NW252.Block0022, `NW252.Block0023, `NW252.Block0024, `NW252.Block0025, `NW252.Block0026, `NW252.Block0027, `NW252.Block0028]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless selected.contains mod do continue
    logInfo m!"MODULE {mod} {data.constants.size}"
    for info in data.constants do
      let name := info.name
      let axs ← collectAxioms name
      unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains ·) do
        throwError "unexpected axioms {name} {axs}"
      let line := (← findDeclarationRanges? name).map (·.selectionRange.pos.line)
      let row := Json.mkObj [
        ("module", toJson mod.toString), ("name", toJson name.toString),
        ("line", toJson line), ("theorem", toJson info.isTheorem),
        ("axioms", toJson (axs.map Name.toString))]
      logInfo m!"DECL {row.compress}"
      elabCommand (← `(#print axioms $(mkIdent name)))
