module
import all NW226.Prepare
import all NW226.Original
import all NW226.Routes
import all NW226.Block0000
import all NW226.Block0001
import all NW226.Block0002
import all NW226.Block0003
import all NW226.Block0004
import all NW226.Block0005
import all NW226.Block0006
import all NW226.Block0007
import all NW226.Block0008
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`NW226.Prepare, `NW226.Original, `NW226.Routes, `NW226.Block0000, `NW226.Block0001, `NW226.Block0002, `NW226.Block0003, `NW226.Block0004, `NW226.Block0005, `NW226.Block0006, `NW226.Block0007, `NW226.Block0008]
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
