module
import all NW252.Prepare
import all NW252.Original
import all NW252.Routes
import all NW252.Block0000
import all NW252.Block0001
import all NW252.Block0002
import all NW252.Block0003
import all NW252.Block0004
import all NW252.Block0005
import all NW252.Block0006
import all NW252.Block0007
import all NW252.Block0008
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`NW252.Prepare, `NW252.Original, `NW252.Routes, `NW252.Block0000, `NW252.Block0001, `NW252.Block0002, `NW252.Block0003, `NW252.Block0004, `NW252.Block0005, `NW252.Block0006, `NW252.Block0007, `NW252.Block0008]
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
