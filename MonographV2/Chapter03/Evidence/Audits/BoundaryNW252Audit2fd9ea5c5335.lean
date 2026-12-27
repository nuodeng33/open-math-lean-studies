module
import all NW252.Block0009
import all NW252.Block0010
import all NW252.Block0011
import all NW252.Block0012
import all NW252.Block0013
import all NW252.Block0014
import all NW252.Block0015
import all NW252.Block0016
import all NW252.Block0017
import all NW252.Block0018
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`NW252.Block0009, `NW252.Block0010, `NW252.Block0011, `NW252.Block0012, `NW252.Block0013, `NW252.Block0014, `NW252.Block0015, `NW252.Block0016, `NW252.Block0017, `NW252.Block0018]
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
