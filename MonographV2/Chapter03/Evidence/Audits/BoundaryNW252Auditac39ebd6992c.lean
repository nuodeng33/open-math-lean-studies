module
import all NW252.Block0039
import all NW252.Block0040
import all NW252.Block0041
import all NW252.Block0042
import all NW252.Block0043
import all NW252.Block0044
import all NW252.Block0045
import all NW252.Block0046
import all NW252.Block0047
import all NW252.Block0048
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`NW252.Block0039, `NW252.Block0040, `NW252.Block0041, `NW252.Block0042, `NW252.Block0043, `NW252.Block0044, `NW252.Block0045, `NW252.Block0046, `NW252.Block0047, `NW252.Block0048]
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
