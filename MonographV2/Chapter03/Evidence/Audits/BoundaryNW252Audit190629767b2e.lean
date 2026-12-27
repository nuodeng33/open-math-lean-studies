module
import all NW252.Block0029
import all NW252.Block0030
import all NW252.Block0031
import all NW252.Block0032
import all NW252.Block0033
import all NW252.Block0034
import all NW252.Block0035
import all NW252.Block0036
import all NW252.Block0037
import all NW252.Block0038
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`NW252.Block0029, `NW252.Block0030, `NW252.Block0031, `NW252.Block0032, `NW252.Block0033, `NW252.Block0034, `NW252.Block0035, `NW252.Block0036, `NW252.Block0037, `NW252.Block0038]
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
