module
import all CF275.Block0022
import all CF275.Block0023
import all CF275.Block0024P00
import all CF275.Block0024P01
import all CF275.Block0024P02
import all CF275.Block0024
import all CF275.Block0025
import all CF275.Block0026
import all CF275.Block0027
import all CF275.Block0028
import all CF275.Final
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`CF275.Block0022, `CF275.Block0023, `CF275.Block0024P00, `CF275.Block0024P01, `CF275.Block0024P02, `CF275.Block0024, `CF275.Block0025, `CF275.Block0026, `CF275.Block0027, `CF275.Block0028, `CF275.Final]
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
