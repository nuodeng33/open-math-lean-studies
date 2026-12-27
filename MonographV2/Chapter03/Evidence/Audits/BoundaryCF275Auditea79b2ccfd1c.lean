module
import all CF275.Original
import all CF275.Block0000P00
import all CF275.Block0000
import all CF275.Block0001
import all CF275.Block0002
import all CF275.Block0003
import all CF275.Block0004
import all CF275.Block0005
import all CF275.Block0006
import all CF275.Block0007
import all CF275.Block0008
import all CF275.Block0009
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`CF275.Original, `CF275.Block0000P00, `CF275.Block0000, `CF275.Block0001, `CF275.Block0002, `CF275.Block0003, `CF275.Block0004, `CF275.Block0005, `CF275.Block0006, `CF275.Block0007, `CF275.Block0008, `CF275.Block0009]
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
