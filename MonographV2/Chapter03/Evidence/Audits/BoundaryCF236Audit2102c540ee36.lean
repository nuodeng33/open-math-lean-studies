module
import all CF236.Original
import all CF236.Block0000
import all CF236.Block0001
import all CF236.Block0002
import all CF236.Block0003
import all CF236.Block0004
import all CF236.Block0005
import all CF236.Block0006
import all CF236.Block0007
import all CF236.Block0008
import all CF236.Block0009
import all CF236.Block0010
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`CF236.Original, `CF236.Block0000, `CF236.Block0001, `CF236.Block0002, `CF236.Block0003, `CF236.Block0004, `CF236.Block0005, `CF236.Block0006, `CF236.Block0007, `CF236.Block0008, `CF236.Block0009, `CF236.Block0010]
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
