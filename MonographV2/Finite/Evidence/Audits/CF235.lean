module
import all CF235.Original
import all CF235.Block0000
import all CF235.Block0001
import all CF235.Block0002
import all CF235.Block0003
import all CF235.Block0004
import all CF235.Block0005
import all CF235.Block0006
import all CF235.Block0007
import all CF235.Block0008
import all CF235.Block0009
import all CF235.Block0010
import all CF235.Block0011
import all CF235.Block0012
import all CF235.Block0013
import all CF235.Block0014
import all CF235.Block0015
import all CF235.Block0016
import all CF235.Final
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`CF235.Original, `CF235.Block0000, `CF235.Block0001, `CF235.Block0002, `CF235.Block0003, `CF235.Block0004, `CF235.Block0005, `CF235.Block0006, `CF235.Block0007, `CF235.Block0008, `CF235.Block0009, `CF235.Block0010, `CF235.Block0011, `CF235.Block0012, `CF235.Block0013, `CF235.Block0014, `CF235.Block0015, `CF235.Block0016, `CF235.Final]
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
