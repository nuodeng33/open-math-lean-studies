module
import all CF151.Original
import all CF151.Block0000
import all CF151.Block0001
import all CF151.Block0002
import all CF151.Block0003
import all CF151.Block0004
import all CF151.Block0005
import all CF151.Block0006
import all CF151.Block0007
import all CF151.Block0008
import all CF151.Block0009
import all CF151.Block0010
import all CF151.Block0011
import all CF151.Block0012
import all CF151.Block0013
import all CF151.Block0014
import all CF151.Block0015
import all CF151.Block0016
import all CF151.Block0017
import all CF151.Block0018
import all CF151.Block0019
import all CF151.Block0020
import all CF151.Block0021
import all CF151.Final
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`CF151.Original, `CF151.Block0000, `CF151.Block0001, `CF151.Block0002, `CF151.Block0003, `CF151.Block0004, `CF151.Block0005, `CF151.Block0006, `CF151.Block0007, `CF151.Block0008, `CF151.Block0009, `CF151.Block0010, `CF151.Block0011, `CF151.Block0012, `CF151.Block0013, `CF151.Block0014, `CF151.Block0015, `CF151.Block0016, `CF151.Block0017, `CF151.Block0018, `CF151.Block0019, `CF151.Block0020, `CF151.Block0021, `CF151.Final]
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
