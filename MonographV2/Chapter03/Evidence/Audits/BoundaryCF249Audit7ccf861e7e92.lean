module
import all CF249.Block0011
import all CF249.Block0012
import all CF249.Block0013
import all CF249.Block0014
import all CF249.Block0015
import all CF249.Block0016
import all CF249.Block0017
import all CF249.Block0018
import all CF249.Block0019
import all CF249.Block0020
import all CF249.Block0021
import all CF249.Block0022
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`CF249.Block0011, `CF249.Block0012, `CF249.Block0013, `CF249.Block0014, `CF249.Block0015, `CF249.Block0016, `CF249.Block0017, `CF249.Block0018, `CF249.Block0019, `CF249.Block0020, `CF249.Block0021, `CF249.Block0022]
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
