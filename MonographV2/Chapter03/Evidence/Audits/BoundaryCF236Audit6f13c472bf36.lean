module
import all CF236.Block0011
import all CF236.Block0012
import all CF236.Block0013
import all CF236.Block0014
import all CF236.Block0015
import all CF236.Block0016
import all CF236.Block0017
import all CF236.Block0018
import all CF236.Block0019
import all CF236.Block0020
import all CF236.Block0021
import all CF236.Block0022
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`CF236.Block0011, `CF236.Block0012, `CF236.Block0013, `CF236.Block0014, `CF236.Block0015, `CF236.Block0016, `CF236.Block0017, `CF236.Block0018, `CF236.Block0019, `CF236.Block0020, `CF236.Block0021, `CF236.Block0022]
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
