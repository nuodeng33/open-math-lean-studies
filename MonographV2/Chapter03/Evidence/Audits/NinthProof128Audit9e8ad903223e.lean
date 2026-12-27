module
import all FirstNinthPK128.Block0013
import all FirstNinthPK128.Block0014
import all FirstNinthPK128.Block0015
import all FirstNinthPK128.Block0016
import all FirstNinthPK128.Block0017
import all FirstNinthPK128.Block0018
import all FirstNinthPK128.Block0019
import all FirstNinthPK128.Block0020
import all FirstNinthPK128.Block0021
import all FirstNinthPK128.Block0022
import all FirstNinthPK128.Block0023
import all FirstNinthPK128.Block0024
import all FirstNinthPK128.Block0025
import all FirstNinthPK128.Block0026
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`FirstNinthPK128.Block0013, `FirstNinthPK128.Block0014, `FirstNinthPK128.Block0015, `FirstNinthPK128.Block0016, `FirstNinthPK128.Block0017, `FirstNinthPK128.Block0018, `FirstNinthPK128.Block0019, `FirstNinthPK128.Block0020, `FirstNinthPK128.Block0021, `FirstNinthPK128.Block0022, `FirstNinthPK128.Block0023, `FirstNinthPK128.Block0024, `FirstNinthPK128.Block0025, `FirstNinthPK128.Block0026]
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
