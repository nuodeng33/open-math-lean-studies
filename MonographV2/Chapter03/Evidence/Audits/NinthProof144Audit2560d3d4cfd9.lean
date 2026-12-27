module
import all FirstNinthPK144.Block0013
import all FirstNinthPK144.Block0014
import all FirstNinthPK144.Block0015
import all FirstNinthPK144.Block0016
import all FirstNinthPK144.Block0017
import all FirstNinthPK144.Block0018
import all FirstNinthPK144.Block0019
import all FirstNinthPK144.Block0020
import all FirstNinthPK144.Block0021
import all FirstNinthPK144.Block0022
import all FirstNinthPK144.Block0023
import all FirstNinthPK144.Block0024
import all FirstNinthPK144.Block0025
import all FirstNinthPK144.Block0026
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`FirstNinthPK144.Block0013, `FirstNinthPK144.Block0014, `FirstNinthPK144.Block0015, `FirstNinthPK144.Block0016, `FirstNinthPK144.Block0017, `FirstNinthPK144.Block0018, `FirstNinthPK144.Block0019, `FirstNinthPK144.Block0020, `FirstNinthPK144.Block0021, `FirstNinthPK144.Block0022, `FirstNinthPK144.Block0023, `FirstNinthPK144.Block0024, `FirstNinthPK144.Block0025, `FirstNinthPK144.Block0026]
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
