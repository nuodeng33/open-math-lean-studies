module
import all FirstNinthPK111.Group0013
import all FirstNinthPK111.Group0014
import all FirstNinthPK111.Group0015
import all FirstNinthPK111.Group0016
import all FirstNinthPK111.Group0017
import all FirstNinthPK111.Group0018
import all FirstNinthPK111.Group0019
import all FirstNinthPK111.Group0020
import all FirstNinthPK111.Group0021
import all FirstNinthPK111.Group0022
import all FirstNinthPK111.Group0023
import all FirstNinthPK111.Group0024
import all FirstNinthPK111.Group0025
import all FirstNinthPK111.Group0026
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`FirstNinthPK111.Group0013, `FirstNinthPK111.Group0014, `FirstNinthPK111.Group0015, `FirstNinthPK111.Group0016, `FirstNinthPK111.Group0017, `FirstNinthPK111.Group0018, `FirstNinthPK111.Group0019, `FirstNinthPK111.Group0020, `FirstNinthPK111.Group0021, `FirstNinthPK111.Group0022, `FirstNinthPK111.Group0023, `FirstNinthPK111.Group0024, `FirstNinthPK111.Group0025, `FirstNinthPK111.Group0026]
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
