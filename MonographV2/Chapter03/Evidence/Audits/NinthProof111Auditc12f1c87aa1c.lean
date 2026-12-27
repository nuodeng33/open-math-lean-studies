module
import all FirstNinthPK111.Original
import all FirstNinthPK111.Group0000
import all FirstNinthPK111.Group0001
import all FirstNinthPK111.Group0002
import all FirstNinthPK111.Group0003
import all FirstNinthPK111.Group0004
import all FirstNinthPK111.Group0005
import all FirstNinthPK111.Group0006
import all FirstNinthPK111.Group0007
import all FirstNinthPK111.Group0008
import all FirstNinthPK111.Group0009
import all FirstNinthPK111.Group0010
import all FirstNinthPK111.Group0011
import all FirstNinthPK111.Group0012
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`FirstNinthPK111.Original, `FirstNinthPK111.Group0000, `FirstNinthPK111.Group0001, `FirstNinthPK111.Group0002, `FirstNinthPK111.Group0003, `FirstNinthPK111.Group0004, `FirstNinthPK111.Group0005, `FirstNinthPK111.Group0006, `FirstNinthPK111.Group0007, `FirstNinthPK111.Group0008, `FirstNinthPK111.Group0009, `FirstNinthPK111.Group0010, `FirstNinthPK111.Group0011, `FirstNinthPK111.Group0012]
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
