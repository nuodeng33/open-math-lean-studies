module
import all FirstNinthPK111.Group0027
import all FirstNinthPK111.Group0028
import all FirstNinthPK111.Group0029
import all FirstNinthPK111.Group0030
import all FirstNinthPK111.Group0031
import all FirstNinthPK111.Group0032
import all FirstNinthPK111.Group0033
import all FirstNinthPK111.Group0034
import all FirstNinthPK111.Group0035
import all FirstNinthPK111.Group0036
import all FirstNinthPK111.Final
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`FirstNinthPK111.Group0027, `FirstNinthPK111.Group0028, `FirstNinthPK111.Group0029, `FirstNinthPK111.Group0030, `FirstNinthPK111.Group0031, `FirstNinthPK111.Group0032, `FirstNinthPK111.Group0033, `FirstNinthPK111.Group0034, `FirstNinthPK111.Group0035, `FirstNinthPK111.Group0036, `FirstNinthPK111.Final]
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
