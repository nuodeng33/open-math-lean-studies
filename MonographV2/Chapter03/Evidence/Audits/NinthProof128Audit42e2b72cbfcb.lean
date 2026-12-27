module
import all FirstNinthPK128.Block0027
import all FirstNinthPK128.Block0028
import all FirstNinthPK128.Block0029
import all FirstNinthPK128.Block0030
import all FirstNinthPK128.Block0031
import all FirstNinthPK128.Block0032
import all FirstNinthPK128.Block0033
import all FirstNinthPK128.Block0034
import all FirstNinthPK128.Block0035
import all FirstNinthPK128.Block0036
import all FirstNinthPK128.Block0037
import all FirstNinthPK128.Block0038
import all FirstNinthPK128.Block0039
import all FirstNinthPK128.Block0040
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`FirstNinthPK128.Block0027, `FirstNinthPK128.Block0028, `FirstNinthPK128.Block0029, `FirstNinthPK128.Block0030, `FirstNinthPK128.Block0031, `FirstNinthPK128.Block0032, `FirstNinthPK128.Block0033, `FirstNinthPK128.Block0034, `FirstNinthPK128.Block0035, `FirstNinthPK128.Block0036, `FirstNinthPK128.Block0037, `FirstNinthPK128.Block0038, `FirstNinthPK128.Block0039, `FirstNinthPK128.Block0040]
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
