module
import all FirstNinthPK144.Original
import all FirstNinthPK144.Block0000
import all FirstNinthPK144.Block0001
import all FirstNinthPK144.Block0002
import all FirstNinthPK144.Block0003
import all FirstNinthPK144.Block0004
import all FirstNinthPK144.Block0005
import all FirstNinthPK144.Block0006
import all FirstNinthPK144.Block0007
import all FirstNinthPK144.Block0008
import all FirstNinthPK144.Block0009
import all FirstNinthPK144.Block0010
import all FirstNinthPK144.Block0011
import all FirstNinthPK144.Block0012
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`FirstNinthPK144.Original, `FirstNinthPK144.Block0000, `FirstNinthPK144.Block0001, `FirstNinthPK144.Block0002, `FirstNinthPK144.Block0003, `FirstNinthPK144.Block0004, `FirstNinthPK144.Block0005, `FirstNinthPK144.Block0006, `FirstNinthPK144.Block0007, `FirstNinthPK144.Block0008, `FirstNinthPK144.Block0009, `FirstNinthPK144.Block0010, `FirstNinthPK144.Block0011, `FirstNinthPK144.Block0012]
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
