module
import all FirstPoleTiedExtra001
import all FirstPoleTiedExtra029
import all FirstPoleTiedExtra031Unit00
import all FirstPoleTiedExtra031Unit01
import all FirstPoleTiedExtra031Unit02
import all FirstPoleTiedExtra031
import all FirstPoleTiedExtra033
import all FirstPoleTiedExtra035
import all FirstPoleTiedExtra042
import all FirstPoleTiedExtra053Unit00
import all FirstPoleTiedExtra053Unit01
import all FirstPoleTiedExtra053Unit02
import all FirstPoleTiedExtra053Unit03
import all FirstPoleTiedExtra053Unit04
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`FirstPoleTiedExtra001, `FirstPoleTiedExtra029, `FirstPoleTiedExtra031Unit00, `FirstPoleTiedExtra031Unit01, `FirstPoleTiedExtra031Unit02, `FirstPoleTiedExtra031, `FirstPoleTiedExtra033, `FirstPoleTiedExtra035, `FirstPoleTiedExtra042, `FirstPoleTiedExtra053Unit00, `FirstPoleTiedExtra053Unit01, `FirstPoleTiedExtra053Unit02, `FirstPoleTiedExtra053Unit03, `FirstPoleTiedExtra053Unit04]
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
