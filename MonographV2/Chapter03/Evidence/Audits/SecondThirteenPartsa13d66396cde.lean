module
import all FirstPoleTiedSide194
import all FirstPoleTiedSide211
import all FirstPoleTiedSide213
import all FirstPoleTiedSide215
import all FirstPoleTiedSide218
import all FirstPoleTiedSide223Unit00
import all FirstPoleTiedSide223Unit01
import all FirstPoleTiedSide223Unit02
import all FirstPoleTiedSide223Unit03
import all FirstPoleTiedSide223Unit04
import all FirstPoleTiedSide223Unit05
import all FirstPoleTiedSide223
import all FirstPoleTiedSide231
import all FirstPoleTiedSide247
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`FirstPoleTiedSide194, `FirstPoleTiedSide211, `FirstPoleTiedSide213, `FirstPoleTiedSide215, `FirstPoleTiedSide218, `FirstPoleTiedSide223Unit00, `FirstPoleTiedSide223Unit01, `FirstPoleTiedSide223Unit02, `FirstPoleTiedSide223Unit03, `FirstPoleTiedSide223Unit04, `FirstPoleTiedSide223Unit05, `FirstPoleTiedSide223, `FirstPoleTiedSide231, `FirstPoleTiedSide247]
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
