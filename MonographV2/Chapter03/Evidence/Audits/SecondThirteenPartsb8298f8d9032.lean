module
import all FirstPoleTiedSide260
import all FirstPoleTiedSide262Unit00
import all FirstPoleTiedSide262Unit01
import all FirstPoleTiedSide262
import all FirstPoleTiedSide270
import all FirstPoleTiedSide295Unit00
import all FirstPoleTiedSide295
import all FirstPoleTiedSide300Unit00
import all FirstPoleTiedSide300Unit01
import all FirstPoleTiedSide300Unit02
import all FirstPoleTiedSide300
import all SecondActualBoundarySmall
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`FirstPoleTiedSide260, `FirstPoleTiedSide262Unit00, `FirstPoleTiedSide262Unit01, `FirstPoleTiedSide262, `FirstPoleTiedSide270, `FirstPoleTiedSide295Unit00, `FirstPoleTiedSide295, `FirstPoleTiedSide300Unit00, `FirstPoleTiedSide300Unit01, `FirstPoleTiedSide300Unit02, `FirstPoleTiedSide300, `SecondActualBoundarySmall]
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
