import FirstPoleTiedCellsNR02
import FirstPoleTiedCellsPR00
import FirstPoleTiedCellsPR01
import FirstPoleTiedCellsPR02
import FirstPoleTiedCellsPR03
import FirstPoleTiedCellsQR00
import FirstPoleTiedCellsQR01
import FirstPoleTiedCellsQR02
import FirstPoleTiedCellsQR03
import FirstPoleTiedCellsQG00
import FirstPoleTiedCellsQG01
import FirstPoleTiedCellsQG02
import FirstPoleTiedCellsQG03
import FirstPoleTiedTests
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`FirstPoleTiedCellsNR02, `FirstPoleTiedCellsPR00, `FirstPoleTiedCellsPR01, `FirstPoleTiedCellsPR02, `FirstPoleTiedCellsPR03, `FirstPoleTiedCellsQR00, `FirstPoleTiedCellsQR01, `FirstPoleTiedCellsQR02, `FirstPoleTiedCellsQR03, `FirstPoleTiedCellsQG00, `FirstPoleTiedCellsQG01, `FirstPoleTiedCellsQG02, `FirstPoleTiedCellsQG03, `FirstPoleTiedTests]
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
