import FirstPoleTiedTestA
import FirstPoleTiedTestB
import FirstPoleTiedCellsNC00
import FirstPoleTiedCellsNC01
import FirstPoleTiedCellsPC00
import FirstPoleTiedCellsPC01
import FirstPoleTiedCellsQC00
import FirstPoleTiedCellsQC01
import FirstPoleTiedCellsQC02
import FirstPoleTiedCellsQC03
import FirstPoleTiedCellsQC04
import FirstPoleTiedCellsQC05
import FirstPoleTiedCellsNR00
import FirstPoleTiedCellsNR01
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`FirstPoleTiedTestA, `FirstPoleTiedTestB, `FirstPoleTiedCellsNC00, `FirstPoleTiedCellsNC01, `FirstPoleTiedCellsPC00, `FirstPoleTiedCellsPC01, `FirstPoleTiedCellsQC00, `FirstPoleTiedCellsQC01, `FirstPoleTiedCellsQC02, `FirstPoleTiedCellsQC03, `FirstPoleTiedCellsQC04, `FirstPoleTiedCellsQC05, `FirstPoleTiedCellsNR00, `FirstPoleTiedCellsNR01]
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
