import FirstPoleTiedCellsNX00
import FirstPoleTiedCellsNX01
import FirstPoleTiedCellsNX02
import FirstPoleTiedCloseNA
import FirstPoleTiedCellsNX03
import FirstPoleTiedCloseNF
import FirstPoleTiedCloseNS
import FirstPoleTiedCellsPX00
import FirstPoleTiedClosePD
import FirstPoleTiedCellsPX01
import FirstPoleTiedCellsPX02
import FirstPoleTiedClosePX
import FirstPoleTiedClosePT
import FirstPoleTiedCellsQX00
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`FirstPoleTiedCellsNX00, `FirstPoleTiedCellsNX01, `FirstPoleTiedCellsNX02, `FirstPoleTiedCloseNA, `FirstPoleTiedCellsNX03, `FirstPoleTiedCloseNF, `FirstPoleTiedCloseNS, `FirstPoleTiedCellsPX00, `FirstPoleTiedClosePD, `FirstPoleTiedCellsPX01, `FirstPoleTiedCellsPX02, `FirstPoleTiedClosePX, `FirstPoleTiedClosePT, `FirstPoleTiedCellsQX00]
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
