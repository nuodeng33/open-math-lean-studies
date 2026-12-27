import FirstPoleTiedPivotS
import FirstPoleTiedLevelsR
import FirstPoleTiedFacesR
import FirstPoleTiedPivotR
import FirstPoleTiedXGate
import FirstPoleTiedTerminalRow0
import FirstPoleTiedTerminalRow1
import FirstPoleTiedTerminalRow2
import FirstPoleTiedTerminalRow3
import FirstPoleTiedTerminalRow4
import FirstPoleTiedTerminalRow5
import FirstPoleTiedTerminalJoin
import FirstPoleTiedTerminalForm0
import FirstPoleTiedTerminalForm1
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`FirstPoleTiedPivotS, `FirstPoleTiedLevelsR, `FirstPoleTiedFacesR, `FirstPoleTiedPivotR, `FirstPoleTiedXGate, `FirstPoleTiedTerminalRow0, `FirstPoleTiedTerminalRow1, `FirstPoleTiedTerminalRow2, `FirstPoleTiedTerminalRow3, `FirstPoleTiedTerminalRow4, `FirstPoleTiedTerminalRow5, `FirstPoleTiedTerminalJoin, `FirstPoleTiedTerminalForm0, `FirstPoleTiedTerminalForm1]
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
