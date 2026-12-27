import FirstPoleWideCounts
import FirstPoleWideFront
import FirstPoleFreeFrame
import FirstPoleWideRowThree
import FirstPoleWideMixedB
import FirstPoleWideThin
import FirstPoleWideAlgebraic
import FirstPoleWideData
import FirstPoleWideLogic
import FirstPoleWideRowUpper
import FirstPoleWideSupport
import FirstPoleWideBasis
import FirstPoleWideFactors
import FirstPoleWideMeasure
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`FirstPoleWideCounts, `FirstPoleWideFront, `FirstPoleFreeFrame, `FirstPoleWideRowThree, `FirstPoleWideMixedB, `FirstPoleWideThin, `FirstPoleWideAlgebraic, `FirstPoleWideData, `FirstPoleWideLogic, `FirstPoleWideRowUpper, `FirstPoleWideSupport, `FirstPoleWideBasis, `FirstPoleWideFactors, `FirstPoleWideMeasure]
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
