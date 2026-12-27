import SecondFiniteSwapCore
import SecondFiniteSwapDigits
import SecondFiniteOriginalSwap
import SecondFiniteActualSRCoordinates
import SecondFiniteActualDirectionResiduePivots
import SecondFiniteChartPacked000
import SecondFiniteChartPacked034
import SecondFiniteChartLost6
import SecondFiniteChartPacked036
import SecondFiniteChartPacked037
import SecondFiniteChartLost7
import SecondFiniteChartPacked013
import SecondFiniteChartPacked039
import SecondFiniteChartPacked040
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`SecondFiniteSwapCore, `SecondFiniteSwapDigits, `SecondFiniteOriginalSwap, `SecondFiniteActualSRCoordinates, `SecondFiniteActualDirectionResiduePivots, `SecondFiniteChartPacked000, `SecondFiniteChartPacked034, `SecondFiniteChartLost6, `SecondFiniteChartPacked036, `SecondFiniteChartPacked037, `SecondFiniteChartLost7, `SecondFiniteChartPacked013, `SecondFiniteChartPacked039, `SecondFiniteChartPacked040]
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
