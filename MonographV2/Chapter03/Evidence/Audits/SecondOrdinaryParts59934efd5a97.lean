import SecondFiniteActualVZeroResidue
import SecondFiniteActualPolarBundle
import SecondFiniteChartLost10
import SecondFiniteNeitherPureRow
import SecondFiniteNeitherLostRankConsumer
import SecondFiniteChartPacked001
import SecondFiniteChartPacked002
import SecondFiniteChartPacked003
import SecondFiniteChartPacked004
import SecondFiniteChart0Actual
import SecondFiniteChart0InputBridge
import SecondFiniteActualChart0Exclusion
import SecondFiniteChartPacked005
import SecondFiniteChartPacked006
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`SecondFiniteActualVZeroResidue, `SecondFiniteActualPolarBundle, `SecondFiniteChartLost10, `SecondFiniteNeitherPureRow, `SecondFiniteNeitherLostRankConsumer, `SecondFiniteChartPacked001, `SecondFiniteChartPacked002, `SecondFiniteChartPacked003, `SecondFiniteChartPacked004, `SecondFiniteChart0Actual, `SecondFiniteChart0InputBridge, `SecondFiniteActualChart0Exclusion, `SecondFiniteChartPacked005, `SecondFiniteChartPacked006]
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
