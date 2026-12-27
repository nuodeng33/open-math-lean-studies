import SecondFiniteBiJetRowConsumer
import SecondFiniteChartBatch000
import SecondFiniteChartPacked012
import SecondFiniteChartPacked032
import SecondFiniteChartPacked033
import SecondFiniteChartLost5
import SecondFiniteChartPacked041
import SecondFiniteChartPacked042
import SecondFiniteChartLost9
import SecondFiniteLostInputRows
import SecondFinitePriorityScales
import SecondFiniteConstantPoleBounds
import SecondFiniteActualConstantPoleBounds
import SecondFiniteActualChartCoordinates
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`SecondFiniteBiJetRowConsumer, `SecondFiniteChartBatch000, `SecondFiniteChartPacked012, `SecondFiniteChartPacked032, `SecondFiniteChartPacked033, `SecondFiniteChartLost5, `SecondFiniteChartPacked041, `SecondFiniteChartPacked042, `SecondFiniteChartLost9, `SecondFiniteLostInputRows, `SecondFinitePriorityScales, `SecondFiniteConstantPoleBounds, `SecondFiniteActualConstantPoleBounds, `SecondFiniteActualChartCoordinates]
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
