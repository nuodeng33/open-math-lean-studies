import SecondFiniteChartLost8
import SecondFiniteChartNeitherSplit
import SecondFiniteChartNeitherBase11
import SecondFiniteChartPacked044
import SecondFiniteChartNeitherBase12
import SecondFiniteLostInputExtra
import SecondFiniteLostPureHigh
import SecondFiniteOneLostRankConsumer
import SecondFiniteSwapConsumer
import SecondFiniteActualLiftPriorities
import SecondFiniteActualPoleTwoCubicsAnyC
import SecondFiniteActualPoleVZero
import SecondFiniteActualPoleReciprocal
import SecondFiniteActualInverseResidue
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`SecondFiniteChartLost8, `SecondFiniteChartNeitherSplit, `SecondFiniteChartNeitherBase11, `SecondFiniteChartPacked044, `SecondFiniteChartNeitherBase12, `SecondFiniteLostInputExtra, `SecondFiniteLostPureHigh, `SecondFiniteOneLostRankConsumer, `SecondFiniteSwapConsumer, `SecondFiniteActualLiftPriorities, `SecondFiniteActualPoleTwoCubicsAnyC, `SecondFiniteActualPoleVZero, `SecondFiniteActualPoleReciprocal, `SecondFiniteActualInverseResidue]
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
