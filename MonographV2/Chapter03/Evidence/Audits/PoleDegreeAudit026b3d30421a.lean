import FirstPolePencil
import FirstRank.Transport
import PrimeSignField
import FirstRank.Local
import FirstRank.Finite
import FirstRank.Mass
import FirstPoleTest
import FirstPolePhysical
import FirstPoleWeight
import FirstPoleResidual
import FirstPoleRetained
import FirstPoleHeight
import QuarterRankChartTwo
import QuarterRankFixedField
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`FirstPolePencil, `FirstRank.Transport, `PrimeSignField, `FirstRank.Local, `FirstRank.Finite, `FirstRank.Mass, `FirstPoleTest, `FirstPolePhysical, `FirstPoleWeight, `FirstPoleResidual, `FirstPoleRetained, `FirstPoleHeight, `QuarterRankChartTwo, `QuarterRankFixedField]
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
