import FirstPeakPoleLayerLabels
import FirstPeakPoleLayerCheck1Memo0
import FirstPeakPoleLayerCheck1Memo1
import FirstPeakPoleLayerCheck1Memo2
import FirstPeakPoleLayerCheck2Memo0
import FirstPeakPoleLayerCheck2Memo1
import FirstPeakTenthQuarticRelations
import FirstPeakOcticRankHQCheckF2
import FirstPeakOcticRankHQCheckS1
import FirstPeakOcticRankHPRows
import FirstPeakOcticMidSupport
import FirstPeakOcticMiddleAdic
import FirstPeakTenthHeadRead
import FirstPeakTenthOrder
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`FirstPeakPoleLayerLabels, `FirstPeakPoleLayerCheck1Memo0, `FirstPeakPoleLayerCheck1Memo1, `FirstPeakPoleLayerCheck1Memo2, `FirstPeakPoleLayerCheck2Memo0, `FirstPeakPoleLayerCheck2Memo1, `FirstPeakTenthQuarticRelations, `FirstPeakOcticRankHQCheckF2, `FirstPeakOcticRankHQCheckS1, `FirstPeakOcticRankHPRows, `FirstPeakOcticMidSupport, `FirstPeakOcticMiddleAdic, `FirstPeakTenthHeadRead, `FirstPeakTenthOrder]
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
