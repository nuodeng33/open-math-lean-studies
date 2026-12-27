import FirstPeakOcticLift
import FirstPeakOcticRankHQCheckA0
import FirstPeakOcticRankHQCheckA1
import FirstPeakOcticRankHQCheckE0
import FirstPeakOcticRankHQCheckF1
import FirstPeakOcticRankHQCheckH0
import FirstPeakOcticRankHQCheckS0
import FirstPeakTenthTallColumn
import FirstPeakTenthTallEnd
import FirstPeakPoleLayerResponse
import FirstPeakPoleLayerProject
import FirstPeakPoleLayerObservation
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`FirstPeakOcticLift, `FirstPeakOcticRankHQCheckA0, `FirstPeakOcticRankHQCheckA1, `FirstPeakOcticRankHQCheckE0, `FirstPeakOcticRankHQCheckF1, `FirstPeakOcticRankHQCheckH0, `FirstPeakOcticRankHQCheckS0, `FirstPeakTenthTallColumn, `FirstPeakTenthTallEnd, `FirstPeakPoleLayerResponse, `FirstPeakPoleLayerProject, `FirstPeakPoleLayerObservation]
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
