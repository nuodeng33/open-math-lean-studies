import FirstPeakOcticSeven
import FirstPeakOcticDeficit
import FirstPeakPoleLayerCoordinates
import FirstPeakOcticFinite
import FirstPeakTenthVerticalCert6
import FirstPeakTenthVerticalCert7
import FirstPeakTenthVerticalCert8
import FirstPeakOcticRankHPCheckA0
import FirstPeakOcticRankHPCheckE0
import FirstPeakOcticRankHPCheckE2
import FirstPeakOcticRankHPCheckF1
import FirstPeakOcticRankHQCheckF0
import FirstPeakTenthVerticalLift
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`FirstPeakOcticSeven, `FirstPeakOcticDeficit, `FirstPeakPoleLayerCoordinates, `FirstPeakOcticFinite, `FirstPeakTenthVerticalCert6, `FirstPeakTenthVerticalCert7, `FirstPeakTenthVerticalCert8, `FirstPeakOcticRankHPCheckA0, `FirstPeakOcticRankHPCheckE0, `FirstPeakOcticRankHPCheckE2, `FirstPeakOcticRankHPCheckF1, `FirstPeakOcticRankHQCheckF0, `FirstPeakTenthVerticalLift]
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
