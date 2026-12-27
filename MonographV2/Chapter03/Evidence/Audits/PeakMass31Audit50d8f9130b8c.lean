import FirstPeakPoleLayerProgramRead
import FirstPeakOcticPairedRoofRead
import FirstPeakSixEntrance
import FirstPeakSixFiniteFirst
import FirstPeakSixTestX
import FirstPeakPoleLayerConstraints
import FirstPeakOcticRankHQCheckE2
import FirstPeakMass31
import FirstPeakOcticPairedRoofEnd
import FirstPeakOcticRankHPCheckE4
import FirstPeakOcticRankHPCheckF3
import FirstPeakOcticRankHPCheckH1
import FirstPeakOcticRankHPCheckS0
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`FirstPeakPoleLayerProgramRead, `FirstPeakOcticPairedRoofRead, `FirstPeakSixEntrance, `FirstPeakSixFiniteFirst, `FirstPeakSixTestX, `FirstPeakPoleLayerConstraints, `FirstPeakOcticRankHQCheckE2, `FirstPeakMass31, `FirstPeakOcticPairedRoofEnd, `FirstPeakOcticRankHPCheckE4, `FirstPeakOcticRankHPCheckF3, `FirstPeakOcticRankHPCheckH1, `FirstPeakOcticRankHPCheckS0]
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
