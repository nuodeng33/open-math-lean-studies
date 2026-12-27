import FirstPeakOcticRankHPTable11
import FirstPeakOcticRankHPTable13
import FirstPeakOcticRankHPTable15
import FirstPeakOcticRankHPTable17
import FirstPeakOcticRankHPTable14
import FirstPeakOcticRankHPTable16
import FirstPeakOcticRankHPTable18
import FirstPeakOcticRankHPTable20
import FirstPeakOcticRankHPTable19
import FirstPeakOcticRankHPTable21
import FirstPeakOcticRankHPTable23
import FirstPeakOcticRankHPTable25
import FirstPeakOcticRankHPTable22
import FirstPeakOcticRankHPTable24
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`FirstPeakOcticRankHPTable11, `FirstPeakOcticRankHPTable13, `FirstPeakOcticRankHPTable15, `FirstPeakOcticRankHPTable17, `FirstPeakOcticRankHPTable14, `FirstPeakOcticRankHPTable16, `FirstPeakOcticRankHPTable18, `FirstPeakOcticRankHPTable20, `FirstPeakOcticRankHPTable19, `FirstPeakOcticRankHPTable21, `FirstPeakOcticRankHPTable23, `FirstPeakOcticRankHPTable25, `FirstPeakOcticRankHPTable22, `FirstPeakOcticRankHPTable24]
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
