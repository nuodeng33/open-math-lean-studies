import FirstPeakOcticLabelsFirstLargeB
import FirstPeakOcticLabelsGap
import FirstPeakOcticMidExpand
import FirstPeakSixMixedRead
import FirstPeakSixSlopeRegular
import FirstPeakTenthVerticalMatch
import FirstPeakTenthQuarticFrame
import FirstPeakTenthQuarticHigh
import FirstPeakThinSystem
import FirstPeakFifthTerminal
import FirstPeakSixAbove
import FirstPeakSixWide
import FirstPeakSixBalance
import FirstPeakSixFork
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`FirstPeakOcticLabelsFirstLargeB, `FirstPeakOcticLabelsGap, `FirstPeakOcticMidExpand, `FirstPeakSixMixedRead, `FirstPeakSixSlopeRegular, `FirstPeakTenthVerticalMatch, `FirstPeakTenthQuarticFrame, `FirstPeakTenthQuarticHigh, `FirstPeakThinSystem, `FirstPeakFifthTerminal, `FirstPeakSixAbove, `FirstPeakSixWide, `FirstPeakSixBalance, `FirstPeakSixFork]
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
