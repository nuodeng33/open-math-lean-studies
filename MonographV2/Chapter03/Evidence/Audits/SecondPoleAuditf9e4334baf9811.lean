import SecondPoleLinkConstantSlots
import SecondPoleLinkConstantInfinity
import SecondPoleLinkConstantCompare
import SecondPoleLinkSteepEnd
import SecondPoleLinkEscape
import SecondPoleLinkJetDataLift
import SecondPoleLinkJetPairCore
import SecondPoleLinkJetPairUpper
import SecondPoleLinkJetPair
import SecondPoleLinkPeakExtraEightGrowth
import SecondPoleLinkPeakExtraEightProduct
import SecondPoleLinkPeakExtraEightRates
import SecondPoleLinkPeakExtraFinalView3
import SecondPoleLinkShiftCuts
import SecondPoleLinkShiftDifference
import SecondPoleLinkShiftSystem
import SecondPoleLinkShiftMatch
import SecondPoleLinkShiftFinish
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`SecondPoleLinkConstantSlots, `SecondPoleLinkConstantInfinity, `SecondPoleLinkConstantCompare, `SecondPoleLinkSteepEnd, `SecondPoleLinkEscape, `SecondPoleLinkJetDataLift, `SecondPoleLinkJetPairCore, `SecondPoleLinkJetPairUpper, `SecondPoleLinkJetPair, `SecondPoleLinkPeakExtraEightGrowth, `SecondPoleLinkPeakExtraEightProduct, `SecondPoleLinkPeakExtraEightRates, `SecondPoleLinkPeakExtraFinalView3, `SecondPoleLinkShiftCuts, `SecondPoleLinkShiftDifference, `SecondPoleLinkShiftSystem, `SecondPoleLinkShiftMatch, `SecondPoleLinkShiftFinish]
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
