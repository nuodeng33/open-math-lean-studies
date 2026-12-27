import SecondPoleLinkBackward
import SecondPoleLinkBackwardLow
import SecondPoleLinkBackwardSolve
import SecondPoleLinkBackwardRest
import SecondPoleLinkTenReduction
import SecondPoleLinkTenLabels
import SecondPoleLinkCubicScalar
import SecondPoleLinkCubicInput
import SecondPoleLinkTenInputs
import SecondPoleLinkLowProjection
import SecondPoleLinkCubicProjection
import SecondPoleLinkTerminalTight
import SecondPoleLinkTerminalFifth
import SecondPoleLinkTerminalThird
import SecondPoleLinkReduction
import SecondPoleLinkColumnProject
import SecondPoleLinkColumnA
import SecondPoleLinkColumnB
import SecondPoleLinkLostHigh
import SecondPoleLinkConstant
import SecondPoleLinkDualHeads
import SecondPoleLinkJetClear
import SecondPoleLinkJetLinear
import SecondPoleLinkVertRead
import SecondPoleLinkVert
import SecondPoleLinkJoint
import SecondPoleLinkNear
import SecondPoleLinkNearSlope
import SecondPoleLinkNearMixed
import SecondPoleLinkNearLimits
import SecondPoleLinkNearGrade
import SecondPoleLinkNearPair
import SecondPoleLinkNearWeight
import SecondPoleLinkOrdinary
import SecondPoleLinkSourceRank
import SecondPoleLinkSingleRank
import SecondPoleLinkSteep
import SecondPoleLinkWeightedGrade
import SecondPoleLinkWeightedLabel
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`SecondPoleLinkBackward, `SecondPoleLinkBackwardLow, `SecondPoleLinkBackwardSolve, `SecondPoleLinkBackwardRest, `SecondPoleLinkTenReduction, `SecondPoleLinkTenLabels, `SecondPoleLinkCubicScalar, `SecondPoleLinkCubicInput, `SecondPoleLinkTenInputs, `SecondPoleLinkLowProjection, `SecondPoleLinkCubicProjection, `SecondPoleLinkTerminalTight, `SecondPoleLinkTerminalFifth, `SecondPoleLinkTerminalThird, `SecondPoleLinkReduction, `SecondPoleLinkColumnProject, `SecondPoleLinkColumnA, `SecondPoleLinkColumnB, `SecondPoleLinkLostHigh, `SecondPoleLinkConstant, `SecondPoleLinkDualHeads, `SecondPoleLinkJetClear, `SecondPoleLinkJetLinear, `SecondPoleLinkVertRead, `SecondPoleLinkVert, `SecondPoleLinkJoint, `SecondPoleLinkNear, `SecondPoleLinkNearSlope, `SecondPoleLinkNearMixed, `SecondPoleLinkNearLimits, `SecondPoleLinkNearGrade, `SecondPoleLinkNearPair, `SecondPoleLinkNearWeight, `SecondPoleLinkOrdinary, `SecondPoleLinkSourceRank, `SecondPoleLinkSingleRank, `SecondPoleLinkSteep, `SecondPoleLinkWeightedGrade, `SecondPoleLinkWeightedLabel]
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
