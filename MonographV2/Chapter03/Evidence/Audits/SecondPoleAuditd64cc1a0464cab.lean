import SecondPoleLinkConstantOne
import SecondPoleLinkFarHeads
import SecondPoleLinkFarFrame
import SecondPoleLinkFarRead
import SecondPoleLinkFarMixed
import SecondPoleLinkFarSystem
import SecondPoleLinkFarSlope
import SecondPoleLinkFarDeep
import SecondPoleLinkDeepStrong
import SecondPoleLinkFarCollapse
import SecondPoleLinkFarInput
import SecondPoleLinkFarSquare
import SecondPoleLinkFarIntercept
import SecondPoleLinkFinite
import SecondPoleLinkJetHeads
import SecondPoleLinkJetTower
import SecondPoleLinkJetHighActual
import SecondPoleLinkJetMath
import SecondPoleLinkJetUnit
import SecondPoleLinkNearFrame
import SecondPoleLinkNearInputs
import SecondPoleLinkNearEnd
import SecondPoleLinkShift
import SecondPoleLinkRegions
import SecondPoleLinkShiftField
import SecondPoleLinkShiftPair
import SecondPoleLinkShiftRange
import SecondPoleLinkShiftSix
import SecondPoleLinkSquareGenerated
import SecondPoleLinkSquareRecover
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`SecondPoleLinkConstantOne, `SecondPoleLinkFarHeads, `SecondPoleLinkFarFrame, `SecondPoleLinkFarRead, `SecondPoleLinkFarMixed, `SecondPoleLinkFarSystem, `SecondPoleLinkFarSlope, `SecondPoleLinkFarDeep, `SecondPoleLinkDeepStrong, `SecondPoleLinkFarCollapse, `SecondPoleLinkFarInput, `SecondPoleLinkFarSquare, `SecondPoleLinkFarIntercept, `SecondPoleLinkFinite, `SecondPoleLinkJetHeads, `SecondPoleLinkJetTower, `SecondPoleLinkJetHighActual, `SecondPoleLinkJetMath, `SecondPoleLinkJetUnit, `SecondPoleLinkNearFrame, `SecondPoleLinkNearInputs, `SecondPoleLinkNearEnd, `SecondPoleLinkShift, `SecondPoleLinkRegions, `SecondPoleLinkShiftField, `SecondPoleLinkShiftPair, `SecondPoleLinkShiftRange, `SecondPoleLinkShiftSix, `SecondPoleLinkSquareGenerated, `SecondPoleLinkSquareRecover]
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
