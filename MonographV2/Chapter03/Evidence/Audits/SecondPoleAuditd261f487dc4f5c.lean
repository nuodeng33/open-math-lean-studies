import SecondPoleLinkPeakExtraHighFive
import SecondPoleLinkPeakLinear
import SecondPoleLinkPeakMiddleCenter
import SecondPoleLinkPeakWideSign
import SecondPoleLinkPeakWideFrame
import SecondPoleLinkPeakWindowTop
import SecondPoleLinkShiftFold
import SecondPoleLinkShiftAssemble
import SecondPoleLinkShiftDirection
import SecondPoleLinkShiftReadLateral
import SecondPoleLinkShiftReadMiddle
import SecondPoleLinkShiftReadMixed
import SecondPoleLinkShiftReadSmall
import SecondPoleLinkShiftRecipeLarge
import SecondPoleLinkShiftRecipeSmall
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`SecondPoleLinkPeakExtraHighFive, `SecondPoleLinkPeakLinear, `SecondPoleLinkPeakMiddleCenter, `SecondPoleLinkPeakWideSign, `SecondPoleLinkPeakWideFrame, `SecondPoleLinkPeakWindowTop, `SecondPoleLinkShiftFold, `SecondPoleLinkShiftAssemble, `SecondPoleLinkShiftDirection, `SecondPoleLinkShiftReadLateral, `SecondPoleLinkShiftReadMiddle, `SecondPoleLinkShiftReadMixed, `SecondPoleLinkShiftReadSmall, `SecondPoleLinkShiftRecipeLarge, `SecondPoleLinkShiftRecipeSmall]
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
