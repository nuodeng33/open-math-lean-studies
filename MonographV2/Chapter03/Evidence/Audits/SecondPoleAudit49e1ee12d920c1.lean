import SecondPoleLinkPeakDirectionPanelPins03
import SecondPoleLinkPeakDirectionPanelPins05
import SecondPoleLinkPeakDirectionPanelPins08
import SecondPoleLinkPeakDirectionClassify
import SecondPoleLinkPeakDirectionExclude
import SecondPoleLinkPeakDirectionStage10
import SecondPoleLinkPeakDispLow
import SecondPoleLinkPeakDispHigh
import SecondPoleLinkPeakLowerFront
import SecondPoleLinkShiftDominance
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`SecondPoleLinkPeakDirectionPanelPins03, `SecondPoleLinkPeakDirectionPanelPins05, `SecondPoleLinkPeakDirectionPanelPins08, `SecondPoleLinkPeakDirectionClassify, `SecondPoleLinkPeakDirectionExclude, `SecondPoleLinkPeakDirectionStage10, `SecondPoleLinkPeakDispLow, `SecondPoleLinkPeakDispHigh, `SecondPoleLinkPeakLowerFront, `SecondPoleLinkShiftDominance]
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
