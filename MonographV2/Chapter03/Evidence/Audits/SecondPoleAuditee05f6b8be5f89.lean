import SecondPoleLinkPeakDirectionRowAgreement
import SecondPoleLinkPeakDirectionCParts
import SecondPoleLinkPeakDirectionRRatios
import SecondPoleLinkPeakDirectionCResolve
import SecondPoleLinkPeakDirectionCMatrix
import SecondPoleLinkPeakDirectionCDone
import SecondPoleLinkPeakDirectionCorners
import SecondPoleLinkPeakDirectionRPrior
import SecondPoleLinkPeakDirectionRResidue
import SecondPoleLinkPeakDirectionRScalar
import SecondPoleLinkPeakDirectionRUnits
import SecondPoleLinkPeakDirectionRDone
import SecondPoleLinkPeakDirectionTRows
import SecondPoleLinkPeakDirectionShiftBounds
import SecondPoleLinkPeakDirectionStage6
import SecondPoleLinkPeakDirectionTLimit
import SecondPoleLinkPeakDirectionXPair
import SecondPoleLinkPeakDirectionXDone
import SecondPoleLinkPeakDirectionSection
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`SecondPoleLinkPeakDirectionRowAgreement, `SecondPoleLinkPeakDirectionCParts, `SecondPoleLinkPeakDirectionRRatios, `SecondPoleLinkPeakDirectionCResolve, `SecondPoleLinkPeakDirectionCMatrix, `SecondPoleLinkPeakDirectionCDone, `SecondPoleLinkPeakDirectionCorners, `SecondPoleLinkPeakDirectionRPrior, `SecondPoleLinkPeakDirectionRResidue, `SecondPoleLinkPeakDirectionRScalar, `SecondPoleLinkPeakDirectionRUnits, `SecondPoleLinkPeakDirectionRDone, `SecondPoleLinkPeakDirectionTRows, `SecondPoleLinkPeakDirectionShiftBounds, `SecondPoleLinkPeakDirectionStage6, `SecondPoleLinkPeakDirectionTLimit, `SecondPoleLinkPeakDirectionXPair, `SecondPoleLinkPeakDirectionXDone, `SecondPoleLinkPeakDirectionSection]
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
