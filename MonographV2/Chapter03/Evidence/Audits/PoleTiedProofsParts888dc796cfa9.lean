import FirstPoleTiedSlopeAU
import FirstPoleTiedPoleLink
import FirstPoleTiedPoleDet
import FirstPoleTiedPoleEval
import FirstPoleTiedCriterion
import FirstPoleTiedAlpha
import FirstPoleTiedFrame
import FirstPoleTiedCompress
import FirstPoleTiedRowOps
import FirstPoleTiedEmit
import FirstPoleTiedCentralRows
import FirstPoleTiedCentralLower
import FirstPoleTiedCentralRead
import FirstPoleTiedCentralUpper
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`FirstPoleTiedSlopeAU, `FirstPoleTiedPoleLink, `FirstPoleTiedPoleDet, `FirstPoleTiedPoleEval, `FirstPoleTiedCriterion, `FirstPoleTiedAlpha, `FirstPoleTiedFrame, `FirstPoleTiedCompress, `FirstPoleTiedRowOps, `FirstPoleTiedEmit, `FirstPoleTiedCentralRows, `FirstPoleTiedCentralLower, `FirstPoleTiedCentralRead, `FirstPoleTiedCentralUpper]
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
