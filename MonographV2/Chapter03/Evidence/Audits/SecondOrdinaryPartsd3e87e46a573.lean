import SecondFiniteBiDirectDiv020
import SecondFiniteBiDirectDiv021
import SecondFiniteBiJetExpr
import SecondFiniteBiJetActualLow
import SecondFiniteBiDirectDiv016
import SecondFiniteBiDirectDiv017
import SecondFiniteBiJetActualHigh
import SecondFiniteBiJetExtract
import SecondFiniteBiJetCoeff
import SecondFiniteBiJetErase
import SecondFiniteBiJetLiteralInputs
import SecondFiniteBiJetNormalizedLabels
import SecondFiniteBiJetRowCorrection
import SecondFiniteBiJetProjectedRows
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`SecondFiniteBiDirectDiv020, `SecondFiniteBiDirectDiv021, `SecondFiniteBiJetExpr, `SecondFiniteBiJetActualLow, `SecondFiniteBiDirectDiv016, `SecondFiniteBiDirectDiv017, `SecondFiniteBiJetActualHigh, `SecondFiniteBiJetExtract, `SecondFiniteBiJetCoeff, `SecondFiniteBiJetErase, `SecondFiniteBiJetLiteralInputs, `SecondFiniteBiJetNormalizedLabels, `SecondFiniteBiJetRowCorrection, `SecondFiniteBiJetProjectedRows]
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
