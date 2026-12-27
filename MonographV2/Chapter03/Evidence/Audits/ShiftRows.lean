import ShiftLabel.Cross
import BReflection.TransferBase64Soundness
import SixthRatJetSound
import SixthRatJetNaturality
import ShiftLabel.Coeff
import SecondFiniteIdealCertificate
import ShiftLabel.Rows
import ShiftLabel.Reduction7
import ShiftLabel.Reduction8
import ShiftLabel.Reduction9
import ShiftLabel.Reduction10
import ShiftLabel.Reduction13
import ShiftLabel.Reduction16
import ShiftLabel.Reduced
import ShiftLabel.Group0
import ShiftLabel.Group10
import ShiftLabel.Group3
import ShiftLabel.Group7
import ShiftLabel.Necessary
import ShiftLabel.Special
import ShiftLabel.Obstruction
import ShiftLabel.PoleHead
import ShiftLabel.Pole
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`ShiftLabel.Cross, `BReflection.TransferBase64Soundness, `SixthRatJetSound, `SixthRatJetNaturality, `ShiftLabel.Coeff, `SecondFiniteIdealCertificate, `ShiftLabel.Rows, `ShiftLabel.Reduction7, `ShiftLabel.Reduction8, `ShiftLabel.Reduction9, `ShiftLabel.Reduction10, `ShiftLabel.Reduction13, `ShiftLabel.Reduction16, `ShiftLabel.Reduced, `ShiftLabel.Group0, `ShiftLabel.Group10, `ShiftLabel.Group3, `ShiftLabel.Group7, `ShiftLabel.Necessary, `ShiftLabel.Special, `ShiftLabel.Obstruction, `ShiftLabel.PoleHead, `ShiftLabel.Pole]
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
