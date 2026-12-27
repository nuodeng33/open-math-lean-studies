import SecondFiniteBiJetSound
import SecondFiniteBiJetBatch
import SecondFiniteBiJetDirectDiv
import SecondFiniteBiDirectDiv000
import SecondFiniteBiDirectDiv001
import SecondFiniteBiDirectDiv002
import SecondFiniteBiDirectDiv003
import SixthJetSlotOps
import SecondFiniteBiJetActualT1
import SecondFiniteBiDirectDiv004
import SecondFiniteBiDirectDiv005
import SecondFiniteBiDirectDiv006
import SecondFiniteBiJetActualT2
import SecondFiniteBiDirectDiv007
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`SecondFiniteBiJetSound, `SecondFiniteBiJetBatch, `SecondFiniteBiJetDirectDiv, `SecondFiniteBiDirectDiv000, `SecondFiniteBiDirectDiv001, `SecondFiniteBiDirectDiv002, `SecondFiniteBiDirectDiv003, `SixthJetSlotOps, `SecondFiniteBiJetActualT1, `SecondFiniteBiDirectDiv004, `SecondFiniteBiDirectDiv005, `SecondFiniteBiDirectDiv006, `SecondFiniteBiJetActualT2, `SecondFiniteBiDirectDiv007]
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
