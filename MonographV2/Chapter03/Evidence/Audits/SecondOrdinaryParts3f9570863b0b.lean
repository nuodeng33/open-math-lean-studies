import SecondFiniteBiDirectDiv008
import SecondFiniteBiDirectDiv009
import SecondFiniteBiJetActualT3
import SecondFiniteBiDirectDiv010
import SecondFiniteBiDirectDiv011
import SecondFiniteBiJetActualT4
import SecondFiniteBiDirectDiv012
import SecondFiniteBiDirectDiv013
import SecondFiniteBiJetActualT5
import SecondFiniteBiDirectDiv014
import SecondFiniteBiDirectDiv015
import SecondFiniteBiJetActualT6
import SecondFiniteBiDirectDiv018
import SecondFiniteBiDirectDiv019
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`SecondFiniteBiDirectDiv008, `SecondFiniteBiDirectDiv009, `SecondFiniteBiJetActualT3, `SecondFiniteBiDirectDiv010, `SecondFiniteBiDirectDiv011, `SecondFiniteBiJetActualT4, `SecondFiniteBiDirectDiv012, `SecondFiniteBiDirectDiv013, `SecondFiniteBiJetActualT5, `SecondFiniteBiDirectDiv014, `SecondFiniteBiDirectDiv015, `SecondFiniteBiJetActualT6, `SecondFiniteBiDirectDiv018, `SecondFiniteBiDirectDiv019]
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
