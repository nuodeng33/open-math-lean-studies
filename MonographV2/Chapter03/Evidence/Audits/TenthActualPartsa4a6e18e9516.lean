import BReflection.TenthGSecondAxisData
import BReflection.TenthGSecondAxisPlace
import BReflection.AdicPriority
import BReflection.NinthPhysicalNorm
import BReflection.TenthGPhysical
import BReflection.TenthGPrepare
import BReflection.TenthGSecondActual
import BReflection.TenthGConstantMap01
import BReflection.TenthGConstantConsumers
import BReflection.TenthGArchiveMap02
import BReflection.TenthGConsumeBatch06
import BReflection.TenthGConsumeBatch08
import BReflection.TenthGArchiveMap03
import BReflection.TenthGConsumeBatch13
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`BReflection.TenthGSecondAxisData, `BReflection.TenthGSecondAxisPlace, `BReflection.AdicPriority, `BReflection.NinthPhysicalNorm, `BReflection.TenthGPhysical, `BReflection.TenthGPrepare, `BReflection.TenthGSecondActual, `BReflection.TenthGConstantMap01, `BReflection.TenthGConstantConsumers, `BReflection.TenthGArchiveMap02, `BReflection.TenthGConsumeBatch06, `BReflection.TenthGConsumeBatch08, `BReflection.TenthGArchiveMap03, `BReflection.TenthGConsumeBatch13]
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
