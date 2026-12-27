import BReflection.NinthConstantMap03
import BReflection.NinthConstantMap04
import BReflection.NinthConstantConsumers
import BReflection.NinthArchiveMap04
import BReflection.NinthConsumeBatch03
import BReflection.NinthArchiveMap03
import BReflection.NinthArchiveMap05
import BReflection.NinthConsumeBatch06
import BReflection.NinthConsumeBatch10
import BReflection.NinthConsumeBatch12
import BReflection.NinthConsumeBatch13
import BReflection.NinthConsumeSys109
import BReflection.NinthTable0
import BReflection.NinthConsumeBatch05
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`BReflection.NinthConstantMap03, `BReflection.NinthConstantMap04, `BReflection.NinthConstantConsumers, `BReflection.NinthArchiveMap04, `BReflection.NinthConsumeBatch03, `BReflection.NinthArchiveMap03, `BReflection.NinthArchiveMap05, `BReflection.NinthConsumeBatch06, `BReflection.NinthConsumeBatch10, `BReflection.NinthConsumeBatch12, `BReflection.NinthConsumeBatch13, `BReflection.NinthConsumeSys109, `BReflection.NinthTable0, `BReflection.NinthConsumeBatch05]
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
