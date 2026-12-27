import BReflection.NinthConsumeBatch14
import BReflection.NinthTable1
import BReflection.NinthConsumeBatch01
import BReflection.NinthConsumeBatch02
import BReflection.NinthConsumeBatch04
import BReflection.NinthConsumeBatch08
import BReflection.NinthConsumeBatch09
import BReflection.NinthConsumeBatch11
import BReflection.NinthCornerPins
import BReflection.NinthTable2
import BReflection.NinthTable3
import BReflection.NinthConsumeBatch07
import BReflection.NinthTable4
import BReflection.NinthTable5
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`BReflection.NinthConsumeBatch14, `BReflection.NinthTable1, `BReflection.NinthConsumeBatch01, `BReflection.NinthConsumeBatch02, `BReflection.NinthConsumeBatch04, `BReflection.NinthConsumeBatch08, `BReflection.NinthConsumeBatch09, `BReflection.NinthConsumeBatch11, `BReflection.NinthCornerPins, `BReflection.NinthTable2, `BReflection.NinthTable3, `BReflection.NinthConsumeBatch07, `BReflection.NinthTable4, `BReflection.NinthTable5]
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
