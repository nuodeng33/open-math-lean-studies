import BReflection.TenthGTable0
import BReflection.TenthGConsumeBatch01
import BReflection.TenthGConsumeBatch02
import BReflection.TenthGConsumeBatch07
import BReflection.TenthGConsumeBatch09
import BReflection.TenthGConsumeBatch12
import BReflection.TenthGTable1
import BReflection.TenthGConsumeBatch03
import BReflection.TenthGConsumeSys155
import BReflection.TenthGTable2
import BReflection.TenthGCornerPin
import BReflection.TenthGConsumeSys158
import BReflection.TenthGConsumeSys162
import BReflection.TenthGCornerPins
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`BReflection.TenthGTable0, `BReflection.TenthGConsumeBatch01, `BReflection.TenthGConsumeBatch02, `BReflection.TenthGConsumeBatch07, `BReflection.TenthGConsumeBatch09, `BReflection.TenthGConsumeBatch12, `BReflection.TenthGTable1, `BReflection.TenthGConsumeBatch03, `BReflection.TenthGConsumeSys155, `BReflection.TenthGTable2, `BReflection.TenthGCornerPin, `BReflection.TenthGConsumeSys158, `BReflection.TenthGConsumeSys162, `BReflection.TenthGCornerPins]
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
