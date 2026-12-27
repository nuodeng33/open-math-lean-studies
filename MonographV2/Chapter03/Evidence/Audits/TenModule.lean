module
import all BBoxes.Common
import all TenB.Chart
import all TenB.Neg
import all TenB.Wire
import all TenB.Cube
import all TenB.Count
import all BBoxes.Box0Base
import all BBoxes.Box0Rows00
import all BBoxes.Box0Rows03
import all BBoxes.Box0Rows06
import all BBoxes.Box0Rows09
import all BBoxes.Box0Rows12
import all BBoxes.Box0Rows15
import all BBoxes.Box0Rows18
import all BBoxes.Box0Rows21
import all BBoxes.Box0Rows24
import all BBoxes.Box0Rows27
import all BBoxes.Box0Rows30
import all BBoxes.Box0
import all BBoxes.Box1Base
import all BBoxes.Box1Rows00
import all BBoxes.Box1Rows03
import all BBoxes.Box1Rows06
import all BBoxes.Box1Rows09
import all BBoxes.Box1Rows12
import all BBoxes.Box1Rows15
import all BBoxes.Box1Rows18
import all BBoxes.Box1Rows21
import all BBoxes.Box1Rows24
import all BBoxes.Box1Rows27
import all BBoxes.Box1Rows30
import all BBoxes.Box1
import all BBoxes.Box3Base
import all BBoxes.Box3Rows00
import all BBoxes.Box3Rows03
import all BBoxes.Box3Rows06
import all BBoxes.Box3Rows09
import all BBoxes.Box3Rows12
import all BBoxes.Box3Rows15
import all BBoxes.Box3Rows18
import all BBoxes.Box3Rows21
import all BBoxes.Box3Rows24
import all BBoxes.Box3Rows27
import all BBoxes.Box3Rows30
import all BBoxes.Box3
import all BBoxes.Box5Base
import all BBoxes.Box5Rows00
import all BBoxes.Box5Rows03
import all BBoxes.Box5Rows06
import all BBoxes.Box5Rows09
import all BBoxes.Box5Rows12
import all BBoxes.Box5Rows15
import all BBoxes.Box5Rows18
import all BBoxes.Box5Rows21
import all BBoxes.Box5Rows24
import all BBoxes.Box5Rows27
import all BBoxes.Box5Rows30
import all BBoxes.Box5
import all BBoxes.Box7Base
import all BBoxes.Box7Rows00
import all BBoxes.Box7Rows03
import all BBoxes.Box7Rows06
import all BBoxes.Box7Rows09
import all BBoxes.Box7Rows12
import all BBoxes.Box7Rows15
import all BBoxes.Box7Rows18
import all BBoxes.Box7Rows21
import all BBoxes.Box7Rows24
import all BBoxes.Box7Rows27
import all BBoxes.Box7Rows30
import all BBoxes.Box7
import all TenB.Main
import all TenB.Published
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`BBoxes.Common, `TenB.Chart, `TenB.Neg, `TenB.Wire, `TenB.Cube, `TenB.Count, `BBoxes.Box0Base, `BBoxes.Box0Rows00, `BBoxes.Box0Rows03, `BBoxes.Box0Rows06, `BBoxes.Box0Rows09, `BBoxes.Box0Rows12, `BBoxes.Box0Rows15, `BBoxes.Box0Rows18, `BBoxes.Box0Rows21, `BBoxes.Box0Rows24, `BBoxes.Box0Rows27, `BBoxes.Box0Rows30, `BBoxes.Box0, `BBoxes.Box1Base, `BBoxes.Box1Rows00, `BBoxes.Box1Rows03, `BBoxes.Box1Rows06, `BBoxes.Box1Rows09, `BBoxes.Box1Rows12, `BBoxes.Box1Rows15, `BBoxes.Box1Rows18, `BBoxes.Box1Rows21, `BBoxes.Box1Rows24, `BBoxes.Box1Rows27, `BBoxes.Box1Rows30, `BBoxes.Box1, `BBoxes.Box3Base, `BBoxes.Box3Rows00, `BBoxes.Box3Rows03, `BBoxes.Box3Rows06, `BBoxes.Box3Rows09, `BBoxes.Box3Rows12, `BBoxes.Box3Rows15, `BBoxes.Box3Rows18, `BBoxes.Box3Rows21, `BBoxes.Box3Rows24, `BBoxes.Box3Rows27, `BBoxes.Box3Rows30, `BBoxes.Box3, `BBoxes.Box5Base, `BBoxes.Box5Rows00, `BBoxes.Box5Rows03, `BBoxes.Box5Rows06, `BBoxes.Box5Rows09, `BBoxes.Box5Rows12, `BBoxes.Box5Rows15, `BBoxes.Box5Rows18, `BBoxes.Box5Rows21, `BBoxes.Box5Rows24, `BBoxes.Box5Rows27, `BBoxes.Box5Rows30, `BBoxes.Box5, `BBoxes.Box7Base, `BBoxes.Box7Rows00, `BBoxes.Box7Rows03, `BBoxes.Box7Rows06, `BBoxes.Box7Rows09, `BBoxes.Box7Rows12, `BBoxes.Box7Rows15, `BBoxes.Box7Rows18, `BBoxes.Box7Rows21, `BBoxes.Box7Rows24, `BBoxes.Box7Rows27, `BBoxes.Box7Rows30, `BBoxes.Box7, `TenB.Main, `TenB.Published]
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
