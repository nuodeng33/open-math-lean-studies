import FirstPoleHorizontalSmall
import FirstPoleHorizontalCases
import FirstPoleHorizontalMedium
import FirstPoleHorizontalComparable
import FirstPoleHorizontalDMain
import FirstPoleFreeThree
import FirstPoleHorizontalLabelsMap
import FirstPoleHorizontalOriginMap
import FirstPoleHorizontalLowMap
import FirstPoleHorizontalFormulaMap
import FirstPoleHorizontalFrameMap
import FirstPoleHorizontalSlotMap
import FirstPoleHorizontalQuotientMap
import FirstPoleHorizontalHighMap
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`FirstPoleHorizontalSmall, `FirstPoleHorizontalCases, `FirstPoleHorizontalMedium, `FirstPoleHorizontalComparable, `FirstPoleHorizontalDMain, `FirstPoleFreeThree, `FirstPoleHorizontalLabelsMap, `FirstPoleHorizontalOriginMap, `FirstPoleHorizontalLowMap, `FirstPoleHorizontalFormulaMap, `FirstPoleHorizontalFrameMap, `FirstPoleHorizontalSlotMap, `FirstPoleHorizontalQuotientMap, `FirstPoleHorizontalHighMap]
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
