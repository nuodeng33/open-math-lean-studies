import BReflection.NinthRowsData
import BReflection.NinthTermsData
import BReflection.NinthTermsEval
import BReflection.NinthChartTerms
import BReflection.NinthPackedChart
import BReflection.TenthGRowsData
import BReflection.TenthGTermsData
import BReflection.NinthChartResidue
import BReflection.TenthGChart
import BReflection.TenthGArchiveMap01
import BReflection.TenthGTableDef
import FirstTenth151
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`BReflection.NinthRowsData, `BReflection.NinthTermsData, `BReflection.NinthTermsEval, `BReflection.NinthChartTerms, `BReflection.NinthPackedChart, `BReflection.TenthGRowsData, `BReflection.TenthGTermsData, `BReflection.NinthChartResidue, `BReflection.TenthGChart, `BReflection.TenthGArchiveMap01, `BReflection.TenthGTableDef, `FirstTenth151]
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
