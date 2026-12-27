import BReflection.NinthTableDef
import BReflection.NinthArchiveMap01
import BReflection.NinthArchiveMap02
import FirstNinthSix
import BReflection.NinthRowsSection
import BReflection.NinthRowsDivision
import BReflection.NinthRowsCoefficients
import BReflection.NinthChartPrepare
import BReflection.NinthRFData
import BReflection.NinthRFInitial
import BReflection.NinthRFPlace
import BReflection.NinthRFActual
import BReflection.NinthConstantMap01
import BReflection.NinthConstantMap02
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`BReflection.NinthTableDef, `BReflection.NinthArchiveMap01, `BReflection.NinthArchiveMap02, `FirstNinthSix, `BReflection.NinthRowsSection, `BReflection.NinthRowsDivision, `BReflection.NinthRowsCoefficients, `BReflection.NinthChartPrepare, `BReflection.NinthRFData, `BReflection.NinthRFInitial, `BReflection.NinthRFPlace, `BReflection.NinthRFActual, `BReflection.NinthConstantMap01, `BReflection.NinthConstantMap02]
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
