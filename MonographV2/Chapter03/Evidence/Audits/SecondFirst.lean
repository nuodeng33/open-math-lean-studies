import BReflection.TransferBase64Soundness
import SixthRatJetSound
import SecondFiniteIdealCertificate
import SecondFiniteChart22Data
import SecondFiniteChart22Checks0
import SecondFiniteChart22Checks1
import SecondFiniteChart22Checks2
import SecondFiniteChart22Checks3
import SecondFiniteIdealBatch
import SecondFinitePackedRat
import SecondFiniteChartPacked031
import SecondFiniteChartPacked046
import SecondFiniteChartPacked054
import SixthRatJetLiteral
import SecondFinitePivotCertificate
import QuarterRankGeometry
import SixthRatSparse
import SecondFiniteChartRank
import SecondFiniteChartSupport
import SixthRatJetNaturality
import SecondFiniteChartResidual
import SecondFiniteChartResidualDigits
import SecondFiniteBiChartScalarModel
import SecondFiniteConstantChart18
import SecondFiniteLostProjection
import SecondFiniteLostProjectionRows
import SecondFiniteLostProjectionCoordinates
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`BReflection.TransferBase64Soundness, `SixthRatJetSound, `SecondFiniteIdealCertificate, `SecondFiniteChart22Data, `SecondFiniteChart22Checks0, `SecondFiniteChart22Checks1, `SecondFiniteChart22Checks2, `SecondFiniteChart22Checks3, `SecondFiniteIdealBatch, `SecondFinitePackedRat, `SecondFiniteChartPacked031, `SecondFiniteChartPacked046, `SecondFiniteChartPacked054, `SixthRatJetLiteral, `SecondFinitePivotCertificate, `QuarterRankGeometry, `SixthRatSparse, `SecondFiniteChartRank, `SecondFiniteChartSupport, `SixthRatJetNaturality, `SecondFiniteChartResidual, `SecondFiniteChartResidualDigits, `SecondFiniteBiChartScalarModel, `SecondFiniteConstantChart18, `SecondFiniteLostProjection, `SecondFiniteLostProjectionRows, `SecondFiniteLostProjectionCoordinates]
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
