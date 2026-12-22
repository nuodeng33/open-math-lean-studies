module

import all Legacy4371
import all MatrixCertificates.Degree30Tools
import all MatrixCertificates.Interval
import all MatrixCertificates.IntervalBounds
import all MatrixCertificates.IntervalRoot
import all MatrixCertificates.MultiplicationChart
import all MatrixCertificates.MultiplicationChartDimension
import all MatrixCertificates.MultiplicationLocal
import all MatrixCertificates.MultiplicationPivotCount
import all MatrixCertificates.MultiplicationRank32Coefficients
import all MatrixCertificates.MultiplicationRank32Model
import all MatrixCertificates.MultiplicationThirty
import all MatrixCertificates.MultiplicationThirtyData
import all MatrixCertificates.MultiplicationThirtyModel
import all MatrixCertificates.MultiplicationThirtyRel
import all MatrixCertificates.MultiplicationThirtyRoot
import Lean

open Lean Elab Command

set_option maxHeartbeats 0
set_option format.width 1000000

-- Include private proofs, constructors and compiler-generated helpers.
run_cmd do
  let env ← getEnv
  let localMod := fun n => (`MatrixCertificates).isPrefixOf n || n == `Legacy4371
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless localMod mod do continue
    logInfo m!"MODULE {mod} {data.constants.size}"
    for info in data.constants do
      let name := info.name
      let axs ← collectAxioms name
      unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains ·) do
        throwError "unexpected axioms: {name} {axs}"
      let deps := info.getUsedConstantsAsSet.toList.filter fun c =>
        match env.getModuleIdxFor? c with
        | some i => localMod env.header.moduleNames[i]!
        | none => false
      let line := (← findDeclarationRanges? name).map (·.selectionRange.pos.line)
      let row := Json.mkObj [
        ("module", toJson mod.toString), ("name", toJson name.toString),
        ("line", toJson line), ("theorem", toJson info.isTheorem),
        ("axioms", toJson (axs.map Name.toString)),
        ("uses", toJson ((deps.mergeSort Name.lt).map Name.toString))]
      logInfo m!"DECL {row.compress}"
      elabCommand (← `(#print axioms $(mkIdent name)))
