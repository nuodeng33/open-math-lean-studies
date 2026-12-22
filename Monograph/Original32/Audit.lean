module

import all Original32.Imports
import all Original32.Twin
import all Original32.Rows
import Lean

open Lean Elab Command

set_option maxHeartbeats 0
set_option format.width 1000000

-- Include private proofs, constructors and compiler-generated helpers.
run_cmd do
  let env ← getEnv
  let expected : Array Name := #[
    `Extensions.MultiplicationMonomialRays,
    `Extensions.MultiplicationOpen,
    `Extensions.MultiplicationRank,
    `Extensions.MultiplicationUniversalQuery,
    `Generic32.Circuit,
    `Generic32.Degree32BBranchArithmetic,
    `Generic32.Degree32BGeneric,
    `Generic32.Degree32BLinear,
    `Generic32.Degree32BranchCoordinate,
    `Generic32.Degree32TwoBranches,
    `Generic32.Density,
    `Generic32.FivefoldBallNoSOS,
    `Generic32.FivefoldBallWitness,
    `Generic32.Guard,
    `Generic32.MultiplicationFivefold,
    `Generic32.MultiplicationFivefoldOcticGuard,
    `Generic32.MultiplicationFivefoldSOS,
    `Generic32.MultiplicationFivefoldSlice,
    `Generic32.MultiplicationGenericExact,
    `Generic32.MultiplicationOddFiber,
    `Generic32.MultiplicationRealFactorDescent,
    `Generic32.MultiplicationSwapParity,
    `Generic32.MultiplicationWireTranslation,
    `Generic32.Pivots,
    `Generic32.Recovery,
    `Generic32.Regular,
    `Generic32.RowChanges,
    `MatrixCertificates.Degree30Conclusion,
    `MatrixCertificates.Degree30Membership,
    `MatrixCertificates.Degree30Result,
    `MatrixCertificates.Degree30Tools,
    `MatrixCertificates.Degree31AmbientClosure,
    `MatrixCertificates.Degree31BoundaryChecks0,
    `MatrixCertificates.Degree31BoundaryChecks1,
    `MatrixCertificates.Degree31BoundaryChecks2,
    `MatrixCertificates.Degree31BoundaryChecks3,
    `MatrixCertificates.Degree31BoundaryCube,
    `MatrixCertificates.Degree31BoundaryData,
    `MatrixCertificates.Degree31Result,
    `MatrixCertificates.Degree32CubicChart,
    `MatrixCertificates.Degree32CubicChecks0,
    `MatrixCertificates.Degree32CubicChecks1,
    `MatrixCertificates.Degree32CubicChecks2,
    `MatrixCertificates.Degree32CubicChecks3,
    `MatrixCertificates.Degree32CubicData,
    `MatrixCertificates.Degree32CubicModel,
    `MatrixCertificates.Degree32CubicResult,
    `MatrixCertificates.Degree32EvenCert,
    `MatrixCertificates.Degree32EvenChart,
    `MatrixCertificates.Degree32EvenProgram,
    `MatrixCertificates.Degree32EvenResult,
    `MatrixCertificates.Degree32SevenCost,
    `MatrixCertificates.Interval,
    `MatrixCertificates.IntervalBounds,
    `MatrixCertificates.IntervalRoot,
    `MatrixCertificates.MultiplicationChart,
    `MatrixCertificates.MultiplicationChartDimension,
    `MatrixCertificates.MultiplicationChartDiscard,
    `MatrixCertificates.MultiplicationClassifyResult,
    `MatrixCertificates.MultiplicationClassifyStart,
    `MatrixCertificates.MultiplicationClassifyTree,
    `MatrixCertificates.MultiplicationCubicTail,
    `MatrixCertificates.MultiplicationDegree,
    `MatrixCertificates.MultiplicationDegree31Border,
    `MatrixCertificates.MultiplicationDepthSafety,
    `MatrixCertificates.MultiplicationDichotomy,
    `MatrixCertificates.MultiplicationDualEight,
    `MatrixCertificates.MultiplicationFinalists,
    `MatrixCertificates.MultiplicationHighStrip,
    `MatrixCertificates.MultiplicationHole,
    `MatrixCertificates.MultiplicationLocal,
    `MatrixCertificates.MultiplicationLower,
    `MatrixCertificates.MultiplicationNormalizedFactors,
    `MatrixCertificates.MultiplicationOcticBasis,
    `MatrixCertificates.MultiplicationOcticComplete,
    `MatrixCertificates.MultiplicationOcticSection,
    `MatrixCertificates.MultiplicationPivotCount,
    `MatrixCertificates.MultiplicationRank32Cert16,
    `MatrixCertificates.MultiplicationRank32Cert20,
    `MatrixCertificates.MultiplicationRank32Cert24,
    `MatrixCertificates.MultiplicationRank32Coefficients,
    `MatrixCertificates.MultiplicationRank32Membership,
    `MatrixCertificates.MultiplicationRank32Model,
    `MatrixCertificates.MultiplicationRank32Open,
    `MatrixCertificates.MultiplicationScaling,
    `MatrixCertificates.MultiplicationSmallTrees,
    `MatrixCertificates.MultiplicationSparseGate,
    `MatrixCertificates.MultiplicationSparseSymbolic,
    `MatrixCertificates.MultiplicationSpecialGate,
    `MatrixCertificates.MultiplicationSymbolicCharts,
    `MatrixCertificates.MultiplicationThirty,
    `MatrixCertificates.MultiplicationThirtyBounds,
    `MatrixCertificates.MultiplicationThirtyBounds0,
    `MatrixCertificates.MultiplicationThirtyBounds1,
    `MatrixCertificates.MultiplicationThirtyBounds2,
    `MatrixCertificates.MultiplicationThirtyBounds3,
    `MatrixCertificates.MultiplicationThirtyCertified,
    `MatrixCertificates.MultiplicationThirtyChecked,
    `MatrixCertificates.MultiplicationThirtyData,
    `MatrixCertificates.MultiplicationThirtyModel,
    `MatrixCertificates.MultiplicationThirtyRel,
    `MatrixCertificates.MultiplicationThirtyRoot,
    `MatrixCertificates.MultiplicationThirtyRows.R00,
    `MatrixCertificates.MultiplicationThirtyRows.R01,
    `MatrixCertificates.MultiplicationThirtyRows.R02,
    `MatrixCertificates.MultiplicationThirtyRows.R03,
    `MatrixCertificates.MultiplicationThirtyRows.R04,
    `MatrixCertificates.MultiplicationThirtyRows.R05,
    `MatrixCertificates.MultiplicationThirtyRows.R06,
    `MatrixCertificates.MultiplicationThirtyRows.R07,
    `MatrixCertificates.MultiplicationThirtyRows.R08,
    `MatrixCertificates.MultiplicationThirtyRows.R09,
    `MatrixCertificates.MultiplicationThirtyRows.R10,
    `MatrixCertificates.MultiplicationThirtyRows.R11,
    `MatrixCertificates.MultiplicationThirtyRows.R12,
    `MatrixCertificates.MultiplicationThirtyRows.R13,
    `MatrixCertificates.MultiplicationThirtyRows.R14,
    `MatrixCertificates.MultiplicationThirtyRows.R15,
    `MatrixCertificates.MultiplicationThirtyRows.R16,
    `MatrixCertificates.MultiplicationThirtyRows.R17,
    `MatrixCertificates.MultiplicationThirtyRows.R18,
    `MatrixCertificates.MultiplicationThirtyRows.R19,
    `MatrixCertificates.MultiplicationThirtyRows.R20,
    `MatrixCertificates.MultiplicationThirtyRows.R21,
    `MatrixCertificates.MultiplicationThirtyRows.R22,
    `MatrixCertificates.MultiplicationThirtyRows.R23,
    `MatrixCertificates.MultiplicationThirtyRows.R24,
    `MatrixCertificates.MultiplicationThirtyRows.R25,
    `MatrixCertificates.MultiplicationThirtyRows.R26,
    `MatrixCertificates.MultiplicationThirtyRows.R27,
    `MatrixCertificates.MultiplicationThirtyRows.R28,
    `MatrixCertificates.MultiplicationThirtyRows.R29,
    `MatrixCertificates.MultiplicationThirtyRows.R30,
    `MatrixCertificates.MultiplicationUpper,
    `MatrixCertificates.MultiplicationUpperDegrees,
    `MatrixCertificates.MultiplicationWordDepth,
    `MatrixCertificates.Taylor32Checks0,
    `MatrixCertificates.Taylor32Checks1,
    `MatrixCertificates.Taylor32Checks2,
    `MatrixCertificates.Taylor32Checks3,
    `MatrixCertificates.Taylor32Cost,
    `MatrixCertificates.Taylor32Cube,
    `MatrixCertificates.Taylor32Data,
    `MatrixCertificates.Taylor32Five,
    `MatrixCertificates.Taylor32Result,
    `MatrixCertificates.Taylor32Root,
    `MatrixCertificates.Taylor32Target,
    `Wires32.Degree32FiveCoefficients,
    `Wires32.MultiplicationFieldExchange,
    `Wires32.Product24TwinBridge,
    `Wires32.Product24TwinConjugate,
    `Wires32.Product24TwinModel,
    `Wires32.Product24TwinNeighborhood,
    `Wires32.Product24TwinOpen,
    `Wires32.Product24TwinScale,
    `Wires32.Product24TwinSplit,
    `Wires32.Product24Twins]
  let groups : List Name := [`MatrixCertificates, `Extensions, `Generic32, `Wires32]
  let actual := env.header.moduleNames.filter fun n => groups.any (fun g => g.isPrefixOf n)
  unless actual.size == expected.size && expected.all actual.contains do
    throwError "The historic module set has changed"
  let localMod := fun n => (`Original32).isPrefixOf n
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
        | some i => localMod env.header.moduleNames[i]! ||
            expected.contains env.header.moduleNames[i]!
        | none => false
      let line := (← findDeclarationRanges? name).map (·.selectionRange.pos.line)
      let row := Json.mkObj [
        ("module", toJson mod.toString), ("name", toJson name.toString),
        ("line", toJson line), ("theorem", toJson info.isTheorem),
        ("axioms", toJson (axs.map Name.toString)),
        ("uses", toJson ((deps.mergeSort Name.lt).map Name.toString))]
      logInfo m!"DECL {row.compress}"
      elabCommand (← `(#print axioms $(mkIdent name)))
