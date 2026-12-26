import PrefixFourthCut
import Lean

open Lean Elab Command

set_option maxHeartbeats 0
set_option format.width 1000000

-- All local declarations, including private helpers and generated recursors.
run_cmd do
  let env ← getEnv
  let included := fun n => #[`PrefixCoreEval, `PrefixCoreList, `PrefixFiniteDP, `PrefixCoreFee, `PrefixSplit, `PrefixPower, `PrefixPowerSplit, `PrefixAlgebraicRank, `PrefixCutSpace, `PrefixPaymentNew, `PrefixReverseLow, `PrefixSquareGap, `PrefixActualLedger, `PrefixActualTrace, `PrefixGrowth, `PrefixCoreTrace, `PrefixIndex, `PrefixReverseBasis, `PrefixSymmetricRecord, `PrefixQuadratic, `PrefixRunSound, `PrefixBoundarySmall, `PrefixEightBound, `PrefixPowers.M10L89H12.Part000, `PrefixPowers.M10L89H12.Part001, `PrefixPowers.M10L89H12.Part002, `PrefixPowers.M10L89H12.Part003, `PrefixPowers.M10L89H12.Part004, `PrefixPowers.M10L89H12.Part005, `PrefixPowers.M10L89H12.Part006, `PrefixTenBound, `PrefixFamilyModel, `DropUnion.SemiDimensionCore, `PrefixSemiThin, `PrefixSemiField, `PrefixGround, `PrefixOpenLower, `PrefixDimension, `PrefixCheckSix, `PrefixCheckEight, `PrefixCheckNine, `PrefixScreens.M10L88H5.Part000, `PrefixScreens.M10L88H5.Part001, `PrefixScreens.M10L88H5.Part002, `PrefixScreens.M10L88H5.Part003, `PrefixScreens.M10L88H5.Part004, `PrefixScreens.M10L88H5.Part005, `PrefixPowers.M10L85H3.Part000, `PrefixPowers.M10L85H3.Part001, `PrefixPowers.M10L85H3.Part002, `PrefixPowers.M10L85H3.Part003, `PrefixFloors, `DropUnion.PolyRowsCore, `PrefixProjectorDimension, `DoubleChartKernel, `DoubleRecover, `PrefixCanonical, `PrefixTailSemi, `PrefixTailBridge, `PrefixLowerEndpoint, `PrefixFourthCut].contains n
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless included mod do continue
    logInfo m!"MODULE {mod} {data.constants.size}"
    for info in data.constants do
      let name := info.name
      let axs ← collectAxioms name
      unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains ·) do
        throwError "unexpected axioms: {name} {axs}"
      let deps := info.getUsedConstantsAsSet.toList.filter fun c =>
        match env.getModuleIdxFor? c with
        | some i => included env.header.moduleNames[i]! ||
            (`BudgetAsymptotics).isPrefixOf env.header.moduleNames[i]! ||
            (`MatrixCertificates).isPrefixOf env.header.moduleNames[i]! ||
            (`Connections).isPrefixOf env.header.moduleNames[i]!
        | none => false
      let line := (← findDeclarationRanges? name).map (·.selectionRange.pos.line)
      let row := Json.mkObj [
        ("module", toJson mod.toString), ("name", toJson name.toString),
        ("line", toJson line), ("theorem", toJson info.isTheorem),
        ("axioms", toJson (axs.map Name.toString)),
        ("uses", toJson ((deps.mergeSort Name.lt).map Name.toString))]
      logInfo m!"DECL {row.compress}"
      elabCommand (← `(#print axioms $(mkIdent name)))
