import Lean
import SixFreeProbability

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if #[`SixBadRegion, `SixBadSection, `SixFreeProbability, `SixGammaLaw, `SixLayercake, `SixLayercakeSplit, `SixMomentAssembly, `SixMomentIntegral, `SixMomentPieces, `SixOuterIntegral, `SixOuterTotal, `SixRadius, `SixSmallMoment, `SixTailSwap, `VolumeCDF, `VolumeSections].contains m then
      let mut proofs : Nat := 0
      let mut total : Nat := 0
      for name in data.constNames do
        let some ci := env.find? name | throwError "missing declaration {name}"
        total := total + 1
        if let .axiomInfo _ := ci then
          throwError "new axiom {name}"
        let axs ← collectAxioms name
        for ax in axs do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "nonstandard axiom {ax} in {name}"
        if ci.isTheorem then
          proofs := proofs + 1
          let deps := String.intercalate ", " (axs.toList.map toString)
          logInfo s!"V2THEOREM {m} {name} [{deps}]"
      logInfo s!"V2MODULE {m} {total} {proofs}"

#print axioms ChapterSixVolume.sixBadRegion_probability
#print axioms ChapterSixVolume.sixBadPair_bound
#print axioms ChapterSixVolume.sixGood_probability
#print axioms ChapterSixVolume.sixOriginalReorder_mp
#print axioms ChapterSixVolume.sixOriginalGood_volume
#print axioms ChapterSixVolume.sixOriginalCovered_volume_of_chart
#print axioms ChapterSixVolume.gammaLaw_map
#print axioms ChapterSixVolume.truncated_cube_layercake
#print axioms ChapterSixVolume.truncated_lower_piece
#print axioms ChapterSixVolume.small_layercake_piece
#print axioms ChapterSixVolume.sixMomentKernel_parts
#print axioms ChapterSixVolume.smallTerm_weighted
#print axioms ChapterSixVolume.tailTerm_weighted
#print axioms ChapterSixVolume.sixBadRegion_probability_strict
#print axioms ChapterSixVolume.largeCDF_integral_partition
#print axioms ChapterSixVolume.largeCDF_tail_inner
#print axioms ChapterSixVolume.largeCDF_of_piece
#print axioms ChapterSixVolume.sixRadiusCDF_actual_piece
#print axioms ChapterSixVolume.inner_power_piece
#print axioms ChapterSixVolume.outerUpper_integral
#print axioms ChapterSixVolume.outerLower_integral
#print axioms ChapterSixVolume.outerTerm_integrable
#print axioms ChapterSixVolume.outerTerm_integral
#print axioms ChapterSixVolume.sixRadiusCDF_actual_small
#print axioms ChapterSixVolume.sixRadiusCDF_actual_large
#print axioms ChapterSixVolume.smallMoment
#print axioms ChapterSixVolume.smallMoment_integral
#print axioms ChapterSixVolume.sixTailSwap
#print axioms ChapterSixVolume.sixRadiusCDF_small
#print axioms ChapterSixVolume.sixRadiusCDF_large
#print axioms ChapterSixVolume.unitLaw_test_lower
#print axioms ChapterSixVolume.conditional_lower
#print axioms ChapterSixVolume.triangle_volume_upper
