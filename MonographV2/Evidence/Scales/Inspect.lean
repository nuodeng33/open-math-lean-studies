import Lean
import WeightedBoxes

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if #[`WeightedBoxes, `WeightedCoverage, `WeightedDilation].contains m then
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

#print axioms ChapterSixVolume.centeredRowsBox_image
#print axioms ChapterSixVolume.centeredRowsBox_fraction
#print axioms ChapterSixVolume.all_scales_iff_unit
#print axioms ChapterSixVolume.dilation_outer_volume
#print axioms ChapterSixVolume.weightedComputes_iff
#print axioms ChapterSixVolume.coveredRows_dilate
#print axioms ChapterSixVolume.coverageFraction_dilate
#print axioms ChapterSixVolume.dilation_volume
#print axioms ChapterSixVolume.weightedComputes
