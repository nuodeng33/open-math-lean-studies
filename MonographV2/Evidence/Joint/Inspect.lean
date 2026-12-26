import Lean
import SixNormalizedJoint
import SevenRectangles

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if #[`BoxFixedPoint, `JointBoxResidual, `SevenRectangles, `SixNormalizedJoint].contains m then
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

#print axioms ChapterSixVolume.interval_box_fixed_point
#print axioms ChapterSixVolume.joint_residual_exists
#print axioms ChapterSixVolume.rects_cover
#print axioms ChapterSixVolume.clipped_scale_eq
#print axioms ChapterSixVolume.normalized_joint_residual_root
#print axioms fixed_point_unit_cube
