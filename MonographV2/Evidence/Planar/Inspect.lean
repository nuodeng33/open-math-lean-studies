import Lean
import JetWords.Touch
import JetWords.Angles

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if #[`JetWords.Angles, `JetWords.Touch].contains m then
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

#print axioms JetWords.Planar.slope_radius
#print axioms JetWords.Planar.augmented_radius
#print axioms JetWords.Gap.overlap_iff
#print axioms JetWords.Gap.no_overlap_iff_closed_component
#print axioms JetWords.Gap.no_overlap_iff_same_component
#print axioms JetWords.Gap.strip_miss_iff_component
#print axioms JetWords.Gap.endpoints_insufficient
