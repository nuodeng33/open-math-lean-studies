import Lean
import ActualClassification
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if m == `ActualClassification then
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

#print axioms MF25.LocalConvexity.Circuits.boundary_eight_actual
#print axioms MF25.LocalConvexity.Circuits.eight_covered_and_excluded
#print axioms MF25.LocalConvexity.Circuits.actual_inputs
#print axioms MF25.LocalConvexity.Circuits.actual_indicator
#print axioms MF25.LocalConvexity.Circuits.actual_boundaries
#print axioms MF25.LocalConvexity.Circuits.actual_degrees
#print axioms MF25.LocalConvexity.Circuits.first_actual
#print axioms MF25.LocalConvexity.Circuits.second_actual
#print axioms MF25.LocalConvexity.Circuits.simultaneous_actual
#print axioms MF25.LocalConvexity.Circuits.triples_actual
#print axioms MF25.LocalConvexity.Circuits.density_windows
