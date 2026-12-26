import Lean
import JetWords.LowTargets

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if #[`JetWords.HighBlock, `JetWords.LowPlane, `JetWords.LowTargets, `JetWords.Monomial56, `JetWords.PhysicalRoot, `JetWords.ReadoutScale].contains m then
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

#print axioms JetWords.LowPlane.scaled_bound
#print axioms JetWords.LowPlane.scaled_deriv
#print axioms JetWords.LowPlane.log_speed
#print axioms JetWords.LowPlane.controlled_along
#print axioms JetWords.LowPlane.Selected.window
#print axioms JetWords.LowPlane.signed_scale
#print axioms JetWords.LowPlane.central_polynomial
#print axioms JetWords.LowPlane.LocalPair.all_low
#print axioms JetWords.LowPlane.monomial_chain
#print axioms JetWords.LowPlane.monomial_low
#print axioms JetWords.LowPlane.normal_triple
#print axioms JetWords.LowPlane.choose
#print axioms JetWords.LowPlane.physical_root
#print axioms JetWords.LowPlane.normalized_coeff
#print axioms JetWords.LowPlane.readout_scale
#print axioms JetWords.LowPlane.LocalPair.cover
#print axioms JetWords.LowPlane.LocalPair.uniform_exterior
