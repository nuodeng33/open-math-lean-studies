import Lean
import Ch6Upper.SevenFlagPublished

/-! Inspect all declarations in this part of Chapter 6, including private
declarations. The module list and totals are checked by the replay driver. -/
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`Ch6Upper).isPrefixOf m then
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

#print axioms MF25.SevenFlag.only_survivor
#print axioms MF25.SevenFlag.ActualTrail.same_path_budget
#print axioms MF25.SevenFlag.ActualTrail.independent_path
#print axioms MF25.SevenFlag.ActualTrail.enumerated
#print axioms MF25.SevenFlag.Follows.specialize
#print axioms MF25.SevenFlag.independent_path_family
#print axioms MF25.SevenFlag.every_actual_seven_path
#print axioms MF25.SevenFlag.RawHistory.normalized
#print axioms MF25.SevenFlag.RawHistory.readout
#print axioms MF25.SevenFlag.seven_forbidden_relation
#print axioms MF25.SevenFlag.published_seven_sieve
#print axioms MF25.SevenFlag.D_seven_eq44_actual
#print axioms MF25.SevenFlag.original_seven44_generic_chart_finite_uniform
