import Lean
import Ch6Upper.LocalClassification
import Ch6Upper.PublishedSpectra
import Ch6Upper.Eight55HCert
import Ch6Upper.DifferentiableBox
import Ch6Upper.MonicNeighborhood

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

#print axioms Ch6Upper.TypicalCost.published_typical_endpoints
#print axioms Ch6Upper.TypicalCost.published_degree_max
#print axioms Ch6Upper.TypicalCost.tau_le_iff_actual_dense
#print axioms Ch6Upper.TypicalCost.mem_of_universal
#print axioms Ch6Upper.TypicalCost.full_cost_stratum
#print axioms Ch6Upper.TypicalCost.extra_product_of_boundary
#print axioms Ch6Upper.monic_neighborhood_cover
#print axioms Ch6Upper.BoxInverse.differentiable_box_inverse
#print axioms Ch6Upper.BoxInverse.published_fixed_inverse
#print axioms Ch6Upper.Real67.universal_seven_through_forty
#print axioms Ch6Upper.SevenEdges.hasOpen_seven_41
#print axioms Ch6Upper.Seven42.seven42_analytic_inverse
#print axioms Ch6Upper.Seven42.universal_seven_42
#print axioms Ch6Upper.Seven42.universal_eight_44
#print axioms Ch6Upper.Eight55.eight55_global_analytic_weights
#print axioms Ch6Upper.Eight55.universal_eight_55
#print axioms Ch6Upper.Eight55.universal_nine_56
#print axioms Ch6Upper.Eight55H.eight55H_analytic_inverse
#print axioms Ch6Upper.CubicLine.interior_E_6_32_nonempty
#print axioms Ch6Upper.CubicLine.interior_E_7_44_nonempty
#print axioms Ch6Upper.CubicLine.interior_E_8_56_nonempty
#print axioms Ch6Upper.CubicLine.cubic6_compact_reduction
#print axioms Ch6Upper.CubicLine.cubic7_compact_reduction
#print axioms Ch6Upper.CubicLine.cubic8_compact_reduction
#print axioms Ch6Upper.TypicalCost.published_extra_product
#print axioms Ch6Upper.six_table_exact
#print axioms Ch6Upper.seven_table_exact
#print axioms Ch6Upper.six_table_open
#print axioms Ch6Upper.seven_table_open
#print axioms Ch6Upper.density_budgets_29_30_31
#print axioms MF25.LocalConvexity.Circuits.seven_checked
#print axioms MF25.LocalConvexity.Circuits.covered_55
#print axioms MF25.LocalConvexity.Circuits.inputs_iff_window
#print axioms MF25.LocalConvexity.Circuits.window_iff_bound
#print axioms MF25.LocalConvexity.Circuits.actual_degrees_through_seven
#print axioms MF25.LocalConvexity.Circuits.first_actual
#print axioms MF25.LocalConvexity.Circuits.classification_of_real_upper
