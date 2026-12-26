import Lean
import Ch6Upper.Plane56Readout
import Ch6Upper.Plane56Analytic
import Ch6Upper.Plane56Dual

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if #[`Ch6Upper.Plane56Analytic, `Ch6Upper.Plane56Chart, `Ch6Upper.Plane56Circuit, `Ch6Upper.Plane56Dual, `Ch6Upper.Plane56Head, `Ch6Upper.Plane56Readout].contains m then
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

#print axioms Ch6Upper.Plane56.chart_analytic
#print axioms Ch6Upper.Plane56.disc
#print axioms Ch6Upper.Plane56.eight_products
#print axioms Ch6Upper.Plane56.circuit_sim
#print axioms Ch6Upper.Plane56.chart_formula
#print axioms Ch6Upper.Plane56.jet_sound
#print axioms Ch6Upper.Plane56.residual_sound
#print axioms Ch6Upper.Plane56.column_sound
#print axioms Ch6Upper.Plane56.output_gap
#print axioms Ch6Upper.Plane56.output_head
#print axioms Ch6Upper.Plane56.free_readout
#print axioms Ch6Upper.Plane56.solve_readout
#print axioms Ch6Upper.Plane56.local_of_chart
#print axioms Ch6Upper.Plane56.pair_of_charts
