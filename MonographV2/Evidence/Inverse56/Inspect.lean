import Lean
import Ch6Upper.Plane56Bounds
import Ch6Upper.Plane56Estimates
import Ch6Upper.Plane56Slope
import Ch6Upper.Plane56Implicit
import Ch6Upper.Plane56PosBase
import Ch6Upper.Plane56NegBase

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if #[`Ch6Upper.Plane56Bounds, `Ch6Upper.Plane56Estimates, `Ch6Upper.Plane56Implicit, `Ch6Upper.Plane56NegBase, `Ch6Upper.Plane56PosBase, `Ch6Upper.Plane56Slope].contains m then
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

#print axioms Ch6Upper.Dyadic224.inverse_estimates_of_certificate
#print axioms Ch6Upper.Plane56.move_simple_zero
#print axioms Ch6Upper.Plane56.rescale_analytic
#print axioms Ch6Upper.Plane56.equation_analytic
#print axioms Ch6Upper.Plane56.Neg.step_eval
#print axioms Ch6Upper.Plane56.Neg.column00
#print axioms Ch6Upper.Plane56.Pos.step_eval
#print axioms Ch6Upper.Plane56.Pos.column00
#print axioms Ch6Upper.Plane56.inverse_bound_of_rows
#print axioms Ch6Upper.Plane56.inverse_control
