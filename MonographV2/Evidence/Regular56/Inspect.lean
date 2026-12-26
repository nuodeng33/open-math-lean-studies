import Lean
import Ch6Upper.Plane56LiftAll

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if #[`Ch6Upper.Plane56AffineMotion, `Ch6Upper.Plane56LiftAll, `Ch6Upper.Plane56LocalProgram, `Ch6Upper.Plane56Motion, `Ch6Upper.Plane56Regular].contains m then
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

#print axioms Ch6Upper.Plane56.Realized.history
#print axioms Ch6Upper.Plane56.regular_from_branches
#print axioms Ch6Upper.Plane56.regular_three_coordinates
#print axioms Ch6Upper.Plane56.realize
#print axioms Ch6Upper.Plane56.good_at
#print axioms Ch6Upper.Plane56.find_root
#print axioms Ch6Upper.Plane56.SimpleRoot.lift
#print axioms Ch6Upper.Plane56.differentiable_lows
#print axioms Ch6Upper.Plane56.SimpleRoot.regular
#print axioms Ch6Upper.Plane56.LocalRegular.realizes
