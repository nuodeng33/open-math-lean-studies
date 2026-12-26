import Lean
import Ch6Upper.Plane56AxisInverse

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if #[`Ch6Upper.Plane56AxisBase, `Ch6Upper.Plane56AxisCertificate, `Ch6Upper.Plane56AxisColumns0, `Ch6Upper.Plane56AxisColumns1, `Ch6Upper.Plane56AxisColumns2, `Ch6Upper.Plane56AxisDefect0, `Ch6Upper.Plane56AxisDefect1, `Ch6Upper.Plane56AxisDefect2, `Ch6Upper.Plane56AxisInverse, `Ch6Upper.Plane56AxisMatrix, `Ch6Upper.Plane56AxisReference].contains m then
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

#print axioms Ch6Upper.Plane56.Axis.step_eval
#print axioms Ch6Upper.Plane56.Axis.column00
#print axioms Ch6Upper.Plane56.Axis.guard
#print axioms Ch6Upper.Plane56.Axis.verified
#print axioms Ch6Upper.Plane56.Axis.column18
#print axioms Ch6Upper.Plane56.Axis.column36
#print axioms Ch6Upper.Plane56.Axis.column54
#print axioms Ch6Upper.Plane56.Axis.bounds18
#print axioms Ch6Upper.Plane56.Axis.bounds37
#print axioms Ch6Upper.Plane56.Axis.bounds54
#print axioms Ch6Upper.Plane56.Axis.on_box
#print axioms Ch6Upper.Plane56.Axis.jacobian
#print axioms Ch6Upper.Plane56.Axis.kappa
#print axioms Ch6Upper.Plane56.Axis.inverse
#print axioms Ch6Upper.Plane56.Axis.centered_readout
#print axioms Ch6Upper.Plane56.Axis.all_columns
#print axioms Ch6Upper.Plane56.Axis.translated_axis
#print axioms Ch6Upper.Plane56.Axis.target_ratio
#print axioms Ch6Upper.Plane56.Axis.roundRatio_mem
#print axioms Ch6Upper.Plane56.Axis.original_step
