import Lean
import Ch6Upper.Plane56Positive

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if #[`Ch6Upper.Plane56Bridge, `Ch6Upper.Plane56PosCertificate, `Ch6Upper.Plane56PosColumns0, `Ch6Upper.Plane56PosColumns1, `Ch6Upper.Plane56PosColumns2, `Ch6Upper.Plane56PosColumns3, `Ch6Upper.Plane56PosColumns4, `Ch6Upper.Plane56PosColumns5, `Ch6Upper.Plane56PosDefect0, `Ch6Upper.Plane56PosDefect1, `Ch6Upper.Plane56PosDefect2, `Ch6Upper.Plane56PosDefect3, `Ch6Upper.Plane56PosDefect4, `Ch6Upper.Plane56PosMatrix, `Ch6Upper.Plane56Positive].contains m then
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

#print axioms Ch6Upper.Plane56.at_center
#print axioms Ch6Upper.Plane56.on_ball
#print axioms Ch6Upper.Plane56.inverse_branch
#print axioms Ch6Upper.Plane56.Pos.verified
#print axioms Ch6Upper.Plane56.Pos.column09
#print axioms Ch6Upper.Plane56.Pos.column18
#print axioms Ch6Upper.Plane56.Pos.column27
#print axioms Ch6Upper.Plane56.Pos.column36
#print axioms Ch6Upper.Plane56.Pos.column45
#print axioms Ch6Upper.Plane56.Pos.column54
#print axioms Ch6Upper.Plane56.Pos.bounds10
#print axioms Ch6Upper.Plane56.Pos.bounds21
#print axioms Ch6Upper.Plane56.Pos.bounds32
#print axioms Ch6Upper.Plane56.Pos.bounds43
#print axioms Ch6Upper.Plane56.Pos.bounds54
#print axioms Ch6Upper.Plane56.Pos.all_columns
#print axioms Ch6Upper.Plane56.Pos.errors_eq
#print axioms Ch6Upper.Plane56.Pos.inverse_exists
#print axioms Ch6Upper.Plane56.Pos.closed_inverse
