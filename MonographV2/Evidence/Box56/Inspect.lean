import Lean
import Ch6Upper.Plane56Exact

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if #[`Ch6Upper.Plane56Exact, `Ch6Upper.Plane56NegCertificate, `Ch6Upper.Plane56NegColumns0, `Ch6Upper.Plane56NegColumns1, `Ch6Upper.Plane56NegColumns2, `Ch6Upper.Plane56NegColumns3, `Ch6Upper.Plane56NegColumns4, `Ch6Upper.Plane56NegColumns5, `Ch6Upper.Plane56NegDefect0, `Ch6Upper.Plane56NegDefect1, `Ch6Upper.Plane56NegDefect2, `Ch6Upper.Plane56NegDefect3, `Ch6Upper.Plane56NegDefect4, `Ch6Upper.Plane56NegMatrix, `Ch6Upper.Plane56Ranges].contains m then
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

#print axioms Ch6Upper.Plane56.Neg.inverse_exists
#print axioms Ch6Upper.Plane56.both_signs
#print axioms Ch6Upper.Plane56.three_coordinates
#print axioms Ch6Upper.Plane56.all_five
#print axioms Ch6Upper.Plane56.bounded_high
#print axioms Ch6Upper.Plane56.Neg.verified
#print axioms Ch6Upper.Plane56.Neg.column09
#print axioms Ch6Upper.Plane56.Neg.column18
#print axioms Ch6Upper.Plane56.Neg.column27
#print axioms Ch6Upper.Plane56.Neg.column36
#print axioms Ch6Upper.Plane56.Neg.column45
#print axioms Ch6Upper.Plane56.Neg.column54
#print axioms Ch6Upper.Plane56.Neg.bounds10
#print axioms Ch6Upper.Plane56.Neg.bounds21
#print axioms Ch6Upper.Plane56.Neg.bounds32
#print axioms Ch6Upper.Plane56.Neg.bounds43
#print axioms Ch6Upper.Plane56.Neg.bounds54
#print axioms Ch6Upper.Plane56.Neg.all_columns
#print axioms Ch6Upper.Plane56.Neg.errors_eq
#print axioms Ch6Upper.Plane56.Pos.enclosure
#print axioms Ch6Upper.Plane56.Neg.enclosure
#print axioms Ch6Upper.Plane56.Pos.realization
#print axioms Ch6Upper.Plane56.Neg.realization
