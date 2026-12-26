import Lean
import Ch6Upper.Plane56History
import Ch6Upper.Plane56Output

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if #[`Ch6Upper.Plane56Degrees, `Ch6Upper.Plane56HeadRows, `Ch6Upper.Plane56History, `Ch6Upper.Plane56Output, `Ch6Upper.Plane56Trace].contains m then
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

#print axioms Ch6Upper.Plane56.Word.dB
#print axioms Ch6Upper.Plane56.Word.four_factors
#print axioms Ch6Upper.Plane56.Word.dF
#print axioms Ch6Upper.Plane56.Word.dG
#print axioms Ch6Upper.Plane56.low_rows
#print axioms Ch6Upper.Plane56.head_rows
#print axioms Ch6Upper.Plane56.poly_divide
#print axioms Ch6Upper.Plane56.final_exact
#print axioms Ch6Upper.Plane56.row_program
#print axioms Ch6Upper.Plane56.Word.history
#print axioms Ch6Upper.Plane56.finalImage_diff
#print axioms Ch6Upper.Plane56.onto_of_section
#print axioms Ch6Upper.Plane56.Word.Trace.computes
#print axioms Ch6Upper.Plane56.Word.grow
#print axioms Ch6Upper.Plane56.Word.Trace.dilate
