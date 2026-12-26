import Lean
import Ch6Upper.Plane56LargeReadout
import Ch6Upper.Plane56Record
import Ch6Upper.Plane56Thin

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if #[`Ch6Upper.Plane56LargeReadout, `Ch6Upper.Plane56Record, `Ch6Upper.Plane56Thin].contains m then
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

#print axioms Ch6Upper.Plane56.QuarticLine.centered
#print axioms Ch6Upper.Plane56.QuarticLine.projection
#print axioms Ch6Upper.Plane56.QuarticLine.large_quartic
#print axioms Ch6Upper.Plane56.Word.Trace.record
#print axioms Ch6Upper.Plane56.Word.Trace.record56
#print axioms Ch6Upper.Plane56.Word.Trace.physical_word
#print axioms Ch6Upper.Plane56.ThinError.peak_attained
#print axioms Ch6Upper.Plane56.ThinError.uniform_comparison
#print axioms Ch6Upper.Plane56.ThinError.on_closed_difference
#print axioms Ch6Upper.Plane56.ThinError.compare
