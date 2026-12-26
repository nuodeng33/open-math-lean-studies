import Lean
import Ch6Upper.Plane56AxisRatio
import Ch6Upper.Plane56AxisTranslate
import Ch6Upper.Plane56DominantTranslate
import Ch6Upper.Plane56LargeReadout
import Ch6Upper.Plane56Record
import Ch6Upper.Plane56RestoreRows

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if #[`Ch6Upper.Plane56AxisAccess, `Ch6Upper.Plane56AxisRatio, `Ch6Upper.Plane56AxisScale, `Ch6Upper.Plane56AxisSeed, `Ch6Upper.Plane56AxisTranslate, `Ch6Upper.Plane56DominantTranslate, `Ch6Upper.Plane56LargeReadout, `Ch6Upper.Plane56Record, `Ch6Upper.Plane56RestoreRows, `Ch6Upper.Plane56Thin].contains m then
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

#print axioms Ch6Upper.Plane56.Axis.program_iff
#print axioms Ch6Upper.Plane56.Axis.initial_iff
#print axioms Ch6Upper.Plane56.Axis.first_product
#print axioms Ch6Upper.Plane56.Axis.square_of_output
#print axioms Ch6Upper.Plane56.Axis.physical_subst
#print axioms Ch6Upper.Plane56.Axis.approach_degree55
#print axioms Ch6Upper.Plane56.Axis.drop_face
#print axioms Ch6Upper.Plane56.Axis.leading_bound
#print axioms Ch6Upper.Plane56.Axis.ratios_of_next
#print axioms Ch6Upper.Plane56.Axis.next_bound
#print axioms Ch6Upper.Plane56.Axis.axisScale_bound
#print axioms Ch6Upper.Plane56.Axis.axisCentered_close
#print axioms Ch6Upper.Plane56.Axis.axis_seed_readout
#print axioms Ch6Upper.Plane56.Axis.boundary_input_of_axis_seed
#print axioms Ch6Upper.Plane56.Axis.taylor_heads
#print axioms Ch6Upper.Plane56.Axis.translate_bound
#print axioms Ch6Upper.Plane56.Axis.change_bound
#print axioms Ch6Upper.Plane56.Dominant.translated_history
#print axioms Ch6Upper.Plane56.QuarticLine.centered
#print axioms Ch6Upper.Plane56.QuarticLine.projection
#print axioms Ch6Upper.Plane56.QuarticLine.large_quartic
#print axioms Ch6Upper.Plane56.Word.Trace.record
#print axioms Ch6Upper.Plane56.Word.Trace.record56
#print axioms Ch6Upper.Plane56.Word.Trace.physical_word
#print axioms Ch6Upper.Plane56.Axis.restore_low
#print axioms Ch6Upper.Plane56.Axis.unscale_cap
#print axioms Ch6Upper.Plane56.Axis.unscale_program
#print axioms Ch6Upper.Plane56.ThinError.peak_attained
#print axioms Ch6Upper.Plane56.ThinError.uniform_comparison
#print axioms Ch6Upper.Plane56.ThinError.on_closed_difference
#print axioms Ch6Upper.Plane56.ThinError.compare
