import Lean
import Ch6Upper.OriginalBounds42
import Ch6Upper.OriginalBounds55
import Ch6Upper.OriginalBoundsH
import Ch6Upper.OriginalBoundsC6
import Ch6Upper.OriginalBoundsC7
import Ch6Upper.OriginalBoundsC8
import Ch6Upper.ChartDensity44

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if #[`Ch6Upper.ChartDensity44, `Ch6Upper.ForwardC7, `Ch6Upper.ForwardC8, `Ch6Upper.OriginalBounds42, `Ch6Upper.OriginalBounds55, `Ch6Upper.OriginalBoundsC6, `Ch6Upper.OriginalBoundsC7, `Ch6Upper.OriginalBoundsC8, `Ch6Upper.OriginalBoundsH, `Ch6Upper.PublishedRowBounds].contains m then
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

#print axioms MF25.SevenFlag.guarded_subset
#print axioms MF25.SevenFlag.degree44_density_iff
#print axioms MF25.SevenFlag.degree44_no_gap_iff
#print axioms MF25.SevenFlag.guarded_rational_control
#print axioms Ch6Upper.CubicLine.unitColC7_eq
#print axioms Ch6Upper.CubicLine.unitColC8_eq
#print axioms Ch6Upper.Seven42.exactRows42
#print axioms Ch6Upper.Eight55.exactRows55
#print axioms Ch6Upper.CubicLine.exactRowsC6
#print axioms Ch6Upper.CubicLine.exactRowsC7
#print axioms Ch6Upper.CubicLine.exactRowsC8
#print axioms Ch6Upper.Eight55H.exactRowsH
#print axioms Ch6Upper.Dyadic224.printed_of_checked_rows
