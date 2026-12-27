import Lean
import CubicFreeLine

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if m == `CubicFreeLine then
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

#print axioms Ch6Upper.CubicLine.FreeRows.read6
#print axioms Ch6Upper.CubicLine.FreeRows.read7
#print axioms Ch6Upper.CubicLine.FreeRows.read8
#print axioms Ch6Upper.CubicLine.FreeRows.kappa7
#print axioms Ch6Upper.CubicLine.FreeRows.kappa8
#print axioms Ch6Upper.CubicLine.FreeRows.low_eq
#print axioms Ch6Upper.CubicLine.FreeRows.analytic_coords
#print axioms Ch6Upper.CubicLine.FreeRows.analytic_trim
#print axioms Ch6Upper.CubicLine.FreeRows.analytic_adjust
#print axioms Ch6Upper.CubicLine.FreeRows.restore
#print axioms Ch6Upper.CubicLine.FreeRows.box6
#print axioms Ch6Upper.CubicLine.FreeRows.box7
#print axioms Ch6Upper.CubicLine.FreeRows.box8
#print axioms Ch6Upper.CubicLine.FreeRows.centered
#print axioms Ch6Upper.CubicLine.FreeRows.tails
#print axioms Ch6Upper.CubicLine.FreeRows.cubic6_four_free
#print axioms Ch6Upper.CubicLine.FreeRows.cubic6_two_tails
#print axioms Ch6Upper.CubicLine.FreeRows.cubic7_four_free
#print axioms Ch6Upper.CubicLine.FreeRows.cubic7_two_tails
#print axioms Ch6Upper.CubicLine.FreeRows.cubic8_four_free
#print axioms Ch6Upper.CubicLine.FreeRows.cubic8_two_tails
