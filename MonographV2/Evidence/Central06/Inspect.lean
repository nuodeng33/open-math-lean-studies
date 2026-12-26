import Lean
import JetWords.Slim.V06.CheckedResult

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if #[`JetWords.Slim.V06.Checked01, `JetWords.Slim.V06.Checked02, `JetWords.Slim.V06.Checked03, `JetWords.Slim.V06.Checked04, `JetWords.Slim.V06.CheckedResult].contains m then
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

#print axioms JetWords.Slim.V06.Checked.checked539
#print axioms JetWords.Slim.V06.Checked.checked1060
#print axioms JetWords.Slim.V06.Checked.checked1550
#print axioms JetWords.Slim.V06.Checked.checked2107
#print axioms JetWords.Slim.V06.Checked.passed
