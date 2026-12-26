import Lean
import JetWords.Slim.V04.CheckedResult
import JetWords.Slim.V05.CheckedResult
import JetWords.Slim.V06.Data
import JetWords.Slim.V07.Data

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if #[`JetWords.Norm, `JetWords.Numeric, `JetWords.Place, `JetWords.Signed, `JetWords.Slim.Core, `JetWords.Slim.Graph, `JetWords.Slim.V04.Checked01, `JetWords.Slim.V04.Checked02, `JetWords.Slim.V04.Checked03, `JetWords.Slim.V04.Checked04, `JetWords.Slim.V04.Checked05, `JetWords.Slim.V04.Checked06, `JetWords.Slim.V04.Checked07, `JetWords.Slim.V04.CheckedResult, `JetWords.Slim.V04.Data, `JetWords.Slim.V05.Checked01, `JetWords.Slim.V05.Checked02, `JetWords.Slim.V05.Checked03, `JetWords.Slim.V05.Checked04, `JetWords.Slim.V05.CheckedResult, `JetWords.Slim.V05.Data, `JetWords.Slim.V06.Data, `JetWords.Slim.V07.Data].contains m then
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

#print axioms JetWords.divideWord_exact
#print axioms JetWords.normWord_exact
#print axioms JetWords.Slim.V04.Checked.checked320
#print axioms JetWords.Slim.V04.Checked.checked640
#print axioms JetWords.Slim.V04.Checked.checked960
#print axioms JetWords.Slim.V04.Checked.checked1280
#print axioms JetWords.Slim.V04.Checked.checked1600
#print axioms JetWords.Slim.V04.Checked.checked1920
#print axioms JetWords.Slim.V04.Checked.checked2107
#print axioms JetWords.Slim.V04.Checked.passed
#print axioms JetWords.Slim.V05.Checked.checked539
#print axioms JetWords.Slim.V05.Checked.checked1060
#print axioms JetWords.Slim.V05.Checked.checked1550
#print axioms JetWords.Slim.V05.Checked.checked2107
#print axioms JetWords.Slim.V05.Checked.passed
