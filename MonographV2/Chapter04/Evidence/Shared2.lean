module
import all PairCReal.Reflected
import all PairCReal.Split
import all PairCReal.Sufficient
import all PairCReal.ToData
import all AScalar.Absorb
import all AScalar.Candidate
import all AScalar.Center
import all AScalar.Chain
import all AScalar.Closure
import all AScalar.Decode
import all AScalar.Distance
import all AScalar.Fit
import all AScalar.Forced
import all AScalar.Frame
import all AScalar.Half
import all AScalar.Main
import all AScalar.Move
import all AScalar.Nearby
import all AScalar.Norm
import all AScalar.Operator
import all AScalar.Parameters
import all AScalar.Path
import all AScalar.Penalty
import all AScalar.Pivot
import all AScalar.Quartics
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let targets : Array String := #["PairCReal.Reflected", "PairCReal.Split", "PairCReal.Sufficient", "PairCReal.ToData", "AScalar.Absorb", "AScalar.Candidate", "AScalar.Center", "AScalar.Chain", "AScalar.Closure", "AScalar.Decode", "AScalar.Distance", "AScalar.Fit", "AScalar.Forced", "AScalar.Frame", "AScalar.Half", "AScalar.Main", "AScalar.Move", "AScalar.Nearby", "AScalar.Norm", "AScalar.Operator", "AScalar.Parameters", "AScalar.Path", "AScalar.Penalty", "AScalar.Pivot", "AScalar.Quartics"]
  let mut found := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless targets.contains mod.toString do continue
    found := found + 1
    logInfo m!"MODULE {mod} {data.constants.size}"
    for info in data.constants do
      let name := info.name
      let axs ← collectAxioms name
      unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains ·) do
        throwError "unexpected axioms: {name} {axs}"
      let row := Json.mkObj [
        ("module", toJson mod.toString), ("name", toJson name.toString),
        ("theorem", toJson info.isTheorem),
        ("axioms", toJson (axs.map Name.toString))]
      logInfo m!"DECL {row.compress}"
      elabCommand (← `(#print axioms $(mkIdent name)))
  unless found == targets.size do throwError "missing imports: {found} of {targets.size}"
