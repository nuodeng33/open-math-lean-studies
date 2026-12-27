module
import all BCWire.BStage
import all BCWire.BWire
import all BCWire.Competition
import all BCWire.Cone
import all BCWire.CStage
import all BCWire.CWire
import all BCWire.Main
import all BCWire.Shared
import all BCScalar.Absorb
import all BCScalar.Affine
import all BCScalar.Lift
import all BCScalar.Prefix
import all BCScalar.Seed
import all PairBReal.Continuous
import all PairBReal.Drops
import all PairBReal.Match
import all PairBReal.Old
import all PairBReal.Pair
import all PairBReal.Sufficient
import all PairBReal.Trial
import all PairCReal.Continuous
import all PairCReal.Drops
import all PairCReal.FromData
import all PairCReal.Initial
import all PairCReal.Omega
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let targets : Array String := #["BCWire.BStage", "BCWire.BWire", "BCWire.Competition", "BCWire.Cone", "BCWire.CStage", "BCWire.CWire", "BCWire.Main", "BCWire.Shared", "BCScalar.Absorb", "BCScalar.Affine", "BCScalar.Lift", "BCScalar.Prefix", "BCScalar.Seed", "PairBReal.Continuous", "PairBReal.Drops", "PairBReal.Match", "PairBReal.Old", "PairBReal.Pair", "PairBReal.Sufficient", "PairBReal.Trial", "PairCReal.Continuous", "PairCReal.Drops", "PairCReal.FromData", "PairCReal.Initial", "PairCReal.Omega"]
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
