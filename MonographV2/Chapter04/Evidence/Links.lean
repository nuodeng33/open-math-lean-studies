module
import all ABCCommon.Model
import all ABCCommon.Data
import all ABCCommon.Quotient
import all ABCCommon.Actual
import all ABCCommon.History
import all PairPrefix.Pivots
import all PairPrefix.Canonical
import all PairPrefix.Main
import all PairRows.Matrix
import all PairRows.Unique
import all PairRows.Main
import all PairBReal.Definitions
import all PairBReal.Recovery
import all PairBReal.Main
import all PairCReal.Definitions
import all PairCReal.Recovery
import all PairCReal.Main
import all PairB.Trials
import all PairB.Circle
import all PairB.Homogeneous
import all PairB.Main
import all PairC.Square
import all PairC.SquareClosure
import all PairC.Data
import all PairC.Main
import all BCScalar.Candidate
import all BCScalar.Route
import all BCScalar.Terminal
import all BCScalar.Fiber
import all BCScalar.Main
import all BCWire.Images
import all PairPrefix.Tilt
import all PairPrefix.CenterPair
import all PairPrefix.ClosedHead
import all PairCReal.Inverse
import all PairCReal.Forward
import all PairCReal.Render
import all PairBReal.Range
import all PairBReal.Product
import all PairC.ArcExact
import all PairC.Escape
import all PairB.Finite
import all PairB.Zero
import all PairB.Nonzero
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let targets : Array String := #["ABCCommon.Model", "ABCCommon.Data", "ABCCommon.Quotient", "ABCCommon.Actual", "ABCCommon.History", "PairPrefix.Pivots", "PairPrefix.Canonical", "PairPrefix.Main", "PairRows.Matrix", "PairRows.Unique", "PairRows.Main", "PairBReal.Definitions", "PairBReal.Recovery", "PairBReal.Main", "PairCReal.Definitions", "PairCReal.Recovery", "PairCReal.Main", "PairB.Trials", "PairB.Circle", "PairB.Homogeneous", "PairB.Main", "PairC.Square", "PairC.SquareClosure", "PairC.Data", "PairC.Main", "BCScalar.Candidate", "BCScalar.Route", "BCScalar.Terminal", "BCScalar.Fiber", "BCScalar.Main", "BCWire.Images", "PairPrefix.Tilt", "PairPrefix.CenterPair", "PairPrefix.ClosedHead", "PairCReal.Inverse", "PairCReal.Forward", "PairCReal.Render", "PairBReal.Range", "PairBReal.Product", "PairC.ArcExact", "PairC.Escape", "PairB.Finite", "PairB.Zero", "PairB.Nonzero"]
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
