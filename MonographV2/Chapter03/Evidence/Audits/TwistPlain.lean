import PencilTwist.Comparisons
import PencilTwist.Equation
import PencilTwist.Leading
import PencilTwist.FinalPole
import PencilTwist.Integers
import PencilTwist.Parameters
import PencilTwist.Labels
import BReflection.InvolutionParity
import PrimeLocalField
import PencilTwist.Weights
import PencilTwist.Place
import PencilTwist.Descent
import PencilTwist.Conclude
import PencilTwist.Mixed
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`PencilTwist.Comparisons, `PencilTwist.Equation, `PencilTwist.Leading, `PencilTwist.FinalPole, `PencilTwist.Integers, `PencilTwist.Parameters, `PencilTwist.Labels, `BReflection.InvolutionParity, `PrimeLocalField, `PencilTwist.Weights, `PencilTwist.Place, `PencilTwist.Descent, `PencilTwist.Conclude, `PencilTwist.Mixed]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless selected.contains mod do continue
    logInfo m!"MODULE {mod} {data.constants.size}"
    for info in data.constants do
      let name := info.name
      let axs ← collectAxioms name
      unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains ·) do
        throwError "unexpected axioms {name} {axs}"
      let line := (← findDeclarationRanges? name).map (·.selectionRange.pos.line)
      let row := Json.mkObj [
        ("module", toJson mod.toString), ("name", toJson name.toString),
        ("line", toJson line), ("theorem", toJson info.isTheorem),
        ("axioms", toJson (axs.map Name.toString))]
      logInfo m!"DECL {row.compress}"
      elabCommand (← `(#print axioms $(mkIdent name)))
