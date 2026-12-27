import FirstPoleHorizontalFrame
import FirstPoleHorizontalBasics
import FirstPoleHorizontalSquare
import FirstPoleHorizontalPoint
import FirstPoleHorizontalDValues
import FirstPoleHorizontalLimit
import FirstPoleHorizontalDScale
import FirstPoleHorizontalDWeighted
import FirstPoleHorizontalDSum
import FirstPoleHorizontalDContradiction
import FirstPoleHorizontalSeries
import FirstPoleHorizontalLarge
import FirstPoleHorizontalDominant
import FirstPoleHorizontalBound
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`FirstPoleHorizontalFrame, `FirstPoleHorizontalBasics, `FirstPoleHorizontalSquare, `FirstPoleHorizontalPoint, `FirstPoleHorizontalDValues, `FirstPoleHorizontalLimit, `FirstPoleHorizontalDScale, `FirstPoleHorizontalDWeighted, `FirstPoleHorizontalDSum, `FirstPoleHorizontalDContradiction, `FirstPoleHorizontalSeries, `FirstPoleHorizontalLarge, `FirstPoleHorizontalDominant, `FirstPoleHorizontalBound]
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
