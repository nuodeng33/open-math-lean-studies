import FirstPoleTraceCut
import FirstPoleTheta
import FirstPoleAxisFactor
import FirstPoleFreeRanks
import FirstPolePoleCases
import FirstPoleTermPlane
import FirstPoleHiddenShared
import FirstPoleRatioOnly
import FirstPoleSlopeRank
import FirstPoleHiddenTop
import FirstPoleBoundRead
import FirstPoleVisibleRank
import FirstPoleRatioUpper
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`FirstPoleTraceCut, `FirstPoleTheta, `FirstPoleAxisFactor, `FirstPoleFreeRanks, `FirstPolePoleCases, `FirstPoleTermPlane, `FirstPoleHiddenShared, `FirstPoleRatioOnly, `FirstPoleSlopeRank, `FirstPoleHiddenTop, `FirstPoleBoundRead, `FirstPoleVisibleRank, `FirstPoleRatioUpper]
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
