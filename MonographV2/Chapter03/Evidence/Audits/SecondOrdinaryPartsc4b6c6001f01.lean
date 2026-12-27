import SecondFiniteChartPacked007
import SecondFiniteChartPacked008
import SecondFiniteChartPacked009
import SecondFiniteChartPacked010
import SecondFiniteChartPacked011
import SecondFiniteChartRetained1
import SecondFiniteChartPacked014
import SecondFiniteChartPacked015
import SecondFiniteChartPacked016
import SecondFiniteChartPacked017
import SecondFiniteChartPacked018
import SecondFiniteChartPacked019
import SecondFiniteChartRetained2
import SecondFiniteChartPacked020
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`SecondFiniteChartPacked007, `SecondFiniteChartPacked008, `SecondFiniteChartPacked009, `SecondFiniteChartPacked010, `SecondFiniteChartPacked011, `SecondFiniteChartRetained1, `SecondFiniteChartPacked014, `SecondFiniteChartPacked015, `SecondFiniteChartPacked016, `SecondFiniteChartPacked017, `SecondFiniteChartPacked018, `SecondFiniteChartPacked019, `SecondFiniteChartRetained2, `SecondFiniteChartPacked020]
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
