module
import all CF249.Block0023
import all CF249.Block0024
import all CF249.Block0025
import all CF249.Block0026
import all CF249.Block0027
import all CF249.Block0028
import all CF249.Block0029
import all CF249.Block0030
import all CF249.Block0031
import all CF249.Block0032
import all CF249.Block0033
import all CF249.Block0034
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`CF249.Block0023, `CF249.Block0024, `CF249.Block0025, `CF249.Block0026, `CF249.Block0027, `CF249.Block0028, `CF249.Block0029, `CF249.Block0030, `CF249.Block0031, `CF249.Block0032, `CF249.Block0033, `CF249.Block0034]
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
