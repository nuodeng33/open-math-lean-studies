module
import all CF249.Block0035
import all CF249.Block0036
import all CF249.Block0037
import all CF249.Block0038
import all CF249.Block0039
import all CF249.Block0040
import all CF249.Block0041
import all CF249.Block0042
import all CF249.Block0043
import all CF249.Block0044
import all CF249.Block0045
import all CF249.Block0046
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`CF249.Block0035, `CF249.Block0036, `CF249.Block0037, `CF249.Block0038, `CF249.Block0039, `CF249.Block0040, `CF249.Block0041, `CF249.Block0042, `CF249.Block0043, `CF249.Block0044, `CF249.Block0045, `CF249.Block0046]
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
