module
import all BReflection.TransferExtra.Sys158Part003
import all BReflection.TransferExtra.Sys158
import all BReflection.TransferExtra.Sys162Part000
import all BReflection.TransferExtra.Sys162Part001
import all BReflection.TransferExtra.Sys162Part002
import all BReflection.TransferExtra.Sys162Part003
import all BReflection.TransferExtra.Sys162
import all BReflection.TransferCerts.Batch11
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`BReflection.TransferExtra.Sys158Part003, `BReflection.TransferExtra.Sys158, `BReflection.TransferExtra.Sys162Part000, `BReflection.TransferExtra.Sys162Part001, `BReflection.TransferExtra.Sys162Part002, `BReflection.TransferExtra.Sys162Part003, `BReflection.TransferExtra.Sys162, `BReflection.TransferCerts.Batch11]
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
