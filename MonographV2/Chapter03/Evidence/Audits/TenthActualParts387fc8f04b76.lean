module
import all ABCArchive.ReflectionFreeTenthG
import all BReflection.TransferCerts.Batch06
import all BReflection.TransferCerts.Batch08
import all BReflection.TransferCerts.Batch13
import all BReflection.TransferCerts.Batch01
import all BReflection.TransferCerts.Batch02
import all BReflection.TransferCerts.Batch07
import all BReflection.TransferCerts.Batch09
import all BReflection.TransferCerts.Batch12
import all BReflection.TransferCerts.Batch03
import all BReflection.TransferExtra.Sys155
import all BReflection.TransferExtra.Sys158Part000
import all BReflection.TransferExtra.Sys158Part001
import all BReflection.TransferExtra.Sys158Part002
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`ABCArchive.ReflectionFreeTenthG, `BReflection.TransferCerts.Batch06, `BReflection.TransferCerts.Batch08, `BReflection.TransferCerts.Batch13, `BReflection.TransferCerts.Batch01, `BReflection.TransferCerts.Batch02, `BReflection.TransferCerts.Batch07, `BReflection.TransferCerts.Batch09, `BReflection.TransferCerts.Batch12, `BReflection.TransferCerts.Batch03, `BReflection.TransferExtra.Sys155, `BReflection.TransferExtra.Sys158Part000, `BReflection.TransferExtra.Sys158Part001, `BReflection.TransferExtra.Sys158Part002]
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
