module
import all BReflection.TransferExtra.Sys272CompactInit
import all BReflection.TransferExtra.Sys272CompactBatch0000
import all BReflection.TransferExtra.Sys272CompactBatch0001
import all BReflection.TransferExtra.Sys272CompactBatch0002
import all BReflection.TransferExtra.Sys272CompactBatch0003
import all BReflection.TransferExtra.Sys272CompactBatch0004
import all BReflection.TransferExtra.Sys272CompactBatch0005
import all BReflection.TransferExtra.Sys272CompactBatch0006
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`BReflection.TransferExtra.Sys272CompactInit, `BReflection.TransferExtra.Sys272CompactBatch0000, `BReflection.TransferExtra.Sys272CompactBatch0001, `BReflection.TransferExtra.Sys272CompactBatch0002, `BReflection.TransferExtra.Sys272CompactBatch0003, `BReflection.TransferExtra.Sys272CompactBatch0004, `BReflection.TransferExtra.Sys272CompactBatch0005, `BReflection.TransferExtra.Sys272CompactBatch0006]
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
