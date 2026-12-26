import SegmentTransfer.PrintedTable
import Lean

open Lean Elab Command

set_option maxHeartbeats 0
set_option format.width 1000000

-- All local declarations, including private helpers and generated recursors.
run_cmd do
  let env ← getEnv
  let included := fun n => #[`SegmentTransfer.KroneckerDet, `SegmentTransfer.KronMat, `SegmentTransfer.TemplateCore, `SegmentTransfer.TemplateVerify, `SegmentTransfer.TemplateBridge, `SegmentTransfer.PrintedSource, `SegmentTransfer.PrintedRow0, `SegmentTransfer.PrintedRow1, `SegmentTransfer.PrintedRow2, `SegmentTransfer.PrintedRow3, `SegmentTransfer.PrintedRow4, `SegmentTransfer.PrintedRow5, `SegmentTransfer.PrintedRow6, `SegmentTransfer.PrintedRow7, `SegmentTransfer.PrintedTable].contains n
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless included mod do continue
    logInfo m!"MODULE {mod} {data.constants.size}"
    for info in data.constants do
      let name := info.name
      let axs ← collectAxioms name
      unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains ·) do
        throwError "unexpected axioms: {name} {axs}"
      let deps := info.getUsedConstantsAsSet.toList.filter fun c =>
        match env.getModuleIdxFor? c with
        | some i => included env.header.moduleNames[i]! ||
            (`BudgetAsymptotics).isPrefixOf env.header.moduleNames[i]! ||
            (`MatrixCertificates).isPrefixOf env.header.moduleNames[i]! ||
            (`Connections).isPrefixOf env.header.moduleNames[i]!
        | none => false
      let line := (← findDeclarationRanges? name).map (·.selectionRange.pos.line)
      let row := Json.mkObj [
        ("module", toJson mod.toString), ("name", toJson name.toString),
        ("line", toJson line), ("theorem", toJson info.isTheorem),
        ("axioms", toJson (axs.map Name.toString)),
        ("uses", toJson ((deps.mergeSort Name.lt).map Name.toString))]
      logInfo m!"DECL {row.compress}"
      elabCommand (← `(#print axioms $(mkIdent name)))
