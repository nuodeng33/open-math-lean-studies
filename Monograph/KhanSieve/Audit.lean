module

import all KhanSieve.Advance
import all KhanSieve.Budgets
import all KhanSieve.Closing
import all KhanSieve.Closure
import all KhanSieve.Cost
import all KhanSieve.Drop
import all KhanSieve.Eleven
import all KhanSieve.EndPair
import all KhanSieve.FinalTest
import all KhanSieve.FinalWindow
import all KhanSieve.Four
import all KhanSieve.Growth
import all KhanSieve.HighProduct
import all KhanSieve.Main
import all KhanSieve.Mixed
import all KhanSieve.Pairing
import all KhanSieve.Pass
import all KhanSieve.PathCheck
import all KhanSieve.Recorded
import all KhanSieve.RepeatBound
import all KhanSieve.Repeated
import all KhanSieve.Rows
import all KhanSieve.Scaling
import all KhanSieve.Special
import all KhanSieve.Square
import all KhanSieve.StepTest
import all KhanSieve.Sweep
import all KhanSieve.Ten
import all KhanSieve.TerminalRanks
import all KhanSieve.Thirteen
import all KhanSieve.Three
import all KhanSieve.Tilted
import all KhanSieve.TopFee
import all KhanSieve.Twelve
import all KhanSieve.TwoClean
import all KhanSieve.Window
import Lean

open Lean Elab Command

set_option maxHeartbeats 0
set_option format.width 1000000

-- Include private proofs, constructors and compiler-generated helpers.
run_cmd do
  let env ← getEnv
  let localMod := fun n => (`KhanSieve).isPrefixOf n
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless localMod mod do continue
    logInfo m!"MODULE {mod} {data.constants.size}"
    for info in data.constants do
      let name := info.name
      let axs ← collectAxioms name
      unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains ·) do
        throwError "unexpected axioms: {name} {axs}"
      let deps := info.getUsedConstantsAsSet.toList.filter fun c =>
        match env.getModuleIdxFor? c with
        | some i => localMod env.header.moduleNames[i]! ||
            (`KhanBounds).isPrefixOf env.header.moduleNames[i]! ||
            (`ReverseBounds).isPrefixOf env.header.moduleNames[i]! ||
            (`MatrixCertificates).isPrefixOf env.header.moduleNames[i]! ||
            (`BudgetAsymptotics).isPrefixOf env.header.moduleNames[i]! ||
            (`TaperedConstruction).isPrefixOf env.header.moduleNames[i]! ||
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
