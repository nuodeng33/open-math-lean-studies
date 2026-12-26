import Ch4.ExactSingular
import DropUnion.MovingGramAnnihilator
import Ch4.FlagProjector
import Ch4.PrefixTaylor
import Ch4.TaylorSpace
import Ch4.FlagSpaces
import Ch4.TaylorA
import Ch4.TaylorB
import Ch4.TaylorC
import Ch4.TaylorDerivative
import Ch4.TaylorInverse
import Ch4.TaylorBranches
import Ch4.BranchCurve
import Ch4.FlagTerminal
import Ch4.CompleteFlag
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let targets : Array String := #["Ch4.ExactSingular", "DropUnion.MovingGramAnnihilator", "Ch4.FlagProjector", "Ch4.PrefixTaylor", "Ch4.TaylorSpace", "Ch4.FlagSpaces", "Ch4.TaylorA", "Ch4.TaylorB", "Ch4.TaylorC", "Ch4.TaylorDerivative", "Ch4.TaylorInverse", "Ch4.TaylorBranches", "Ch4.BranchCurve", "Ch4.FlagTerminal", "Ch4.CompleteFlag"]
  let mut found := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless targets.contains mod.toString do continue
    found := found + 1
    logInfo m!"MODULE {mod} {data.constants.size}"
    for info in data.constants do
      let name := info.name
      let axs ← collectAxioms name
      unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains ·) do
        throwError "unexpected axioms: {name} {axs}"
      let row := Json.mkObj [
        ("module", toJson mod.toString), ("name", toJson name.toString),
        ("theorem", toJson info.isTheorem),
        ("axioms", toJson (axs.map Name.toString))]
      logInfo m!"DECL {row.compress}"
      elabCommand (← `(#print axioms $(mkIdent name)))
  unless found == targets.size do throwError "missing imports: {found} of {targets.size}"
