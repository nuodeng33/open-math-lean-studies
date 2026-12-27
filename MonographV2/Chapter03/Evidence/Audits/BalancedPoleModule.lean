module
import all BReflection.BalancedPoleModel
import all BReflection.KroneckerSoundness
import all BReflection.KroneckerTree
import all BReflection.GaussModCoprime
import all BReflection.BalancedPoleBranches
import all BReflection.BalancedPoleElimB4
import all BReflection.BalancedConstantPole
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`BReflection.BalancedPoleModel, `BReflection.KroneckerSoundness, `BReflection.KroneckerTree, `BReflection.GaussModCoprime, `BReflection.BalancedPoleBranches, `BReflection.BalancedPoleElimB4, `BReflection.BalancedConstantPole]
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
