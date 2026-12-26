module
import all TauCeti.LinearAlgebra.Basis.Basic
import all TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import all TauCeti.Algebra.Category.ModuleCat.Colimits
import all TauCeti.Topology.PathSpace.Moore.Comparison.HomotopyGroup
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let targets : Array String := #["TauCeti.LinearAlgebra.Basis.Basic", "TauCeti.AlgebraicTopology.FundamentalGroup.Basic", "TauCeti.Algebra.Category.ModuleCat.Colimits", "TauCeti.Topology.PathSpace.Moore.Comparison.HomotopyGroup"]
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
