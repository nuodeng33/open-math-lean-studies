module
import all TauCeti.CategoryTheory.Subfunctor.Basic
import all TauCeti.LinearAlgebra.Projection
import all TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import all TauCeti.LinearAlgebra.QuadraticForm.Radical
import all TauCeti.AlgebraicTopology.Singular.Sphere
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let targets : Array String := #["TauCeti.CategoryTheory.Subfunctor.Basic", "TauCeti.LinearAlgebra.Projection", "TauCeti.LinearAlgebra.BilinearForm.Orthogonal", "TauCeti.LinearAlgebra.QuadraticForm.Radical", "TauCeti.AlgebraicTopology.Singular.Sphere"]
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
