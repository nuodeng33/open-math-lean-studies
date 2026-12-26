module
import all TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import all TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coefficients
import all TauCeti.AlgebraicTopology.Singular.Coefficients.Bockstein
import all TauCeti.Algebra.Category.ModuleCat.ZModCoefficientSequence
import all TauCeti.Algebra.Homology.Linear
import all TauCeti.AlgebraicTopology.Singular.Coefficients.ZModCoefficientSequence
import all TauCeti.Algebra.Category.ModuleCat.AB
import all TauCeti.Algebra.GroupWithZero.Basic
import all TauCeti.Algebra.Module.Torsion.Basic
import all TauCeti.GroupTheory.Index.Exact
import all TauCeti.Algebra.Module.Submodule.Pointwise
import all TauCeti.LinearAlgebra.Submodule.Quotient
import all TauCeti.Algebra.Ring.Subgroup
import all TauCeti.RingTheory.Ideal.Span.Pair
import all TauCeti.RingTheory.Regular.Pair
import all TauCeti.RingTheory.Ideal.Operations
import all TauCeti.RingTheory.Ideal.Extended
import all TauCeti.RingTheory.Artinian.Module
import all TauCeti.RingTheory.Regular.IsSMulRegular
import all TauCeti.RingTheory.QuotSMulTop
import all TauCeti.Algebra.Module.Submodule.OrbitRelQuotient
import all TauCeti.Algebra.Exact.Ladder
import all TauCeti.Algebra.Module.Torsion.Map
import all TauCeti.Algebra.Module.Torsion.Snake
import all TauCeti.RingTheory.Spectrum.Prime.Point
import all TauCeti.RingTheory.Finiteness.Nakayama.Basic
import all TauCeti.Algebra.Module.Torsion.Int
import all TauCeti.AlgebraicTopology.Singular.Coefficients.PrimeField
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let targets : Array String := #["TauCeti.Algebra.Category.ModuleCat.ChangeOfRings", "TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coefficients", "TauCeti.AlgebraicTopology.Singular.Coefficients.Bockstein", "TauCeti.Algebra.Category.ModuleCat.ZModCoefficientSequence", "TauCeti.Algebra.Homology.Linear", "TauCeti.AlgebraicTopology.Singular.Coefficients.ZModCoefficientSequence", "TauCeti.Algebra.Category.ModuleCat.AB", "TauCeti.Algebra.GroupWithZero.Basic", "TauCeti.Algebra.Module.Torsion.Basic", "TauCeti.GroupTheory.Index.Exact", "TauCeti.Algebra.Module.Submodule.Pointwise", "TauCeti.LinearAlgebra.Submodule.Quotient", "TauCeti.Algebra.Ring.Subgroup", "TauCeti.RingTheory.Ideal.Span.Pair", "TauCeti.RingTheory.Regular.Pair", "TauCeti.RingTheory.Ideal.Operations", "TauCeti.RingTheory.Ideal.Extended", "TauCeti.RingTheory.Artinian.Module", "TauCeti.RingTheory.Regular.IsSMulRegular", "TauCeti.RingTheory.QuotSMulTop", "TauCeti.Algebra.Module.Submodule.OrbitRelQuotient", "TauCeti.Algebra.Exact.Ladder", "TauCeti.Algebra.Module.Torsion.Map", "TauCeti.Algebra.Module.Torsion.Snake", "TauCeti.RingTheory.Spectrum.Prime.Point", "TauCeti.RingTheory.Finiteness.Nakayama.Basic", "TauCeti.Algebra.Module.Torsion.Int", "TauCeti.AlgebraicTopology.Singular.Coefficients.PrimeField"]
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
