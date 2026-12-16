import MAISO4Expressions
import Mathlib.FieldTheory.AlgebraicClosure

/-! # Every extracted root has the promised coefficient field
We use exactly the projection engine's univariate test polynomials. -/
open scoped BigOperators Classical Topology
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
namespace MAIS.O4.Select
noncomputable section
variable {ι : Type} {m n : ℕ}

open MAIS.ParametricPolynomials
open private MAIS.RealQuantifierElimination.specialize_splitPolynomial from MAISRealQuantifierElimination

theorem algebraic_finiteValues (t : SignTree (Option ι) Bool)
    (x : ι → ℝ) (hx : ∀ i, IsAlgebraic ℚ (x i)) {z : ℝ}
    (hz : z ∈ finiteValues t x) : IsAlgebraic ℚ z := by
  have h := (Finset.mem_filter.mp hz).1
  rw [testRoots] at h
  obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp h
  rw [MAIS.RealQuantifierElimination.specialize_splitPolynomial] at hp
  let A := algebraicClosure ℚ ℝ
  let y : ι → A := fun i => ⟨x i,mem_algebraicClosure_iff.mpr (hx i)⟩
  let v : MvPolynomial ι ℚ →ₐ[ℚ] A := MvPolynomial.aeval y
  let e : A →ₐ[ℚ] ℝ := IsScalarTower.toAlgHom ℚ A ℝ
  let q := (MvPolynomial.optionEquivLeft ℚ ι p).map v.toRingHom
  have he : (algebraMap A ℝ).comp v.toRingHom = (MvPolynomial.aeval x).toRingHom := by
    have hcomp : e.comp v = MvPolynomial.aeval x := by
      rw [show v = MvPolynomial.aeval y from rfl, MvPolynomial.comp_aeval]
      rfl
    exact congrArg AlgHom.toRingHom hcomp
  have hroot : z ∈ q.rootSet ℝ := by
    rw [Polynomial.rootSet_def,Polynomial.aroots_def]
    unfold q
    rw [Polynomial.map_map,he]
    exact hp
  exact (isAlgebraic_of_mem_rootSet hroot).restrictScalars ℚ
#print axioms algebraic_finiteValues

end
end MAIS.O4.Select
