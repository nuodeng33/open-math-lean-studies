import MAISO4Expressions
import MAISO4Rows
/-! # Finite extraction for the local minima of an actual objective
Local minimum *values* in a second-countable space are countable. A
univariate sign program accepting only countably many values accepts only
test roots. This does not require critical points to be isolated. -/
open scoped BigOperators Classical Topology
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
namespace MAIS.O4.Select
noncomputable section
variable {ι : Type} {m n : ℕ}

open Set Filter MeasureTheory TopologicalSpace
open private MAIS.RealQuantifierElimination.run_eventually_eq_of_not_mem_testRoots from MAISRealQuantifierElimination

theorem local_countable {A : Type} [TopologicalSpace A] [SecondCountableTopology A] (f : A → ℝ) :
    {z : ℝ | ∃ u, IsLocalMin f u ∧ f u = z}.Countable := by
  apply ((countable_countableBasis A).image (fun U => sInf (f '' U))).mono
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨U,hU,hi,ht⟩ := (isBasis_countableBasis A).mem_nhds_iff.mp
    (show {v | f u ≤ f v} ∈ 𝓝 u from hu)
  have hl : IsLeast (f '' U) (f u) := by
    refine ⟨⟨u,hi,rfl⟩,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact ht hv
  exact ⟨U,hU,hl.csInf_eq⟩

theorem finite_of_countable (t : SignTree (Option ι) Bool) (x : ι → ℝ)
    (hc : {z : ℝ | t.run (fun i => Option.elim i z x) = true}.Countable) :
    {z : ℝ | t.run (fun i => Option.elim i z x) = true}.Finite := by
  refine (testRoots t x).finite_toSet.subset ?_
  intro z hz
  by_contra hn
  have h := MAIS.RealQuantifierElimination.run_eventually_eq_of_not_mem_testRoots t x (z := z) hn
  have hs : {y : ℝ | t.run (fun i => Option.elim i y x) = true} ∈ 𝓝 z :=
    h.mono fun y hy => hy.trans hz
  exact (Measure.measure_pos_of_mem_nhds (volume : Measure ℝ) hs).ne' (hc.measure_zero volume)
#print axioms local_countable
#print axioms finite_of_countable

end
end MAIS.O4.Select
