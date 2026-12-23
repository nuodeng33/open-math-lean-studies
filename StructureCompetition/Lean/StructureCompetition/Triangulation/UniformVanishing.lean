module

public import StructureCompetition.Triangulation.UniformDegree

/-! PROPER-CORE §1. A common degree bound for nonzero polynomials vanishing on the thin fibers. -/
@[expose] public section
namespace StructureCompetition.Triangulation
open Set Filter Topology RealProjection SemiGeometry Intrinsic.Marked
noncomputable section
open scoped Classical

open MvPolynomial

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    [FiniteDimensional ℝ E]

theorem uniform_vanishing {P : E × (ι → ℝ) → Prop} (h : Semi P) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ a : E, interior {x | P (a,x)} = ∅ →
      ∃ p : MvPolynomial ι ℝ, p ≠ 0 ∧ p.totalDegree ≤ D ∧ ∀ x, P (a,x) → eval x p = 0 := by
  obtain ⟨S,hs⟩ := h
  choose d hd using fun p : PolyRing (E × (ι → ℝ)) => degree_uniform (f := p.val) p.property
  refine ⟨max 1 (∑ p ∈ S, d p),le_max_left _ _,?_⟩
  intro a thin
  choose q hq val using fun p => hd p a
  let T := S.filter fun p => q p ≠ 0
  refine ⟨∏ p ∈ T, q p,Finset.prod_ne_zero_iff.mpr (fun p hp =>
    (Finset.mem_filter.mp hp).2),?_,?_⟩
  · refine (totalDegree_finsetProd T q).trans ?_
    have le : ∑ p ∈ T, (q p).totalDegree ≤ ∑ p ∈ T, d p :=
      Finset.sum_le_sum fun p _ => hq p
    exact le.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => Nat.zero_le _)).trans (le_max_right _ _))
  intro x hx
  rw [eval_prod]
  by_contra ne
  have nonzero := Finset.prod_ne_zero_iff.mp ne
  have signs : ∀ᶠ y in 𝓝 x, Agrees S (point (a,x)) (point (a,y)) := by
    refine (eventually_all_finset S).mpr ?_
    intro p hp
    change ∀ᶠ y in 𝓝 x, SameSign (p.val (a,x)) (p.val (a,y))
    by_cases zero : q p = 0
    · have van (z : ι → ℝ) : p.val (a,z) = 0 := by rw [← val p z,zero,map_zero]
      exact Eventually.of_forall fun y => by rw [van x,van y]
    have hn : p.val (a,x) ≠ 0 := by
      rw [← val p x]
      exact nonzero p (Finset.mem_filter.mpr ⟨hp,zero⟩)
    have hc : Continuous (fun y => p.val (a,y)) :=
      (poly_continuous (f := p.val) p.property).comp (continuous_const.prodMk continuous_id)
    exact sign_near hc hn
  have hi : x ∈ interior {y | P (a,y)} :=
    mem_interior_iff_mem_nhds.mpr (signs.mono fun _ sy => (hs _ _ sy).mp hx)
  rw [thin] at hi
  exact hi

end
end StructureCompetition.Triangulation
