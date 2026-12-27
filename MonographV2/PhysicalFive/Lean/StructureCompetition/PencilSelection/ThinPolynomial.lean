module

public import StructureCompetition.PencilSelection.SevenFlag

/-!
# A single vanishing polynomial from a finite sign formula

SEVEN-COMPETITION.md §1. On a semialgebraic set of empty interior,
some nontrivial test must vanish at each point. Multiplying all
nontrivial tests gives a polynomial nonzero almost everywhere.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open RealProjection MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem sign_near (f : PolyRing E) (x : E) (hx : f.val x ≠ 0) :
    ∀ᶠ y in 𝓝 x, SameSign (point x f) (point y f) := by
  have hc := (polynomial_continuous f.property).continuousAt (x := x)
  rcases lt_or_gt_of_ne hx with h|h
  · filter_upwards [hc.eventually (gt_mem_nhds h)] with y hy
    change f.val y < 0 at hy
    exact ⟨iff_of_false h.not_gt hy.not_gt,iff_of_true h hy⟩
  filter_upwards [hc.eventually (lt_mem_nhds h)] with y hy
  change 0 < f.val y at hy
  exact ⟨iff_of_true h hy,iff_of_false h.not_gt hy.not_gt⟩

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem sign_product (S : Finset (PolyRing E)) :
    ∃ f : E → ℝ, IsPoly f ∧ (∀ᵐ x ∂μ, f x ≠ 0) ∧
      ∀ x, f x ≠ 0 → ∀ᶠ y in 𝓝 x, Agrees S (point x) (point y) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 1,.const _,ae_of_all μ (fun _ => one_ne_zero),
      fun _ _ => Eventually.of_forall (fun _ _ h => (Finset.notMem_empty _ h).elim)⟩
  | @insert g S _ ih =>
    obtain ⟨f,hf,ha,he⟩ := ih
    by_cases hg : ∃ a, g.val a ≠ 0
    · obtain ⟨a,hg⟩ := hg
      refine ⟨_,hf.mul g.property,?_,?_⟩
      · filter_upwards [ha,polynomial_ae_ne μ g.property hg] with x hx hy
        exact mul_ne_zero hx hy
      intro x hx
      obtain ⟨hf',hg'⟩ := mul_ne_zero_iff.mp hx
      filter_upwards [he x hf',sign_near g x hg'] with y hy hh
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl|ht
      · exact hh
      exact hy _ ht
    push Not at hg
    refine ⟨_,hf,ha,fun x hx => (he x hx).mono (fun y hy r hr => ?_)⟩
    rcases Finset.mem_insert.mp hr with rfl|ht
    · change SameSign (r.val x) (r.val y)
      rw [hg,hg]
    exact hy _ ht

theorem thin_zero {S : Set E} (h : Semi (fun x => x ∈ S)) (hi : interior S = ∅) :
    ∃ f : E → ℝ, IsPoly f ∧ (∀ᵐ x ∂μ, f x ≠ 0) ∧ ∀ x ∈ closure S, f x = 0 := by
  obtain ⟨T,ht⟩ := h
  obtain ⟨f,hf,ha,he⟩ := sign_product μ T
  refine ⟨f,hf,ha,fun _ hx => closure_minimal ?_
    (isClosed_eq (polynomial_continuous hf) continuous_const) hx⟩
  intro x hx
  change f x = 0
  by_contra hn
  have hh : x ∈ interior S :=
    mem_interior_iff_mem_nhds.mpr ((he x hn).mono (fun y hy => (ht x y hy).mp hx))
  exact Set.notMem_empty x (hi ▸ hh)

end
end StructureCompetition.PencilSelection
