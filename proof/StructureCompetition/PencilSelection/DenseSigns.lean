module

public import StructureCompetition.PencilSelection.PolynomialNull

/-!
# Dense semialgebraic sets have conull interior

PAIR-OBSTRUCTION.md §6. A finite polynomial sign description
is locally constant away from the zero sets of its nontrivial
tests. The interior formulation also permits a direct passage
to surface measure without a measurable choice of witnesses.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open MeasureTheory RealProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem polynomial_ae_sign (f : PolyRing E) :
    ∀ᵐ x ∂μ, ∀ᶠ y in 𝓝 x, SameSign (point x f) (point y f) := by
  by_cases ht : ∃ x, f.val x ≠ 0
  · obtain ⟨a,ha⟩ := ht
    filter_upwards [polynomial_ae_ne μ f.property ha] with x hx
    have hc := (polynomial_continuous f.property).continuousAt (x := x)
    rcases lt_or_gt_of_ne hx with h|h
    · filter_upwards [hc.eventually (gt_mem_nhds h)] with y hy
      change f.val y < 0 at hy
      change SameSign (f.val x) (f.val y)
      exact ⟨iff_of_false h.not_gt hy.not_gt,iff_of_true h hy⟩
    filter_upwards [hc.eventually (lt_mem_nhds h)] with y hy
    change 0 < f.val y at hy
    change SameSign (f.val x) (f.val y)
    exact ⟨iff_of_true h hy,iff_of_false h.not_gt hy.not_gt⟩
  push Not at ht
  refine ae_of_all μ (fun x => Eventually.of_forall (fun y => ?_))
  change SameSign (f.val x) (f.val y)
  rw [ht x,ht y]

theorem semi_ae_constant {P : E → Prop} (hp : Semi P) :
    ∀ᵐ x ∂μ, ∀ᶠ y in 𝓝 x, P x ↔ P y := by
  obtain ⟨S,hs⟩ := hp
  have he : ∀ᵐ x ∂μ, ∀ f ∈ S, ∀ᶠ y in 𝓝 x, SameSign (point x f) (point y f) :=
    (Finset.eventually_all _).mpr (fun f _ => polynomial_ae_sign μ f)
  filter_upwards [he] with x hx
  have hu : ∀ᶠ y in 𝓝 x, Agrees S (point x) (point y) :=
    (Finset.eventually_all S).mpr hx
  exact hu.mono (fun y hy => hs x y hy)

theorem semi_dense_interior {S : Set E} (hp : Semi (fun x => x ∈ S)) (hd : Dense S) :
    ∀ᵐ x ∂μ, x ∈ interior S := by
  filter_upwards [semi_ae_constant μ hp] with x hx
  obtain ⟨y,hy,he⟩ := ((mem_closure_iff_frequently.mp (hd x)).and_eventually hx).exists
  exact mem_interior_iff_mem_nhds.mpr (hx.mono (fun _ hu => hu.mp (he.mpr hy)))

end
end StructureCompetition.PencilSelection
