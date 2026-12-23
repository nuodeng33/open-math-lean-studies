module

public import StructureCompetition.PencilSelection.ConeGap

/-!
# Uniform cone comparison in every fixed degree

SEVEN-COMPETITION.md §1. The constant is chosen before the two sets,
the error bound and the exceptional polynomial. The larger set alone
needs to be invariant under nonzero scaling.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def ConeEstimate (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (d : ℕ) (C : ℝ) :=
  ∀ A B : Set E, ∀ e, ConeFit A e → B ⊆ A → (0:E) ∈ closure B →
    ∀ f ∈ testSpace E d, f ≠ 0 → (∀ y ∈ A \ B, f y = 0) →
      ∀ v : E, ‖v‖ = 1 → Metric.infDist v A ≤ Metric.infDist v B ∧
        Metric.infDist v B ≤ C*e

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]
include μ

theorem cone_estimate (d : ℕ) : ∃ C > (0:ℝ), ConeEstimate E d C := by
  obtain ⟨b,hb,hu,he⟩ := radius_by_degree μ d
  refine ⟨2/b,by positivity,?_⟩
  intro A B e ha hs hz f hf hn hc v hv
  have hB : B.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn,closure_empty] at hz
    exact Set.notMem_empty _ hz
  refine ⟨Metric.infDist_le_infDist_of_subset hs hB,
    ha.compare (he f hf hn) hb hu hc hv ?_⟩
  have hm := Metric.infDist_le_dist_of_mem (x := v) hz
  rwa [Metric.infDist_closure,dist_zero_right,hv] at hm

omit [MeasurableSpace E] [BorelSpace E] μ [μ.IsAddHaarMeasure] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] in
theorem embedded_distance {F : Type*} [PseudoMetricSpace F] (i : E → F)
    (hi : Isometry i) {S : Set E} (h : S.Nonempty) (x : E) :
    Metric.infDist x S = Metric.infDist (i x) (i '' S) := by
  apply le_antisymm
  · refine (Metric.le_infDist (h.image i)).mpr ?_
    rintro _ ⟨y,hy,rfl⟩
    rw [hi.dist_eq]
    exact Metric.infDist_le_dist_of_mem hy
  refine (Metric.le_infDist h).mpr (fun y hy => ?_)
  rw [← hi.dist_eq x y]
  exact Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem i hy)

end
end StructureCompetition.PencilSelection
