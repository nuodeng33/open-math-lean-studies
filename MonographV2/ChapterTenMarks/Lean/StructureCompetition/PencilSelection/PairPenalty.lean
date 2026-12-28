module

public import StructureCompetition.PencilSelection.ChartEstimate

/-!
# Both penalty formulas for the full same-degree model

PAIR-OBSTRUCTION.md §§5–6, (8), (9) and (10). At a moving target
the maximum of the penalized infimum admits a uniform linear comparison.
At a fixed target we use the essential supremum and obtain the precise
zero-error equivalence.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def movingError (R : RawPencil → Prop) :=
  sSup (Set.range (fun v : Directions44 => sInf (restrictedCosts R (asVector v))))

theorem moving_chart {R : RawPencil → Prop} (hr : ∀ Q, GuardedMarks Q → R Q) :
    movingError R = chartError := by
  unfold movingError chartError
  simp_rw [restricted_penalty hr]

theorem moving_greatest {R : RawPencil → Prop} (hr : ∀ Q, GuardedMarks Q → R Q) :
    IsGreatest (Set.range (fun v : Directions44 => sInf (restrictedCosts R (asVector v))))
      (movingError R) := by
  rw [moving_chart hr]
  simp_rw [← restricted_penalty hr]
  exact chart_greatest

theorem pair_penalty :
    SMap comparisonFactor ∧
    (∀ Q : RawPencil, 0 < comparisonFactor (packed Q.f Q.g) ∧ ∀ z ∈ Q.old,
      markedCost (coefficients (Q.f*Q.g+z)) ≤ pairPenalty Q z) ∧
    (∀ S : Set TrialSpace, IsCompact S → (∀ x ∈ S, GuardedTrial x) →
      ∃ L : ℝ, ∀ x ∈ S, 0 < comparisonFactor x ∧ comparisonFactor x ≤ L) ∧
    ∃ C > (0:ℝ), ∀ R : RawPencil → Prop, (∀ Q, GuardedMarks Q → R Q) →
      fullError ≤ worstPrice R ∧ (fullError = 0 ↔ worstPrice R = 0) ∧
      (∀ y : Ambient, Metric.infDist y (closure markedImage) = sInf (restrictedCosts R y)) ∧
      fullError ≤ movingError R ∧ movingError R ≤ C*fullError := by
  obtain ⟨hs,hp,hc⟩ := marked_comparison
  obtain ⟨_,C,hC,_,hu⟩ := chart_linear
  refine ⟨hs,hp,hc,C,hC,fun R hr => ?_⟩
  rw [moving_chart hr]
  exact ⟨(full_penalty hr).1,(full_penalty hr).2,restricted_penalty hr,hu⟩

end
end StructureCompetition.PencilSelection
