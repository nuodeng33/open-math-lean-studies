module

public import StructureCompetition.PencilSelection.TargetPenalty

/-!
# A pointwise and essential bound for the full worst seven-product error

PAIR-OBSTRUCTION.md §6, equation (9). The approximation cost is
continuous on the full target sphere. A bound almost everywhere
therefore gives the same bound everywhere, even when the exact
weak-pair infimum itself has no chosen continuous minimizers.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open MeasureTheory

theorem full_cost_continuous : Continuous (fun v : Directions44 => fullCost (asVector v)) :=
  (Metric.continuous_infDist_pt _).comp vector_continuous

theorem marked_cost_continuous : Continuous (fun v : Directions44 => markedCost (asVector v)) :=
  (Metric.continuous_infDist_pt _).comp vector_continuous

theorem full_greatest :
    IsGreatest (Set.range (fun v : Directions44 => fullCost (asVector v))) fullError := by
  let := directions_nonempty
  exact (isCompact_range full_cost_continuous).isGreatest_sSup (Set.range_nonempty _)

theorem chart_greatest :
    IsGreatest (Set.range (fun v : Directions44 => markedCost (asVector v))) chartError := by
  let := directions_nonempty
  exact (isCompact_range marked_cost_continuous).isGreatest_sSup (Set.range_nonempty _)

theorem full_error_nonneg : 0 ≤ fullError := by
  obtain ⟨v,hv⟩ := full_greatest.1
  exact hv ▸ (show 0 ≤ fullCost (asVector v) from Metric.infDist_nonneg)

theorem full_error_le_chart : fullError ≤ chartError := by
  obtain ⟨v,hv⟩ := full_greatest.1
  rw [← hv]
  exact (full_le_marked _).trans (chart_greatest.2 ⟨v,rfl⟩)

theorem chart_error_le_one : chartError ≤ 1 := by
  obtain ⟨v,hv⟩ := chart_greatest.1
  rw [← hv]
  exact (markedCost_norm _).trans_eq (vector_norm v)

variable (R : RawPencil → Prop)

theorem price_ae_bound :
    ∀ᵐ v ∂angleMeasure, fixedPrice R v ≤ worstPrice R :=
  ae_le_essSup ⟨1,ae_of_all _ (fixed_upper R)⟩

theorem marked_le_worst (v : Directions44) :
    markedCost (asVector v) ≤ worstPrice R := by
  have he : ∀ᵐ w ∂angleMeasure, markedCost (asVector w) ≤ worstPrice R :=
    (price_ae_bound R).mono (fun w hw => (fixed_lower R w).trans hw)
  let : angleMeasure.IsOpenPosMeasure := by unfold angleMeasure; infer_instance
  have hd := Measure.dense_of_ae he
  exact (isClosed_le marked_cost_continuous continuous_const).closure_subset (hd v)

theorem worst_le (c : ℝ) (hc : ∀ᵐ v ∂angleMeasure, fixedPrice R v ≤ c) :
    worstPrice R ≤ c := by
  let := ae_neBot.mpr angle_nonzero
  have h : IsBoundedUnder (· ≥ ·) (ae angleMeasure) (fixedPrice R) :=
    ⟨0,ae_of_all _ (fixed_nonneg R)⟩
  exact essSup_le_of_ae_le c hc h.isCoboundedUnder_le

theorem spherical_bounds :
    0 ≤ fullError ∧ fullError ≤ chartError ∧ chartError ≤ worstPrice R ∧ worstPrice R ≤ 1 := by
  refine ⟨full_error_nonneg,full_error_le_chart,?_,worst_le R 1 (ae_of_all _ (fixed_upper R))⟩
  obtain ⟨v,hv⟩ := chart_greatest.1
  rw [← hv]
  exact marked_le_worst R v

theorem seven_le_penalty : fullError ≤ worstPrice R :=
  full_error_le_chart.trans (spherical_bounds R).2.2.1

theorem zero_price_implies_full (h : worstPrice R = 0) : fullError = 0 :=
  le_antisymm ((seven_le_penalty R).trans_eq h) full_error_nonneg

end
end StructureCompetition.PencilSelection
