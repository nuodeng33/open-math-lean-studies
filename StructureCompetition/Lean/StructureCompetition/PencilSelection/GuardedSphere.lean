module

public import StructureCompetition.PencilSelection.SevenExceptions

/-!
# The exceptional cone is null on the coefficient sphere

PAIR-OBSTRUCTION.md §6. Outside one closed conical null set, every
actual output admits an exact guarded lift. Outside the same set the
two closures also agree, without any assumption of density.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open MeasureTheory
open scoped Pointwise

theorem bad_no_interior : interior badSeven = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  exact (isOpen_interior.measure_pos volume ⟨x,hx⟩).ne'
    (measure_mono_null interior_subset bad_null)

theorem exceptional_cover : ExceptionalCover := by
  refine ⟨badSeven,bad_closed,bad_no_interior,fun x hx => ?_⟩
  by_cases hg : x ∈ guardedTargets
  · exact Or.inl (subset_closure (guarded_marked hg))
  exact Or.inr (subset_closure (s := missedSeven) ⟨hx,hg⟩)

theorem bad_angle : angleMeasure {v : Directions44 | v.val ∈ badSeven} = 0 := by
  have hm : MeasurableSet {v : Directions44 | v.val ∈ badSeven} :=
    (bad_closed.preimage continuous_subtypeVal).measurableSet
  rw [angleMeasure,Measure.toSphere_apply' _ hm]
  have he : (volume : Measure Target44)
      (Set.Ioo (0:ℝ) 1 • (Subtype.val '' {v : Directions44 | v.val ∈ badSeven})) = 0 := by
    apply measure_mono_null _ bad_null
    intro x hx
    obtain ⟨a,ha,_,⟨v,hv,rfl⟩,rfl⟩ := Set.mem_smul.mp hx
    exact bad_smul hv ha.1.ne'
  rw [he,mul_zero]

theorem guarded_sphere :
    ∀ᵐ v ∂angleMeasure, (asVector v ∈ allSevenImage ↔ asVector v ∈ guardedImage) ∧
      (v.val ∈ closure allTargets ↔ v.val ∈ closure guardedTargets) := by
  have hh : ∀ᵐ v ∂angleMeasure, v.val ∉ badSeven := by
    rw [ae_iff]
    simpa only [not_not] using bad_angle
  filter_upwards [hh] with v hv
  have hg : guardedTargets ⊆ allTargets := fun _ hx => marked_actual (guarded_marked hx)
  refine ⟨⟨fun ha => ?_,fun hx => marked_actual (guarded_marked hx)⟩,
    ⟨fun hx => (covered_seven hx).resolve_right hv,fun hx => closure_mono hg hx⟩⟩
  by_contra hn
  exact hv (subset_closure (s := missedSeven) ⟨ha,hn⟩)

theorem full_guarded_ae (h : fullError = 0) :
    ∀ᵐ v ∂angleMeasure, asVector v ∈ guardedImage :=
  chart_zero_ae (full_zero_iff_chart.mp h)

end
end StructureCompetition.PencilSelection
