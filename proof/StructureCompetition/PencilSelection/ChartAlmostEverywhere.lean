module

public import StructureCompetition.PencilSelection.PolynomialImage

/-!
# Almost every target has a genuine guarded lift when the marked chart is dense

PAIR-OBSTRUCTION.md §6. The projection proof quantifies the
explicit coordinates, and the measure argument uses the cone
of actual guarded outputs before taking closure. This gives
the reverse implication with the marked-chart error.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open MeasureTheory RealProjection

theorem semi_guarded_image : Semi (fun v => v ∈ guardedImage) := by
  have he : Semi (fun z : Ambient × Parameters44 => Active44 z.2 ∧ translatedVector z.2 = z.1) :=
    (semi_active.preimage PMap.snd).and
      (translated_graph.test (U := Ambient × Parameters44) PMap.snd PMap.fst)
  refine he.exists_vector.congr ?_
  intro v
  rw [active_iff]
  exact ⟨fun ⟨x,hx,h⟩ => ⟨x,hx,hx.value.trans h⟩,
    fun ⟨x,hx,h⟩ => ⟨x,hx,hx.value.symm.trans h⟩⟩

theorem semi_guarded_targets : Semi (fun x => x ∈ guardedTargets) :=
  semi_guarded_image.preimage (PMap.linear (image (belowRow 44)).subtype)

theorem chart_zero_ae (h : chartError = 0) :
    ∀ᵐ v ∂angleMeasure, asVector v ∈ guardedImage :=
  conull_guarded_sphere (semi_dense_interior volume semi_guarded_targets (chart_dense_iff.mp h))

theorem chart_price_iff {R : RawPencil → Prop} (hr : ∀ Q, GuardedMarks Q → R Q) :
    chartError = 0 ↔ worstPrice R = 0 := by
  refine ⟨chart_zero_price hr semi_guarded_targets,fun h => ?_⟩
  exact le_antisymm ((spherical_bounds R).2.2.1.trans_eq h)
    (full_error_nonneg.trans full_error_le_chart)

theorem chart_residual_price :
    chartError = 0 ↔ worstPrice (fun Q => Q.P.h ≠ 0) = 0 :=
  chart_price_iff (fun _ h => h.1)

theorem chart_single_price : chartError = 0 ↔ worstPrice hasMark = 0 := by
  apply chart_price_iff
  rintro Q ⟨hh,s,_,_,_,hs,_⟩
  exact ⟨hh,s,hs⟩

end
end StructureCompetition.PencilSelection
