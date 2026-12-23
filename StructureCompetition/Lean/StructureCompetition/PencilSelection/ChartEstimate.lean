module

public import StructureCompetition.PencilSelection.ConeEstimate

/-!
# The marked error is linearly controlled by the full seven-product error

SEVEN-COMPETITION.md §1 and PAIR-OBSTRUCTION.md §6. Use the proper
algebraic cover of the lost actual outputs and the previously computed
identity of closures with the ordinary chart.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open MeasureTheory

theorem guarded_origin : (0:Target44) ∈ closure guardedTargets := by
  have he : (Subtype.val : Target44 → Ambient) '' guardedTargets = guardedImage :=
    Set.image_preimage_eq_of_subset guarded_subspace
  rw [closure_subtype,he,← marked_guarded_equal,← ordinary_marked_equal]
  exact zero_near_ordinary

theorem guarded_in_targets : guardedTargets ⊆ allTargets :=
  fun _ hx => marked_actual (guarded_marked hx)

theorem guarded_target_nonempty : guardedTargets.Nonempty := by
  obtain ⟨x,hx⟩ := guarded_nonempty
  obtain ⟨v,rfl⟩ := guarded_subspace hx
  exact ⟨v,hx⟩

theorem full_distance (x : Target44) : Metric.infDist x allTargets = fullCost x.val := by
  have he : (Subtype.val : Target44 → Ambient) '' allTargets = allSevenImage :=
    Set.image_preimage_eq_of_subset allSeven_subspace
  rw [embedded_distance Subtype.val (image (belowRow 44)).subtypeₗᵢ.isometry
    (guarded_target_nonempty.mono guarded_in_targets),he,fullCost,Metric.infDist_closure]

theorem guarded_distance (x : Target44) :
    Metric.infDist x guardedTargets = markedCost x.val := by
  have he : (Subtype.val : Target44 → Ambient) '' guardedTargets = guardedImage :=
    Set.image_preimage_eq_of_subset guarded_subspace
  rw [embedded_distance Subtype.val (image (belowRow 44)).subtypeₗᵢ.isometry
    guarded_target_nonempty,he,markedCost,marked_guarded_equal,Metric.infDist_closure]

theorem full_cone : ConeFit allTargets fullError := by
  refine ⟨full_error_nonneg,guarded_target_nonempty.mono guarded_in_targets,
    fun x hx _ ha => allSeven_smul (x := x.val) hx ha,fun x hx => ?_⟩
  rw [full_distance]
  exact full_greatest.2 ⟨⟨x,mem_sphere_zero_iff_norm.mpr hx⟩,rfl⟩

theorem seven_test :
    ∃ d : ℕ, ∃ f ∈ testSpace Target44 d, f ≠ 0 ∧ ∀ y ∈ allTargets \ guardedTargets, f y = 0 := by
  obtain ⟨f,hf,ha,he⟩ := bad_polynomial
  obtain ⟨d,hd⟩ := finite_test hf
  obtain ⟨x,hx⟩ := ha.exists
  exact ⟨d,f,hd,fun h => hx (congrFun h x),fun y hy => he y
    (subset_closure (s := missedSeven) hy)⟩

theorem chart_bound {d : ℕ} {f : Target44 → ℝ} {C : ℝ} (he : ConeEstimate Target44 d C)
    (hf : f ∈ testSpace Target44 d) (hn : f ≠ 0)
    (hc : ∀ y ∈ allTargets \ guardedTargets, f y = 0) :
    fullError ≤ chartError ∧ chartError ≤ C * fullError := by
  refine ⟨full_error_le_chart,?_⟩
  obtain ⟨v,hv⟩ := chart_greatest.1
  have hu := he _ _ _ full_cone guarded_in_targets guarded_origin f hf hn hc v.val
    (mem_sphere_zero_iff_norm.mp v.property)
  rw [guarded_distance] at hu
  exact hv.symm.trans_le hu.2

theorem chart_linear :
    ∃ d : ℕ, ∃ C > (0:ℝ), ConeEstimate Target44 d C ∧
      fullError ≤ chartError ∧ chartError ≤ C * fullError := by
  obtain ⟨d,f,hf,hn,hc⟩ := seven_test
  obtain ⟨C,hC,he⟩ := cone_estimate (volume : Measure Target44) d
  exact ⟨d,C,hC,he,chart_bound he hf hn hc⟩

end
end StructureCompetition.PencilSelection
