module

public import StructureCompetition.PencilSelection.ChartAlmostEverywhere

/-!
# Reduction from the full seven-gate model to the marked chart

PAIR-OBSTRUCTION.md §6 and SEVEN-FLAG.md §1. State the needed
non-dominance assertion explicitly. The reduction itself needs
only that the exceptional outputs lie in a closed set of empty
interior in the full coefficient space.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

theorem allSeven_smul {x : Ambient} (hx : x ∈ allSevenImage) {a : ℝ} (ha : a ≠ 0) :
    a • x ∈ allSevenImage := by
  obtain ⟨p,hp,⟨V,hV,hv⟩,rfl⟩ := hx
  refine ⟨C a*p,(natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr ha) _).trans hp,
    ⟨V,hV,mul_C_mem _ hv⟩,?_⟩
  rw [← smul_eq_C_mul,map_smul]

theorem allSeven_subspace : allSevenImage ⊆ Set.range (Subtype.val : Target44 → Ambient) := by
  rintro _ ⟨p,hp,_,rfl⟩
  exact ⟨⟨_,Submodule.mem_map_of_mem (show p ∈ belowRow 44 from below_iff.mpr hp.le)⟩,rfl⟩

theorem allSeven_nonempty : allSevenImage.Nonempty := ordinary_nonempty.mono ordinary_actual

theorem full_dense_iff : fullError = 0 ↔ Dense allTargets := by
  constructor
  · intro h x
    rw [closure_subtype]
    have he : (Subtype.val : Target44 → Ambient) '' allTargets = allSevenImage :=
      Set.image_preimage_eq_of_subset allSeven_subspace
    rw [he]
    by_cases hx : x = 0
    · rw [hx,Submodule.coe_zero]
      exact closure_mono ordinary_actual zero_near_ordinary
    have hn := norm_ne_zero_iff.mpr hx
    let v : Directions44 := ⟨‖x‖⁻¹ • x,by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,
        abs_norm,inv_mul_cancel₀ hn]⟩
    have hv : fullCost (asVector v) ≤ fullError := full_greatest.2 ⟨v,rfl⟩
    rw [h,fullCost,Metric.infDist_closure] at hv
    have hw := (Metric.mem_closure_iff_infDist_zero allSeven_nonempty).mpr
      (le_antisymm hv Metric.infDist_nonneg)
    have ht := map_mem_closure (show Continuous (fun y : Ambient => ‖x‖ • y) by fun_prop)
      hw (t := allSevenImage) (fun _ hy => allSeven_smul hy hn)
    change ‖x‖ • (‖x‖⁻¹ • x.val) ∈ closure allSevenImage at ht
    rwa [smul_inv_smul₀ hn] at ht
  intro h
  obtain ⟨v,hv⟩ := full_greatest.1
  have hh : asVector v ∈ closure allSevenImage :=
    map_mem_closure (f := (Subtype.val : Target44 → Ambient)) continuous_subtypeVal
      (h v.val) (fun _ hx => hx)
  change fullCost (asVector v) = fullError at hv
  rw [← hv,fullCost,Metric.infDist_closure]
  exact (Metric.mem_closure_iff_infDist_zero allSeven_nonempty).mp hh

def ExceptionalCover : Prop :=
  ∃ Z : Set Target44, IsClosed Z ∧ interior Z = ∅ ∧
    ∀ x ∈ allTargets, x.val ∈ closure markedImage ∨ x ∈ Z

theorem ExceptionalCover.transfer (hc : ExceptionalCover) (h : fullError = 0) :
    chartError = 0 := by
  obtain ⟨Z,hz,he,hi⟩ := hc
  let M : Set Target44 := {x | x.val ∈ closure markedImage}
  have hm : IsClosed M := isClosed_closure.preimage continuous_subtypeVal
  have hd : Dense (Zᶜ) := by rw [dense_iff_closure_eq,closure_compl,he,Set.compl_empty]
  have hu : closure allTargets ⊆ M ∪ Z :=
    closure_minimal (fun x hx => hi x hx) (hm.union hz)
  have ht : (Zᶜ) ⊆ M :=
    fun x hx => (hu (full_dense_iff.mp h x)).resolve_right hx
  have hh := closure_minimal ht hm
  obtain ⟨v,hv⟩ := chart_greatest.1
  change markedCost (asVector v) = chartError at hv
  rw [← hv,markedCost,Metric.infDist_closure]
  exact (Metric.mem_closure_iff_infDist_zero marked_nonempty).mp (hh (hd v.val))

theorem ExceptionalCover.price_iff (hc : ExceptionalCover) {R : RawPencil → Prop}
    (hr : ∀ Q, GuardedMarks Q → R Q) : fullError = 0 ↔ worstPrice R = 0 :=
  ⟨fun h => (chart_price_iff hr).mp (hc.transfer h),zero_price_implies_full R⟩

end
end StructureCompetition.PencilSelection
