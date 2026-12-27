module

public import StructureCompetition.PencilSelection.SphericalBound

/-!
# Vanishing chart error and density in the full coefficient space

PAIR-OBSTRUCTION.md §6. Pass between the unit sphere and the
entire degree-forty-four space by nonzero rescaling. The price
vanishes at each exact guarded two-position output.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open MeasureTheory

def guardedTargets : Set Target44 := {x | x.val ∈ guardedImage}
def allTargets : Set Target44 := {x | x.val ∈ allSevenImage}

variable {x : Ambient} {a : ℝ}

theorem guarded_smul (hx : x ∈ guardedImage) (ha : a ≠ 0) : a • x ∈ guardedImage := by
  obtain ⟨Q,h,z,hz,rfl⟩ := hx
  let W : RawPencil := {Q with a := a*Q.a, ha := mul_ne_zero ha Q.ha}
  refine ⟨W,h,C a*z,mul_C_mem a hz,?_⟩
  have he : W.f = C a*Q.f := by
    change C (a*Q.a)*taylor Q.t Q.F = C a*(C Q.a*taylor Q.t Q.F)
    rw [map_mul,mul_assoc]
  rw [he,show W.g=Q.g from rfl,← map_smul,smul_eq_C_mul,mul_add,mul_assoc]

theorem guarded_subspace : guardedImage ⊆ Set.range (Subtype.val : Target44 → Ambient) := by
  intro x hx
  obtain ⟨p,hp,_,rfl⟩ := marked_actual (guarded_marked hx)
  exact ⟨⟨_,Submodule.mem_map_of_mem (show p ∈ belowRow 44 from below_iff.mpr hp.le)⟩,rfl⟩

theorem angle_covered (v : Directions44) (h : chartError = 0) :
    asVector v ∈ closure guardedImage := by
  have he : markedCost (asVector v) ≤ chartError := chart_greatest.2 ⟨v,rfl⟩
  rw [h,markedCost,marked_guarded_equal,Metric.infDist_closure] at he
  exact (Metric.mem_closure_iff_infDist_zero guarded_nonempty).mpr
    (le_antisymm he Metric.infDist_nonneg)

theorem chart_dense_iff : chartError = 0 ↔ Dense guardedTargets := by
  constructor
  · intro h x
    rw [closure_subtype]
    have he : (Subtype.val : Target44 → Ambient) '' guardedTargets = guardedImage :=
      Set.image_preimage_eq_of_subset guarded_subspace
    rw [he]
    by_cases hx : x = 0
    · rw [hx,Submodule.coe_zero,← marked_guarded_equal,← ordinary_marked_equal]
      exact zero_near_ordinary
    have hn := norm_ne_zero_iff.mpr hx
    let v : Directions44 := ⟨‖x‖⁻¹ • x,by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,
        abs_norm,inv_mul_cancel₀ hn]⟩
    have ht := map_mem_closure (show Continuous (fun y : Ambient => ‖x‖ • y) by fun_prop)
      (angle_covered v h) (t := guardedImage) (fun _ hy => guarded_smul hy hn)
    change ‖x‖ • (‖x‖⁻¹ • x.val) ∈ closure guardedImage at ht
    rwa [smul_inv_smul₀ hn] at ht
  intro h
  obtain ⟨v,hv⟩ := chart_greatest.1
  have hh : asVector v ∈ closure guardedImage :=
    map_mem_closure (f := (Subtype.val : Target44 → Ambient)) continuous_subtypeVal
      (h v.val) (fun _ hx => hx)
  change markedCost (asVector v) = chartError at hv
  rw [← hv,markedCost,marked_guarded_equal,Metric.infDist_closure]
  exact (Metric.mem_closure_iff_infDist_zero guarded_nonempty).mp hh

theorem price_zero_on_guarded {R : RawPencil → Prop} (hr : ∀ Q, GuardedMarks Q → R Q)
    {v : Directions44} (hv : asVector v ∈ guardedImage) : fixedPrice R v = 0 := by
  refine le_antisymm (csInf_le (fixed_bdd R _) ?_) (fixed_nonneg R v)
  obtain ⟨Q,h,z,hz,he⟩ := hv
  exact Set.mem_insert_of_mem _ ⟨Q,hr Q h,z,hz,he,h.zero z⟩

end
end StructureCompetition.PencilSelection
