module

public import StructureCompetition.PencilSelection.DenseSigns

/-!
# Passing a conull conic statement to the coefficient sphere

PAIR-OBSTRUCTION.md §6. Surface measure is the radial
disintegration of ordinary coefficient volume. Only nonzero
rescalings of the guarded image are needed.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open MeasureTheory RealProjection
open scoped Pointwise

theorem interior_guarded {x : Target44} {a : ℝ} (h : x ∈ interior guardedTargets)
    (ha : a ≠ 0) : a • x ∈ interior guardedTargets := by
  have he : Tendsto (fun y : Target44 => a⁻¹ • y) (𝓝 (a • x)) (𝓝 x) := by
    simpa only [inv_smul_smul₀ ha] using
      (show Continuous (fun y : Target44 => a⁻¹ • y) by fun_prop).tendsto (a • x)
  apply mem_interior_iff_mem_nhds.mpr
  have hu : ∀ᶠ y in 𝓝 (a • x), a⁻¹ • y ∈ guardedTargets :=
    he.eventually (mem_interior_iff_mem_nhds.mp h)
  apply hu.mono
  intro y hy
  have hw : a • (a⁻¹ • y) ∈ guardedTargets := guarded_smul (x := (a⁻¹ • y).val) hy ha
  rwa [smul_inv_smul₀ ha] at hw

theorem conull_guarded_sphere (h : ∀ᵐ x ∂(volume : Measure Target44), x ∈ interior guardedTargets) :
    ∀ᵐ v ∂angleMeasure, asVector v ∈ guardedImage := by
  suffices ht : ∀ᵐ v ∂angleMeasure, v.val ∈ interior guardedTargets from
    ht.mono (fun v hv => show v.val ∈ guardedTargets from interior_subset hv)
  have hm : MeasurableSet {v : Directions44 | v.val ∉ interior guardedTargets} :=
    (isOpen_interior.preimage continuous_subtypeVal).measurableSet.compl
  rw [ae_iff,angleMeasure,Measure.toSphere_apply' _ hm]
  have he : (volume : Measure Target44)
      (Set.Ioo (0:ℝ) 1 • (Subtype.val '' {v : Directions44 | v.val ∉ interior guardedTargets})) = 0 := by
    apply measure_mono_null _ (ae_iff.mp h)
    intro x hx
    obtain ⟨a,ha,_,⟨v,hv,rfl⟩,rfl⟩ := Set.mem_smul.mp hx
    intro hu
    have hy := interior_guarded hu (inv_ne_zero ha.1.ne')
    rw [inv_smul_smul₀ ha.1.ne'] at hy
    exact hv hy
  rw [he,mul_zero]

theorem chart_zero_price {R : RawPencil → Prop} (hr : ∀ Q, GuardedMarks Q → R Q)
    (hs : Semi (fun x => x ∈ guardedTargets)) (h : chartError = 0) :
    worstPrice R = 0 := by
  have he := conull_guarded_sphere (semi_dense_interior volume hs (chart_dense_iff.mp h))
  refine le_antisymm (worst_le R 0 (he.mono fun _ hv => (price_zero_on_guarded hr hv).le)) ?_
  exact full_error_nonneg.trans (seven_le_penalty R)

end
end StructureCompetition.PencilSelection
