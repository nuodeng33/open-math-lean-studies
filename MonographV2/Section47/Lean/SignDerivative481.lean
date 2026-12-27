import SignRestrict481
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! The straight-line interpolation with the derivative stays punctured
on one neighbourhood, uniformly in time. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open CategoryTheory Set TauCeti
noncomputable section

open Filter Topology
namespace SignComparison

theorem nonzero_interpolation {f : SignModel → SignModel} {a : SignModel}
    (A : SignModel ≃L[ℝ] SignModel) (hd : HasFDerivAt f A.toContinuousLinearMap a) :
    ∀ᶠ y in 𝓝 a, y ≠ a → ∀ t : unitInterval,
      A (y - a) + (t : ℝ) • (f y - f a - A (y - a)) ≠ 0 := by
  let C := ‖A.symm.toContinuousLinearMap‖ + 1
  have hc : 0 < C := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  have ho := hasFDerivAt_iff_isLittleO.mp hd
  filter_upwards [Asymptotics.isLittleO_iff.mp ho (inv_pos.mpr hc)] with y hy
  intro h t he
  have hi : 0 < ‖A (y - a)‖ :=
    norm_pos_iff.mpr (A.map_ne_zero_iff.mpr (sub_ne_zero.mpr h))
  have hz : ‖A (y - a)‖ ≤ C⁻¹ * ‖y - a‖ := by
    calc
      _ = ‖-((t : ℝ) • (f y - f a - A (y - a)))‖ :=
        congrArg norm (eq_neg_of_add_eq_zero_left he)
      _ = (t : ℝ) * ‖f y - f a - A (y - a)‖ := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1]
      _ ≤ ‖f y - f a - A (y - a)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) t.property.2
      _ ≤ _ := hy
  apply lt_irrefl ‖y - a‖
  calc
    _ = ‖A.symm (A (y - a))‖ := by rw [A.symm_apply_apply]
    _ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖A (y - a)‖ :=
      A.symm.toContinuousLinearMap.le_opNorm _
    _ < C * ‖A (y - a)‖ := mul_lt_mul_of_pos_right (lt_add_one _) hi
    _ ≤ C * (C⁻¹ * ‖y - a‖) := mul_le_mul_of_nonneg_left hz hc.le
    _ = _ := mul_inv_cancel_left₀ hc.ne' _

variable {X : Type} [TopologicalSpace X]

theorem chart_neighbourhood (φ ψ : OpenPartialHomeomorph X SignModel) (x : X)
    (hx : x ∈ φ.source) (hy : x ∈ ψ.source) (A : SignModel ≃L[ℝ] SignModel)
    (ha : HasFDerivAt (ψ ∘ φ.symm) A.toContinuousLinearMap (φ x)) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ φ.source ∧ U ⊆ ψ.source ∧
      ∀ z ∈ U, z ≠ x → ∀ t : unitInterval,
        A (φ z - φ x) + (t : ℝ) • (ψ z - ψ x - A (φ z - φ x)) ≠ 0 := by
  have h := (φ.continuousAt hx).eventually (nonzero_interpolation A ha)
  obtain ⟨U,hu,ho,hxU⟩ := mem_nhds_iff.mp
    (inter_mem (φ.open_source.mem_nhds hx) (inter_mem (ψ.open_source.mem_nhds hy) h))
  refine ⟨U,ho,hxU,fun z hz => (hu hz).1,fun z hz => (hu hz).2.1,?_⟩
  intro z hz hne
  have hz' := (hu hz).1
  have hl := (hu hz).2.2 ((φ.injOn.eq_iff hz' hx).not.mpr hne)
  simpa only [Function.comp_apply, φ.left_inv hx, φ.left_inv hz'] using hl

#print axioms chart_neighbourhood
end SignComparison
end
end MultiplicationBudget.DropUnion.Twisted481
