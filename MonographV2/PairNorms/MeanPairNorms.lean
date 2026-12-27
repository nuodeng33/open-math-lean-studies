module

public import MeanPair.Main
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Section 2.4. Use any fixed real coefficient norms for the two readouts.
The constants may depend on those norms and on the compact set. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon Set Metric
noncomputable section

variable {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem change_norm_bound (e : Grid ≃L[ℝ] Y) (f : Grid ≃L[ℝ] Z) (x : Grid) :
    infDist (f x) (f '' jointA) ≤
      (‖(e.symm.trans f).toContinuousLinearMap‖+1)*infDist (e x) (e '' jointA) := by
  have h := transfer (e.symm.trans f) (jointA_nonempty.image e) (e x)
  have eq : (e.symm.trans f) '' (e '' jointA) = f '' jointA := by
    rw [Set.image_image]
    simp only [ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.symm_apply_apply]
  rw [eq,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.symm_apply_apply] at h
  exact h

theorem pair_estimate_in_coordinates (e : Grid ≃L[ℝ] Y) {K : Set Grid} (hK : IsCompact K) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ M D : ℝ[X], Centered 16 M → Centered 12 D →
      point M D ∈ K →
      c*min |resR M D| (max |resB M| |resC M D|) ≤ infDist (e (point M D)) (e '' jointA) ∧
      infDist (e (point M D)) (e '' jointA) ≤ B*min |resR M D| (max |resB M| |resC M D|) := by
  obtain ⟨c,B,hc,hB,h⟩ := mean_pair_estimate hK
  let a := ‖(e.symm.trans encode).toContinuousLinearMap‖+1
  let b := ‖(encode.symm.trans e).toContinuousLinearMap‖+1
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  refine ⟨c/a,b*B,div_pos hc ha,mul_pos hb hB,?_⟩
  intro M D hm hd hx
  obtain ⟨lo,hi⟩ := h M D hm hd hx
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀' ha]
    exact lo.trans (change_norm_bound e encode _)
  · rw [mul_assoc]
    exact (change_norm_bound encode e _).trans (mul_le_mul_of_nonneg_left hi hb.le)

theorem pair_zero_in_coordinates (e : Grid ≃L[ℝ] Y) {M D : ℝ[X]}
    (hm : Centered 16 M) (hd : Centered 12 D) :
    infDist (e (point M D)) (e '' jointA) = 0 ↔
      resR M D = 0 ∨ resB M = 0 ∧ resC M D = 0 := by
  rw [←mem_closure_iff_infDist_zero (jointA_nonempty.image e),←joint_closure hm hd]
  exact e.toHomeomorph.image_closure _ ▸ e.injective.mem_set_image

/-- Transport the coefficient arrays into any two finite-dimensional normed
spaces by linear coordinates. Their product metric takes the maximum. -/
theorem mean_pair_fixed_norms (u : Row 16 ≃ₗ[ℝ] Y) (v : Row 12 ≃ₗ[ℝ] Z)
    {K : Set Grid} (hK : IsCompact K) :
    let e := u.prodCongr v
    let j := fun M D => infDist (e (point M D)) (e '' jointA)
    (∀ M D : ℝ[X], Centered 16 M → Centered 12 D →
      (j M D = 0 ↔ resR M D = 0 ∨ resB M = 0 ∧ resC M D = 0)) ∧
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ M D : ℝ[X], Centered 16 M → Centered 12 D →
      point M D ∈ K →
      c*min |resR M D| (max |resB M| |resC M D|) ≤ j M D ∧
      j M D ≤ B*min |resR M D| (max |resB M| |resC M D|) := by
  let e : Grid ≃L[ℝ] Y × Z := (u.prodCongr v).toContinuousLinearEquiv
  exact ⟨fun _ _ hm hd => pair_zero_in_coordinates e hm hd,
    pair_estimate_in_coordinates e hK⟩

#print axioms change_norm_bound
#print axioms pair_estimate_in_coordinates
#print axioms pair_zero_in_coordinates
#print axioms mean_pair_fixed_norms
end
end MultiplicationBudget.MeanPair
