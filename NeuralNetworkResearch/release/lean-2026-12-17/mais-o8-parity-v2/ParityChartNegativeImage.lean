import ParityChartRowDeriv
import Mathlib.MeasureTheory.Function.Jacobian
/-! # Exact image estimate in the native Gaussian row coordinates. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Mixed

attribute [local instance] rowHaar

def rowGaussian (β : ℝ) (r : Row) := ENNReal.ofReal (exp (-β*energy r))

theorem raw_row_lebesgue {β : ℝ} (hβ : 0 < β) (A : Set State) :
    ENNReal.ofReal (mass A β) = ∫⁻ x in unpack.symm ⁻¹' A, rowGaussian β x :=
  ofReal_integral_eq_lintegral_ofReal (integrable_energy (neg_neg_of_pos hβ)).restrict
    (Eventually.of_forall fun x => (exp_pos _).le)

theorem upper_row_area_formula {A B : Set Row} (hA : MeasurableSet A)
    {η : ℝ} {M : Finset Site} (hinj : InjOn (frozenRow η M) A)
    (hAB : MapsTo (frozenRow η M) A B) {β : ℝ} {W : Row → ℝ≥0∞}
    (hweight : ∀ x ∈ A, rowGaussian β x ≤ ENNReal.ofReal |(rowDeriv η M x).det| * W (frozenRow η M x)) :
    (∫⁻ x in A, rowGaussian β x) ≤ ∫⁻ y in B, W y := by
  calc
    _ ≤ ∫⁻ x in A, ENNReal.ofReal |(rowDeriv η M x).det| * W (frozenRow η M x) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hA] with x hx
      exact hweight x hx
    _ = ∫⁻ y in frozenRow η M '' A, W y := (lintegral_image_eq_lintegral_abs_det_fderiv_mul
      volume hA (fun x _ => (frozenRow_hasDeriv η M x).hasFDerivWithinAt) hinj W).symm
    _ ≤ _ := lintegral_mono_set (mapsTo_iff_image_subset.mp hAB)

theorem gaussian_negative_image {A : Set State} {B : Set Row} {η β : ℝ} (hβ : 0 < β)
    (hA : MeasurableSet A) {M : Finset Site}
    (hM : ∀ S ∈ A, live L (u S) = M)
    (hinj : InjOn (Frozen.F η M) A)
    (hAB : ∀ S ∈ A, unpack (Z η 1 S) ∈ B) {W : Row → ℝ≥0∞}
    (hweight : ∀ S ∈ A, rowGaussian β (unpack S) ≤ ENNReal.ofReal |(Frozen.D η M S).det| *
      W (unpack (Z η 1 S))) :
    ENNReal.ofReal (mass A β) ≤ ∫⁻ y in B, W y := by
  rw [raw_row_lebesgue hβ]
  have hm : MeasurableSet (unpack.symm ⁻¹' A) := hA.preimage unpack.symm.measurable
  refine upper_row_area_formula (η:=η) (M:=M) hm ?_ ?_ ?_
  · intro x hx y hy hxy
    have hj : Frozen.F η M (unpack.symm x) = Frozen.F η M (unpack.symm y) := by
      apply rowEq.injective
      change rowEq (Frozen.F η M (rowEq.symm x)) = rowEq (Frozen.F η M (rowEq.symm y))
      change rowEq (Frozen.F η M (rowEq.symm x)) = rowEq (Frozen.F η M (rowEq.symm y)) at hxy
      exact hxy
    exact unpack.symm.injective (hinj hx hy hj)
  · intro x hx
    have heq := frozenRow_step (η:=η) (hM (unpack.symm x) hx)
    rw [unpack.apply_symm_apply] at heq
    rw [heq]
    exact hAB _ hx
  · intro x hx
    have hd := rowDeriv_det_state (η:=η) (M:=M) (unpack.symm x)
    have hf := frozenRow_step (η:=η) (hM (unpack.symm x) hx)
    rw [unpack.apply_symm_apply] at hd hf
    rw [hd,hf]
    have hk := hweight (unpack.symm x) hx
    simpa only [MeasurableEquiv.apply_symm_apply] using hk

#print axioms gaussian_negative_image


end MAIS.CoinLine.ParityChart
