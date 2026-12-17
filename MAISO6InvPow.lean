module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! Uniform negative moments. We use extended values: a zero denominator
is genuinely infinite, never silently replaced by the real inverse at zero. -/
namespace MAIS.O6
noncomputable section
open Real MeasureTheory Filter Topology Set
open scoped ENNReal
variable {α x y : ℝ}

def invpow (α x : ℝ) : ℝ≥0∞ := (ENNReal.ofReal |x|) ^ (-α)

theorem invpow_mul (α x y : ℝ) : invpow α (x*y) = invpow α x * invpow α y := by
  rw [invpow,abs_mul,ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  rfl

theorem invpow_mono (ha : 0 ≤ α) (h : |x| ≤ |y|) : invpow α y ≤ invpow α x := by
  unfold invpow
  rw [ENNReal.rpow_neg,ENNReal.rpow_neg,ENNReal.inv_le_inv]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) ha

theorem invpow_ne_top (α : ℝ) (hx : x ≠ 0) : invpow α x ≠ ∞ :=
  ENNReal.rpow_ne_top_of_nonneg' (ENNReal.ofReal_pos.mpr (abs_pos.mpr hx)) ENNReal.ofReal_ne_top

theorem invpow_zero (ha : 0 < α) : invpow α 0 = ∞ := by
  rw [invpow,abs_zero,ENNReal.ofReal_zero,ENNReal.zero_rpow_of_neg (by linarith)]

theorem invpow_cont (α : ℝ) : Continuous (invpow α) :=
  ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp continuous_id.abs)

def cutoff (α : ℝ) := (Ioo (0:ℝ) 1).indicator (invpow α)

private theorem cut_finite (ha : α < 1) : (∫⁻ x, cutoff α x) ≠ ∞ := by
  have h : Integrable (fun x : ℝ => x ^ (-α)) (volume.restrict (Ioo 0 1)) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
  unfold cutoff
  rw [lintegral_indicator measurableSet_Ioo]
  refine ne_of_lt ?_
  refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioo ?_) h.hasFiniteIntegral
  intro x hx
  simp only [invpow,abs_of_pos hx.1,ENNReal.ofReal_rpow_of_pos hx.1,
    Real.enorm_eq_ofReal (Real.rpow_nonneg hx.1.le _)]

def oneCost (α : ℝ) := 1 + ((∫⁻ x, cutoff α x) + ∫⁻ x, cutoff α x)

theorem oneCost_finite (h : α < 1) : oneCost α ≠ ∞ := by
  unfold oneCost
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,ENNReal.add_ne_top.mpr ⟨cut_finite h,cut_finite h⟩⟩

theorem shift_moment (ha : 0 < α) (r : ℝ) :
    (∫⁻ x in Icc (0:ℝ) 1, invpow α (x-r)) ≤ oneCost α := by
  let F := fun x => cutoff α x + cutoff α (-x)
  have hm : Measurable (cutoff α) := (invpow_cont _).measurable.indicator measurableSet_Ioo
  have he : (∫⁻ x : ℝ, F (x - r)) = (∫⁻ x, cutoff α x) + ∫⁻ x, cutoff α x := by
    rw [lintegral_sub_right_eq_self]
    unfold F
    rw [lintegral_add_left hm,lintegral_neg_eq_self (μ:=(volume : Measure ℝ))]
  calc
    _ ≤ ∫⁻ x in Icc (0:ℝ) 1, 1 + F (x - r) := by
      refine lintegral_mono_ae ?_
      have hn : ∀ᵐ x : ℝ, x ≠ r := by simp [ae_iff]
      filter_upwards [ae_restrict_of_ae hn] with x hx
      rcases lt_or_ge |x-r| 1 with h|h
      · refine le_add_left ?_
        unfold F
        rcases sub_ne_zero.mpr hx |>.lt_or_gt with hs|hs
        · have hi : -(x-r) ∈ Ioo (0:ℝ) 1 := ⟨neg_pos.mpr hs,by rwa [abs_of_neg hs] at h⟩
          refine le_add_left ?_
          rw [cutoff,indicator_of_mem hi]
          simp only [invpow,abs_neg,le_refl]
        · have hi : x-r ∈ Ioo (0:ℝ) 1 := ⟨hs,by rwa [abs_of_pos hs] at h⟩
          refine le_add_right ?_
          rw [cutoff,indicator_of_mem hi]
      · exact le_add_right (ENNReal.rpow_le_one_of_one_le_of_neg
          (by simpa using ENNReal.ofReal_le_ofReal h) (neg_neg_of_pos ha))
    _ ≤ oneCost α := by
      rw [lintegral_add_left measurable_const,setLIntegral_const,Real.volume_Icc]
      simp only [sub_zero,ENNReal.ofReal_one,one_mul,oneCost,← he]
      exact add_le_add le_rfl (setLIntegral_le_lintegral _ _)

#print axioms shift_moment
end
end MAIS.O6
