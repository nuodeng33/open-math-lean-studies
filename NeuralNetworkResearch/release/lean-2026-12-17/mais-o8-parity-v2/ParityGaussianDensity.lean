import ParityGaussianOuter
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
/-! # Zero-density support causes no division issue in the C.3 adapter -/
noncomputable section
namespace MAIS.CoinLine.ParityGaussian
open MeasureTheory Set Real Filter
open scoped Topology ENNReal


def ratio (p : ℝ→ℝ) (pR : ℝ→ℝ→ℝ) (s r : ℝ) :=
  if p s = 0 then 1 else pR s r/p s

def baseMeasure (ν : Measure ℝ) (p : ℝ→ℝ) := ν.withDensity (fun s => ENNReal.ofReal (p s))

theorem ratio_meas {p : ℝ→ℝ} {pR : ℝ→ℝ→ℝ} (hp : Measurable p) (hr : Measurable (fun z : ℝ × ℝ => pR z.1 z.2)) :
    Measurable (fun z : ℝ × ℝ => ratio p pR z.1 z.2) := by
  unfold ratio
  apply Measurable.ite (measurableSet_eq_fun (hp.comp measurable_fst) measurable_const) measurable_const
  exact hr.div (hp.comp measurable_fst)

theorem ratio_close {ν : Measure ℝ} {p : ℝ → ℝ} {pR : ℝ→ℝ→ℝ}
    {R C : ℝ} (h : ∀ r ∈ Ioo (0:ℝ) R, ∀ᵐ s ∂ν, 0 ≤ p s ∧
      |pR s r - p s| ≤ C*r*p s) (hC : 0 ≤ C) :
    AreaBound (baseMeasure ν p) R C (ratio p pR) := by
  intro r hr
  apply (withDensity_absolutelyContinuous ν (fun s => ENNReal.ofReal (p s))).ae_le
  filter_upwards [h r hr] with s hs
  unfold ratio
  split_ifs with he
  · simp only [sub_self,abs_zero]
    exact mul_nonneg hC hr.1.le
  · have hpos : 0 < p s := lt_of_le_of_ne hs.1 (Ne.symm he)
    rw [show pR s r/p s-1 = (pR s r-p s)/p s by field_simp,
      abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
    exact hs.2

theorem ratio_integral {ν : Measure ℝ} {p : ℝ→ℝ} {pR : ℝ→ℝ→ℝ} {u : ℝ→ℝ}
    (hp : Measurable p) {r : ℝ}
    (h : ∀ᵐ s ∂ν, 0 ≤ p s ∧ (p s = 0 → pR s r = 0)) :
    (∫ s, ratio p pR s r*u s ∂baseMeasure ν p) = ∫ s, pR s r*u s ∂ν := by
  unfold baseMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  refine integral_congr_ae ?_
  filter_upwards [h] with s hs
  rw [smul_eq_mul,ENNReal.toReal_ofReal hs.1]
  unfold ratio
  split_ifs with he
  · rw [he,hs.2 he,zero_mul,zero_mul]
  · rw [←mul_assoc,mul_div_cancel₀ _ he]

#print axioms ratio_close
#print axioms ratio_integral


end MAIS.CoinLine.ParityGaussian
