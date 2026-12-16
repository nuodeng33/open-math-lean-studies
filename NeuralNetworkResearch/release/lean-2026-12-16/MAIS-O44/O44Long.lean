import O44Model

/-! # A dimension-free long-column estimate for MAIS-O44 #64

For a uniform input x in [0,1], a ReLU prediction with preactivation u
improves over the zero predictor by at most (2 u-u²)₊. This majorant
integrates to 4/3 over the whole line. Consequently a slope a can save
at most 4/(3a), uniformly in the intercept. No case split in that
intercept and no scalar minimization are needed. -/

open IntegralAscent.MAIS.O47 MeasureTheory Set
open scoped Interval

namespace O44

noncomputable section

def cap (t : ℝ) := max (2*t - t^2) 0

private theorem cap_cont : Continuous cap := by unfold cap; fun_prop

private theorem cap_interval {a b : ℝ} (h : a ≤ b) :
    (∫ t in a..b, cap t) ≤ 4 / 3 := by
  let l := min a 0
  let r := max b 2
  have hl : l ≤ 0 := min_le_right _ _
  have hr : 2 ≤ r := le_max_right _ _
  have hr' : l ≤ r := by linarith
  calc
    _ ≤ ∫ t in l..r, cap t :=
      intervalIntegral.integral_mono_interval (min_le_left a 0) h (le_max_left b 2)
        (Filter.Eventually.of_forall fun _ => le_max_right _ _) (cap_cont.intervalIntegrable _ _)
    _ = ∫ t in (0 : ℝ)..2, cap t := by
      rw [intervalIntegral.integral_of_le hr', intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2)]
      refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioc
        (Ioc_subset_Ioc hl hr) ?_
      rintro t ⟨_, ht⟩
      apply max_eq_right
      by_cases ht' : 0 < t
      · have h2 : 2 < t := lt_of_not_ge fun hx => ht ⟨ht', hx⟩
        nlinarith
      · nlinarith
    _ = ∫ t in (0 : ℝ)..2, 2*t-t^2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)] at ht
      exact max_eq_left (by nlinarith [ht.1, ht.2])
    _ = 4 / 3 := by
      rw [intervalIntegral.integral_sub ((show Continuous (fun t : ℝ => 2*t) by fun_prop).intervalIntegrable _ _)
        ((show Continuous (fun t : ℝ => t^2) by fun_prop).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
        integral_id, integral_pow]
      norm_num

theorem uniform_long {a : ℝ} (ha : 0 < a) (z : ℝ) :
    1 / 3 - 4 / (3*a) ≤ ∫ x in (0:ℝ)..1, (x - max (a*x+z) 0)^2 := by
  have hb : (∫ x in (0:ℝ)..1, cap (a*x+z)) ≤ 4 / (3*a) := by
    rw [intervalIntegral.integral_comp_mul_add cap ha.ne', smul_eq_mul]
    have h := mul_le_mul_of_nonneg_left
      (cap_interval (a := a*0+z) (b := a*1+z) (by linarith)) (inv_nonneg.mpr ha.le)
    exact h.trans_eq (by ring)
  have h1 : Continuous (fun x : ℝ => x^2) := by fun_prop
  have h2 : Continuous (fun x => cap (a*x+z)) := cap_cont.comp (by fun_prop)
  have h3 : Continuous (fun x => (x - max (a*x+z) 0)^2) := by fun_prop
  have hm := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one : (0:ℝ) ≤ 1)
    ((h1.sub h2).intervalIntegrable _ _) (h3.intervalIntegrable _ _) (by
      intro x hx
      unfold cap
      rcases le_total (a*x+z) 0 with hn | hp
      · rw [max_eq_right hn]
        nlinarith [le_max_right (2*(a*x+z)-(a*x+z)^2) 0]
      · rw [max_eq_left hp]
        nlinarith [le_max_left (2*(a*x+z)-(a*x+z)^2) 0,
          mul_nonneg (sub_nonneg.mpr hx.2) hp])
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    integral_pow] at hm
  norm_num at hm
  linarith

def bound (S : ℝ) := 16 / (3 * (1 - S))

theorem bound_pos {S : ℝ} (h1 : S < 1) : 0 < bound S := by
  unfold bound
  have := sub_pos.mpr h1
  positivity

theorem long_column {a S : ℝ} (h0 : 0 ≤ S) (h1 : S < 1) (ha : bound S ≤ a) (z : ℝ) :
    coordVar S ≤ ∫ x, (x - max (a*x+z) 0)^2 ∂coordLaw S := by
  have hp := (bound_pos h1).trans_le ha
  have hq := sub_pos.mpr h1
  unfold bound at ha
  have hqa := (div_le_iff₀ (by positivity : 0 < 3*(1-S))).mp ha
  have hi : 4/(3*a) ≤ (1-S)/4 := by
    apply (div_le_iff₀ (by positivity : 0 < 3*a)).mpr
    linarith
  have ht := mul_le_mul_of_nonneg_left
    ((sub_le_sub_left hi (1/3)).trans (uniform_long hp z)) hq.le
  rw [integral_coordLaw h0 h1.le (by fun_prop)]
  unfold coordVar
  exact le_add_of_nonneg_of_le (mul_nonneg h0 (sq_nonneg _)) (by linarith)

end
end O44

#print axioms O44.long_column
