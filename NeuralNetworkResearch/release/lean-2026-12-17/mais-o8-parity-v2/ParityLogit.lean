import ParityLow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-! Scalar logistic primitives. The Lipschitz estimate for x·d(xz) is
    uniform in the (possibly unbounded) gate z. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real
open scoped Topology

def gain (x : ℝ) := log 2+x-log (1+exp x)
theorem gain_zero : gain 0 = 0 := by norm_num [gain]
theorem gain_top (x : ℝ) : gain x ≤ 1 := by
  have hx := Real.log_le_log (exp_pos x) (show exp x ≤ 1+exp x by linarith)
  rw [Real.log_exp] at hx
  unfold gain
  linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]

theorem deriv_gain (x : ℝ) : HasDerivAt gain (decay x) x := by
  have ht := ((hasDerivAt_id' x).const_add (log 2)).sub
    (((Real.hasDerivAt_exp x).const_add 1).log (by positivity))
  convert ht using 1
  unfold decay
  field_simp
  ring

theorem decay_anti : Antitone decay := by
  intro x y h
  unfold decay
  exact one_div_le_one_div_of_le (by positivity) (add_le_add le_rfl (exp_le_exp.mpr h))

theorem gain_tangent (x y : ℝ) : gain y-gain x ≤ decay x * (y-x) := by
  have aux (u v : ℝ) (hu : u<v) :
      ∃ t, u < t ∧ t < v ∧ gain v-gain u=decay t*(v-u) := by
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope gain decay hu
      (continuous_iff_continuousAt.mpr (fun z => (deriv_gain z).continuousAt)).continuousOn
      (fun z _ => deriv_gain z)
    exact ⟨t,ht.1,ht.2,((eq_div_iff (sub_ne_zero.mpr hu.ne')).mp he).symm⟩
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨t,h1,_,h2⟩ := aux x y h
    rw [h2]
    exact mul_le_mul_of_nonneg_right (decay_anti h1.le) (sub_nonneg.mpr h.le)
  · subst y;simp
  · obtain ⟨t,_,h1,h2⟩ := aux y x h
    linarith [mul_le_mul_of_nonneg_right (decay_anti h1.le) (sub_nonneg.mpr h.le)]

def dsec (x : ℝ) := -(exp x)/(1+exp x)^2

theorem decay_deriv (x : ℝ) : HasDerivAt decay (dsec x) x := by
  have h := (hasDerivAt_const x (1:ℝ)).div
    ((Real.hasDerivAt_exp x).const_add 1) (by positivity)
  simpa only [zero_mul,one_mul,zero_sub,decay,dsec] using h

theorem decay_unit (x : ℝ) : |decay x| ≤ 1 := by
  unfold decay
  rw [abs_of_pos (by positivity)]
  exact div_le_self zero_le_one (by linarith [exp_pos x])

theorem dsec_unit (x : ℝ) : |dsec x| ≤ 1 := by
  unfold dsec
  rw [abs_div,abs_neg,abs_of_pos (exp_pos _),abs_of_nonneg (sq_nonneg (1+exp x)),div_le_iff₀ (by positivity)]
  linarith [exp_pos x,sq_nonneg (exp x)]

theorem dsec_x (x : ℝ) : |x*dsec x| ≤ 1 := by
  unfold dsec
  rw [abs_mul,abs_div,abs_neg,abs_of_pos (exp_pos _),abs_of_nonneg (sq_nonneg (1+exp x)),
    ←mul_div_assoc,div_le_iff₀ (by positivity)]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (exp_pos x).le,exp_pos x]
  · rw [abs_of_nonpos h]
    have hv := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (exp_pos x).le
    rw [Real.exp_neg,inv_mul_cancel₀ (exp_pos x).ne'] at hv
    linarith [exp_pos x,sq_nonneg (exp x)]

theorem lip_by_deriv {f g : ℝ → ℝ} {B : ℝ}
    (h : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, |g x| ≤ B) (x y : ℝ) :
    |f y-f x| ≤ B*|y-x| := by
  have aux (u v : ℝ) (hu : u<v) : |f v-f u| ≤ B*|v-u| := by
    obtain ⟨t,_,he⟩ := exists_hasDerivAt_eq_slope f g hu
      (continuous_iff_continuousAt.mpr (fun z => (h z).continuousAt)).continuousOn
      (fun z _ => h z)
    rw [←(eq_div_iff (sub_ne_zero.mpr hu.ne')).mp he,abs_mul]
    exact mul_le_mul_of_nonneg_right (hg _) (abs_nonneg _)
  rcases lt_trichotomy x y with h|h|h
  · exact aux x y h
  · subst y;simp
  · rw [abs_sub_comm,abs_sub_comm y]
    exact aux y x h

theorem lip_decay (x y : ℝ) : |decay x-decay y| ≤ |x-y| := by
  simpa only [one_mul] using lip_by_deriv decay_deriv dsec_unit y x

theorem lip_drive (x y z : ℝ) :
    |x*decay (x*z)-y*decay (y*z)| ≤ 2*|x-y| := by
  apply lip_by_deriv (f:=fun t => t*decay (t*z))
    (g:=fun t => decay (t*z) + t*z*dsec (t*z)) _ _ y x
  · intro t
    have h := (hasDerivAt_id' t).mul ((decay_deriv (t*z)).comp t ((hasDerivAt_id' t).mul_const z))
    convert h using 1
    simp only [Function.comp_apply]
    ring
  · intro t
    exact (abs_add_le _ _).trans (by linarith [decay_unit (t*z),dsec_x (t*z)])

end MAIS.CoinLine.Parity
