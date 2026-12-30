module

public import LogRank.GaussianPrices

/-! A reciprocal grid and a geometric average with one terminal error. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Mantle

open Finset

def ratio : ℝ := 32768 / 32769

theorem ratio_pos : 0 < ratio := by norm_num [ratio]

theorem weight_cap (l : ℕ) : (∑ j ∈ range l, ratio^j) ≤ 32769 := by
  have he : (∑ j ∈ range l, ratio^j) = 32769 * (1 - ratio^l) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [sum_range_succ,ih,pow_succ]
      have hr : 32769 * ratio = 32768 := by norm_num [ratio]
      linear_combination ratio^l * hr
  rw [he]
  linarith only [pow_nonneg ratio_pos.le l]

theorem size_floor {H : ℕ} {n : ℝ} (hH : 16 ≤ H) (hn : n = (2 : ℝ)^H) :
    32769 ≤ n := by
  rw [hn]
  exact le_trans (by norm_num : (32769 : ℝ) ≤ 2^16)
    (pow_le_pow_right₀ (by norm_num) hH)

theorem tail {H : ℕ} {n : ℝ} (hH : 16 ≤ H) (hn : n = (2 : ℝ)^H) :
    8192 * (ratio^(2^20 * H) * n^4) ≤ 1/n^8 := by
  have hp := size_floor hH hn
  have h1 : 1 ≤ n := by linarith
  have hn' : 0 < n := by linarith
  have hr : 2 * ratio^32768 ≤ 1 := by
    have hx : (2 : ℝ) ≤ (1 + 1/32768 : ℝ)^32768 :=
      le_trans (by norm_num)
        (one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1/32768) 32768)
    have ht := mul_le_mul_of_nonneg_right hx (pow_nonneg ratio_pos.le 32768)
    rw [← mul_pow,show (1 + 1/32768 : ℝ)*ratio = 1 by norm_num [ratio],one_pow] at ht
    exact ht
  have hpow : n^32 * ratio^(2^20 * H) ≤ 1 := by
    have ht := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ratio^32768) hr (H*32)
    rw [mul_pow,one_pow,← pow_mul] at ht
    rw [hn,← pow_mul,show 2^20 * H = 32768 * (H * 32) by ring]
    exact ht
  have hu : 8192 * n^12 ≤ n^32 := by
    calc
      _ ≤ n * n^12 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = n^13 := by ring
      _ ≤ n^32 := pow_le_pow_right₀ h1 (by decide)
  rw [le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_right hu (pow_nonneg ratio_pos.le _)).trans hpow)

theorem shift {f g z : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hz : z^2 ≤ 9 * (f * (g-f))) :
    32 * |z| ≤ f + 8192 * (ratio * g - f) := by
  have hfg : f ≤ g := by
    rcases hf.eq_or_lt with h|h
    · exact h.symm.trans_le hg
    by_contra! h'
    have hh := mul_neg_of_pos_of_neg h (sub_neg.mpr h')
    linarith only [sq_nonneg z,hz,hh]
  have hu : 32 * |z| ≤ f/2 + 4608 * (g-f) := by
    apply le_of_sq_le_sq _ (add_nonneg (by positivity) (mul_nonneg (by norm_num)
      (sub_nonneg.mpr hfg)))
    rw [mul_pow,sq_abs]
    nlinarith only [hz,sq_nonneg (f/2 - 4608 * (g-f))]
  unfold ratio
  linarith only [hu,hf,hfg]

theorem weighted {l : ℕ} {f z : ℕ → ℝ}
    (hf : ∀ j ≤ l, 0 ≤ f j)
    (hz : ∀ j < l, (z j)^2 ≤ 9 * (f j * (f (j+1)-f j))) :
    32 * |∑ j ∈ range l, ratio^j * z j| ≤
      (∑ j ∈ range l, ratio^j * f j) + 8192 * (ratio^l * f l) := by
  have h := mul_le_mul_of_nonneg_left
    (abs_sum_le_sum_abs (fun j => ratio^j * z j) (range l)) (by norm_num : (0:ℝ) ≤ 32)
  rw [mul_sum] at h
  have hs : (∑ j ∈ range l, 32 * |ratio^j * z j|) ≤
      ∑ j ∈ range l, (ratio^j * f j + 8192 * (ratio^(j+1) * f (j+1) - ratio^j * f j)) := by
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    have hn := pow_nonneg ratio_pos.le j
    rw [abs_mul,abs_of_nonneg hn,pow_succ]
    linear_combination mul_le_mul_of_nonneg_left
      (shift (hf j hj'.le) (hf _ hj') (hz j hj')) hn
  rw [sum_add_distrib,← mul_sum (a := (8192:ℝ)),sum_range_sub (fun j => ratio^j * f j)] at hs
  exact (h.trans hs).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_self _ (mul_nonneg (by positivity) (hf _ (Nat.zero_le _)))) (by norm_num)))

def scale (b : ℝ) (l j : ℕ) : ℝ := (2*b*l)/(l+j : ℝ)

theorem scale_floor {b : ℝ} {l j : ℕ} (hb : 1 ≤ b) (hl : 0 < l) (hj : j ≤ l) :
    b ≤ scale b l j := by
  have h₁ : (j:ℝ) ≤ l := by exact_mod_cast hj
  have h₂ : 0 < b := by linarith
  rw [scale,le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left h₁ h₂.le]

theorem scale_step {b : ℝ} {l : ℕ} (hb : 1 ≤ b) (hl : 0 < l) (j : ℕ) :
    scale b l (j+1) < scale b l j ∧
    Angle.delta (scale b l j) (scale b l (j+1)) = 2*b*l := by
  have h₁ : 0 < b := by linarith
  have h₂ : scale b l (j+1) < scale b l j := by
    unfold scale
    apply div_lt_div_of_pos_left (by positivity) (by positivity)
    push_cast
    linarith
  refine ⟨h₂,?_⟩
  rw [Angle.delta,div_eq_iff (sub_pos.mpr h₂).ne']
  unfold scale
  push_cast
  field_simp
  ring

end LogRank.Mantle
