module

public import LogRank.PaneFlowPower

/-! Normalization of the selected bands and the exact exponents of both prices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PaneFlow

open Finset Real Matrix Jet Moment
open scoped Classical

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]


variable {k p q f b m r a : ℝ}

def gain (p : ℝ) := 1 / (4 * √p)

def rate (k p q : ℝ) := 4 / (k^1202 * √p * √q)

theorem positive_weight (hk : 1024 ≤ k)
    (hf : 64/k^1202 ≤ f) (hu : f^2 ≤ 4*p + 1/k^80000) :
    1/k^3000 ≤ p := by
  have hp := pos hk
  have h₀ : 1/k^1202 ≤ f := (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 64)
    (by positivity)).trans hf
  have h₁ := pow_le_pow_left₀ (by positivity) h₀ 2
  rw [div_pow,one_pow,← pow_mul] at h₁
  linarith only [h₁,hu,inv_gap hk (by decide : 1202*2 < 3000),
    inv_gap hk (by decide : 3000 < 80000),show 0 < 1/k^80000 by positivity]

theorem gain_sq (hp : 0 < p) : gain p ^ 2 = 1 / (16*p) := by
  rw [gain,div_pow,one_pow,mul_pow,Real.sq_sqrt hp.le]
  norm_num

theorem gain_unit (hk : 1024 ≤ k) (hp : 1/k^3000 ≤ p)
    (hb : b ≤ 4*p + 1/k^80000) : gain p ^ 2 * b ≤ 1 := by
  have h := pos hk
  have hh : 0 < p := lt_of_lt_of_le (by positivity) hp
  rw [gain_sq hh,one_div,inv_mul_le_iff₀ (by positivity),mul_one]
  linarith only [hp,hb,inv_gap hk (by decide : 3000 < 80000),hh]

theorem gain_test (hk : 1024 ≤ k) (hp : 1/k^3000 ≤ p)
    (hr : 0 < r) (he : p = r*a) (hm : 0 ≤ m) (hb : b ≤ 2*a*m) :
    gain p ^ 2 * (2*b + 1/k^80000) ≤ 4*m/r + 1/k^64000 := by
  have h := pos hk
  have hh : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hu : 1/k^80000 ≤ p * (1/k^64000) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hp (by positivity))
    rw [one_div,one_div,one_div,← mul_inv,← pow_add]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_right₀ (by linarith only [hk]) (by decide))
  have ha : 0 ≤ a := by
    exact nonneg_of_mul_nonneg_right (he ▸ hh.le) hr
  rw [gain_sq hh,one_div,inv_mul_le_iff₀ (by positivity),mul_add]
  have he' : 16*p*(4*m/r) = 64*(a*m) := by
    rw [he]
    field_simp
    ring
  rw [he']
  linarith only [hb,hu,mul_nonneg ha hm,show 0 < 1/k^80000 by positivity]

theorem rate_lower (hk : 0 < k) (hp : 0 < p) (hq : 0 < q) (hu : p ≤ 1)
    (hv : q ≤ 1) : 1/k^1202 ≤ rate k p q := by
  have hs : √p ≤ 1 := by simpa using Real.sqrt_le_sqrt hu
  have ht : √q ≤ 1 := by simpa using Real.sqrt_le_sqrt hv
  unfold rate
  apply le_trans (one_div_le_one_div_of_le (by positivity)
    (show k^1202 * √p * √q ≤ k^1202 from
      (mul_le_of_le_one_right (by positivity) ht).trans
        (mul_le_of_le_one_right (by positivity) hs)))
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem rate_signal (hp : 0 < p) (hq : 0 < q) (hf : 64/k^1202 ≤ f) :
    rate k p q ≤ (gain p * gain q) * f := by
  apply le_trans _ (mul_le_mul_of_nonneg_left hf (by unfold gain; positivity))
  unfold rate gain
  exact le_of_eq (by ring)

theorem rate_mass (hk : 0 < k) (hp : 0 < p) (hq : 0 < q) (hv : q ≤ 1)
    (hr : 0 ≤ r) (hm : p*m ≤ r * (5/k^4000)) :
    m ≤ r * rate k p q ^ 2 / k^1596 := by
  have he : p * rate k p q ^ 2 / k^1596 = 16 / (k^4000 * q) := by
    rw [rate,div_pow,mul_pow,mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt hq.le,← pow_mul]
    rw [show 4000 = 1202*2 + 1596 by decide,pow_add]
    field_simp
    ring
  have hu : 5 / k^4000 ≤ p * rate k p q ^ 2 / k^1596 := by
    rw [he,div_le_div_iff₀ (by positivity) (by positivity)]
    rw [mul_left_comm]
    nlinarith only [mul_le_of_le_one_right (show 0 ≤ k^4000 by positivity) hv,
      show 0 ≤ k^4000 by positivity]
  apply le_of_mul_le_mul_left _ hp
  exact hm.trans ((mul_le_mul_of_nonneg_left hu hr).trans_eq (by ring))

end LogRank.PaneFlow
