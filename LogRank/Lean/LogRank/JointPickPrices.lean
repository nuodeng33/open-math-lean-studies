module

public import LogRank.JointPickResult

/-! All selection parameters cost a fixed polynomial in the logarithms of the dimensions and the inverse test accuracy. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointPick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real
variable {t L s ε θ : ℝ}

set_option exponentiation.threshold 2000
def precision (k : ℕ) := ((k : ℝ)⁻¹)^400
def level (k : ℕ) := 1000*k

theorem first_price (hk : 64 ≤ k) :
    4*(1+(level k:ℝ)) ≤ (k:ℝ)^900*(precision k)^2 := by
  have h : (64:ℝ) ≤ k := by exact_mod_cast hk
  have hu : (1:ℝ) ≤ k := by linarith
  have hp : (0:ℝ) < k := by linarith
  rw [precision,← pow_mul,inv_pow,show 400*2=800 by decide,
    show 900=100+800 by decide,pow_add,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  unfold level
  push_cast
  apply le_trans _ (pow_le_pow_right₀ hu (by decide : 4 ≤ 100))
  have hv := pow_le_pow_left₀ (by norm_num) h 3
  norm_num at hv
  linarith only [mul_le_mul_of_nonneg_right hv hp.le,hu]

theorem second_price (hk : 64 ≤ k) :
    2*(2*(k:ℝ)^900*(1+k)+2*level k) ≤ (k:ℝ)^1400*precision k := by
  have h : (64:ℝ) ≤ k := by exact_mod_cast hk
  have hu : (1:ℝ) ≤ k := by linarith
  have hp : (0:ℝ) < k := by linarith
  rw [precision,inv_pow,show 1400=1000+400 by decide,pow_add,mul_assoc ((k:ℝ)^1000),
    mul_inv_cancel₀ (by positivity),mul_one]
  apply le_trans _ (pow_le_pow_right₀ hu (by decide : 904 ≤ 1000))
  have hx := le_self_pow₀ hu (by decide : (900:ℕ) ≠ 0)
  have hv := pow_le_pow_left₀ (by norm_num) h 3
  norm_num at hv
  unfold level
  push_cast
  have hm := mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (k:ℝ)^901)
  have he := pow_le_pow_right₀ hu (by decide : 900 ≤ 901)
  linarith only [hm,hx,he,hu]

theorem last_price (hk : 64 ≤ k) :
    2*(k:ℝ)^900*(1+k)+(k:ℝ)^1400*((k+2:ℕ)+1:ℝ) ≤ (k^1410:ℕ) := by
  have h : (64:ℝ) ≤ k := by exact_mod_cast hk
  have hu : (1:ℝ) ≤ k := by linarith
  push_cast
  apply le_trans _ (pow_le_pow_right₀ hu (by decide : 1402 ≤ 1410))
  have he (n : ℕ) (hn : n ≤ 1401) := pow_le_pow_right₀ hu hn
  linarith only [he 900 (by decide),he 901 (by decide),he 1400 (by decide),
    pow_nonneg (zero_le_one.trans hu) 1401,
    mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (k:ℝ)^1401)]

end LogRank.JointPick
