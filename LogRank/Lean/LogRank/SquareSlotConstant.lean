module

public import LogRank.SquareSlotWitness

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

theorem absorbRate_bound (d : ℕ) : absorbRate d ≤ (2:ℝ)^(10+4*d) := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9)
    (by norm_num : (9:ℝ) ≤ 2^4) d
  have hg : 1 ≤ (9:ℝ)^d := one_le_pow₀ (by norm_num)
  rw [absorbRate,← pow_mul,pow_mul' (3:ℝ),pow_add,pow_mul]
  norm_num at h ⊢
  linarith

theorem letters_bound (d : ℕ) : 4*((d:ℝ)+1) ≤ (2:ℝ)^(2+d) := by
  have h : (d:ℝ)+1 ≤ 2^d := by
    exact_mod_cast (show d+1 ≤ 2^d from Nat.lt_two_pow_self)
  rw [pow_add,show (2:ℝ)^2 = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem routeFee_bound (d : ℕ) : routeFee d ≤ (2:ℝ)^((2+d)*(d+1)) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (letters_bound d) _

theorem tilt_bound (d s : ℕ) : tilt d s ≤ (2:ℝ)^((10+4*d+(2+d))*s^2) := by
  rw [pow_mul,pow_add]
  have hb := zero_le_one.trans (tiltBase_ge d)
  exact pow_le_pow_left₀ hb (mul_le_mul (absorbRate_bound d)
    (letters_bound d) (by positivity) (by positivity)) _

theorem price_bound (d s : ℕ) :
    price d s ≤ (2:ℝ)^(((10+4*d+(2+d))*s^2)*2+(10+4*d)) := by
  rw [pow_add,pow_mul]
  exact mul_le_mul (pow_le_pow_left₀ (tilt_pos _ _).le (tilt_bound d s) 2)
    (absorbRate_bound d) (zero_le_one.trans (absorbRate_ge _)) (by positivity)

theorem basePrice_bound (d : ℕ) :
    basePrice d ≤ (2:ℝ)^(((2+d)*(d+1))*2 + (2*d*d)*2) := by
  have he : cutFee d = (2:ℝ)^(2*d*d) := by
    rw [cutFee,pow_mul,pow_mul]
    norm_num
  rw [basePrice,fee,← mul_assoc,← sq,he,pow_add,pow_mul _ ((2+d)*(d+1)) 2,pow_mul _ (2*d*d) 2]
  exact mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans (routeFee_ge d))
    (routeFee_bound d) 2) le_rfl (by positivity) (by positivity)

theorem peakCap_bound (d : ℕ) :
    peakCap d d ≤ (2:ℝ)^(10*d^3 + 30*d^2 + 10*d + 14) := by
  refine (mul_le_mul (price_bound d d) (basePrice_bound d)
    (zero_le_one.trans (basePrice_ge d)) (by positivity)).trans_eq ?_
  rw [← pow_add]
  congr 1
  ring

theorem windowConstant_bound (d k : ℕ) (hk : k ≤ d) :
    windowConstant d k ≤ (2:ℝ)^(10*d^3 + 30*d^2 + 10*d + 27) := by
  refine (window_mono d hk).trans ?_
  rw [windowConstant,show 10*d^3 + 30*d^2 + 10*d + 27 =
    13 + (10*d^3 + 30*d^2 + 10*d + 14) by omega,pow_add]
  norm_num
  linarith [peakCap_bound d,peakCap_ge d d]

/-- A uniform coefficient with a cubic exponent, valid for all finite alphabets. -/
theorem inversion_cubic (d : ℕ) (hd : 1 ≤ d) :
    Inverts d (2^(10*d^3 + 30*d^2 + 10*d + 27)) := by
  intro Z hZ f v k hf hv hspan hz hk hkd ε he he' ht
  exact (inversion_tilted d hd f v k hf hv hspan hz hk hkd ε he he' ht).trans
    (mul_le_mul_of_nonneg_right (windowConstant_bound _ _ (by omega)) he.le)

end LogRank.Square
