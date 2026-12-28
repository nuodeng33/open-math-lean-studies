module

public import LogRank.FastInvCost

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {d k h : ℕ}

def radix (d : ℕ) := 2*((d:ℝ)+1)
def speed (d : ℕ) := radix d ^ 10
def reserve (d : ℕ) := radix d ^ 8
def budget (d : ℕ) := radix d ^ (50*d)

theorem radix_two (d : ℕ) : 2 ≤ radix d := by unfold radix; linarith [Nat.cast_nonneg (α := ℝ) d]
theorem radix_ge (d : ℕ) : 1 ≤ radix d := by linarith [radix_two d]
theorem radix_pos (d : ℕ) : 0 < radix d := zero_lt_one.trans_le (radix_ge d)
theorem radix_self (d : ℕ) : (d:ℝ) ≤ radix d := by
  unfold radix
  linarith [Nat.cast_nonneg (α := ℝ) d]
theorem radix_four (hd : 1 ≤ d) : 4 ≤ radix d := by
  unfold radix
  linarith [show (1:ℝ) ≤ d by exact_mod_cast hd]
theorem radix_letter (d : ℕ) : 4*((d:ℝ)+1) ≤ radix d ^ 2 := by
  rw [sq]
  exact (show 4*((d:ℝ)+1) = 2*radix d by unfold radix; ring).trans_le
    (mul_le_mul_of_nonneg_right (radix_two d) (radix_pos d).le)
theorem speed_ge (d : ℕ) : 1 ≤ speed d := one_le_pow₀ (radix_ge d)
theorem speed_pos (d : ℕ) : 0 < speed d := zero_lt_one.trans_le (speed_ge d)
theorem reserve_pos (d : ℕ) : 0 < reserve d := pow_pos (radix_pos _) _
theorem budget_ge (d : ℕ) : 1 ≤ budget d := one_le_pow₀ (radix_ge d)
theorem reserve_room (hd : 1 ≤ d) (hk : k ≤ d) : 520 * (k:ℝ)^2 ≤ reserve d := by
  have he : 520 ≤ radix d ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) (radix_four hd) 6
    norm_num at this
    linarith
  unfold reserve
  rw [show (8:ℕ) = 6+2 by decide,pow_add]
  exact mul_le_mul he (pow_le_pow_left₀ (by positivity)
    ((Nat.cast_le.mpr hk).trans (radix_self d)) _) (sq_nonneg _) (by have := radix_pos d; positivity)

theorem mixed_le (hh : h ≤ k) (hk : k ≤ d) :
    mixedCoef (speed d) k h ≤ radix d ^ (12*h) := by
  have he : ((k-h).factorial:ℝ) * k.descFactorial h = k.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hh
  have hu : (k.descFactorial h:ℝ) ≤ radix d ^ h :=
    (show (k.descFactorial h:ℝ) ≤ (k:ℝ)^h by exact_mod_cast Nat.descFactorial_le_pow k h).trans
      (pow_le_pow_left₀ (by positivity) ((Nat.cast_le.mpr hk).trans (radix_self d)) h)
  have hv := radix_pos d
  have ht : (mixedCoef (speed d) k h) ≤ (k.descFactorial h:ℝ)^2 * speed d ^ h := by
    rw [mixedCoef,← he,div_le_iff₀ (by positivity),mul_pow]
    have ha : (1:ℝ) ≤ h.factorial := by exact_mod_cast Nat.factorial_pos h
    have hs := speed_pos d
    exact (le_mul_of_one_le_right (by positivity) ha).trans_eq (by ring)
  apply ht.trans
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu 2)
    (by have := speed_pos d; positivity : 0 ≤ speed d ^ h)).trans_eq
  unfold speed
  rw [← pow_mul,← pow_mul,← pow_add]
  congr 1
  omega

theorem mixed_price (hp : 1 ≤ h) (hh : h ≤ k) (hk : k ≤ d) :
    reserve d * ((mixedCoef (speed d) k h)^2 * (d:ℝ)^(h+h) *
      (2 * (4*((d:ℝ)+1))^(h+1))) ≤ (speed d ^ h)^4 := by
  have hb := radix_pos d
  have hs := speed_pos d
  have hm : 0 ≤ mixedCoef (speed d) k h := by unfold mixedCoef; positivity
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul (pow_le_pow_left₀ hm (mixed_le hh hk) 2)
      (pow_le_pow_left₀ (by positivity) (radix_self d) (h+h)) (by positivity) (by positivity))
      (mul_le_mul (radix_two d) (pow_le_pow_left₀ (by positivity) (radix_letter d) (h+1))
        (by positivity) hb.le) (by positivity) (by positivity)) (reserve_pos d).le).trans
  unfold reserve speed
  rw [← pow_mul,← pow_add,← pow_mul,← pow_succ',← pow_add,← pow_add,
    ← pow_mul,← pow_mul]
  exact pow_le_pow_right₀ (radix_ge d) (by omega)

end LogRank.Square.Fast
