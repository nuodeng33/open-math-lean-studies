module

public import LogRank.FinalCounts

/-! A radius reserve to pay the rescaling after each round.
The number of rounds is fixed before the rank threshold is chosen. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}


set_option exponentiation.threshold 10000

def Radius (b k : ℕ) (x : ℝ) := x^k ≤ (b:ℝ)^(1200*k-128)

def boost (b k : ℕ) := ((b:ℝ)^9)^((k:ℝ)⁻¹)

theorem boost_power (b : ℕ) (hk : 0 < k) : boost b k ^ k = (b:ℝ)^9 :=
  Real.rpow_inv_natCast_pow (by positivity) hk.ne'

theorem boost_ge (hb : 2 ≤ b) (k : ℕ) : 1 ≤ boost b k := by
  have hp : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  exact Real.one_le_rpow (one_le_pow₀ hp) (by positivity)

theorem radius_power (hk : 0 < k) : 1025*k ≤ 1200*k-128 := by omega

theorem radius_base (hb : 2 ≤ b) : Radius b 1 1 := by
  rw [Radius,one_pow]
  exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))

theorem Radius.cap {x : ℝ} (h : Radius b k x) (hb : 2 ≤ b) (hk : 0 < k) :
    x ≤ (b:ℝ)^1200 := by
  apply le_of_pow_le_pow_left₀ hk.ne' (by positivity)
  rw [← pow_mul]
  exact h.trans (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ b by omega)) (by omega))

theorem Radius.next {x y : ℝ} (h : Radius b k x)
    (hb : 2 ≤ b) (hk : 0 < k) (hk' : 2*k ≤ b) (hbig : 2^(4*k) ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hy' : y ≤ x + (↑(2*k):ℝ)*(↑(b^16):ℝ)^64) :
    Radius b (4*k) ((boost b k)^2*y) := by
  have h1 : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  have h₂ : (↑(2*k):ℝ)*(↑(b^16):ℝ)^64 ≤ (b:ℝ)^1025 := by
    rw [Nat.cast_pow,← pow_mul]
    apply le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk' : (↑(2*k):ℝ) ≤ b)
      (by positivity))
    rw [← pow_succ']
  let z := max x ((b:ℝ)^1025)
  have hz : 0 ≤ z := hx.trans (le_max_left _ _)
  have hz' : Radius b k z := by
    rcases max_choice x ((b:ℝ)^1025) with H|H
    · unfold z; rw [H]; exact h
    unfold z Radius
    rw [H,← pow_mul]
    exact pow_le_pow_right₀ h1 (radius_power hk)
  have hm : y ≤ 2*z := by
    rw [two_mul]
    exact hy'.trans (add_le_add (le_max_left _ _) (h₂.trans (le_max_right _ _)))
  have hf : ((boost b k)^2)^(4*k) = (b:ℝ)^72 := by
    rw [← pow_mul,show 2*(4*k) = k*8 by omega,pow_mul,boost_power _ hk,← pow_mul]
  rw [Radius,mul_pow,hf]
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hm _) (by positivity))
  rw [mul_pow,Nat.mul_comm 4 k,pow_mul z]
  have hh : (2:ℝ)^(k*4) ≤ b := by rw [Nat.mul_comm k 4]; exact_mod_cast hbig
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hh (pow_le_pow_left₀ (pow_nonneg hz k) hz' 4) (by positivity) (by positivity))
    (by positivity))
  rw [← pow_mul,← pow_succ',← pow_add]
  exact pow_le_pow_right₀ h1 (by omega)

end LogRank.Rounds
