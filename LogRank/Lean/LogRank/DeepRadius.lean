module

public import LogRank.DeepRecovery

/-! All coordinate dilations over k rounds cost at most a fixed power of the base. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}

open Jet Compression
open scoped Classical
variable {V V' : Type} [Fintype Z] [Fintype I] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {T U : X → Finset Y}



variable {v : ℕ}

set_option exponentiation.threshold 4000

def allowance (b v j : ℕ) : ℝ := (b:ℝ)^1026 * ((v:ℝ)^65)^j

theorem small_scale (hk : 1 ≤ k) (hv : 2^(32768*k^2) ≤ v) :
    4^(2*k)*2 ≤ v := by
  rw [show (4:ℕ) = 2^2 by decide,← pow_mul,← pow_succ]
  exact le_trans (Nat.pow_le_pow_right (by decide) (by nlinarith only [hk])) hv

theorem allowance_ge (hv : 1 ≤ v) (b j : ℕ) : (b:ℝ)^1026 ≤ allowance b v j :=
  le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (one_le_pow₀ (by exact_mod_cast hv : (1:ℝ) ≤ v)))

theorem allowance_final (hb : b = v^k) (h₂ : 2 ≤ b) : allowance b v k ≤ (b:ℝ)^1150 := by
  have he : ((v:ℝ)^65)^k = (b:ℝ)^65 := by
    rw [hb,Nat.cast_pow,← pow_mul,← pow_mul,Nat.mul_comm 65 k]
  rw [allowance,he,← pow_add]
  exact pow_le_pow_right₀ (b_one h₂) (by decide)

theorem allowance_add (hk : 1 ≤ k) (hv : 2^(32768*k^2) ≤ v) (hb : b = v^k)
    (j : ℕ) : (↑(2*k):ℝ)*(↑(b^16):ℝ)^64 ≤ allowance b v j := by
  have h₁ := deep_base hk hv
  have h₂ : 2 ≤ b := le_trans (by decide) (room_base (deep_room hk hv hb))
  have hh : v ≤ b := by
    rw [hb]
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < v) hk
  apply le_trans _ (allowance_ge (by omega : 1 ≤ v) b j)
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h₁.trans hh)) (by positivity)).trans
  rw [Nat.cast_pow,← pow_mul,← pow_succ']
  exact pow_le_pow_right₀ (b_one h₂) (by decide)

theorem allowance_next (hk : 1 ≤ k) (hv : 2^(32768*k^2) ≤ v) (hb : b = v^k)
    (hv' : ∀ x, en (z x) ≤ allowance b v j)
    (hl : ∀ x, en (z' x) ≤ 4^(2*k) * (en (z x) + (↑(2*k):ℝ)*(↑(b^16):ℝ)^64)) (x : X) :
    en (raised v z' x) ≤ allowance b v (j+1) := by
  change en ((v:ℝ)^16 • ((v:ℝ)^16 • z' x)) ≤ _
  rw [Square.en_factor,Square.en_factor]
  have hs := (hl x).trans (mul_le_mul_of_nonneg_left
    (add_le_add (hv' x) (allowance_add hk hv hb j)) (by positivity))
  rw [← two_mul,← mul_assoc] at hs
  have ha : 0 ≤ allowance b v j := by unfold allowance; positivity
  have hr := hs.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast small_scale hk hv : (4:ℝ)^(2*k)*2 ≤ v) ha)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (by positivity))
    (by positivity)).trans_eq
  rw [allowance,allowance,pow_succ _ j]
  ring

end LogRank.Rounds
