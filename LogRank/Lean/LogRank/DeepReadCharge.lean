module

public import LogRank.ScaledPasses
public import LogRank.DeepBudget

/-! Even orders up to twice the test parameter are affordable for exponentially longer words. -/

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



set_option exponentiation.threshold 4096

theorem deep_physical (hb : 2^limit (2*k) ≤ b) (hd : d ≤ 2^(3*k)) :
    d+d+1 ≤ b := by
  apply le_trans _ (room_power hb (by have := length_price (2*k); omega : 3*k+2 ≤ limit (2*k)))
  rw [pow_add]
  have := Nat.two_pow_pos (3*k)
  omega

theorem short_charge (hb : 2^limit (2*k) ≤ b) (hd : d ≤ 2^(3*k)) :
    normPrice d ^ 2 * slotCost (2*k) b ≤ precision b ^ 2 := by
  have h₁ : (2:ℝ)^(3*k+3) ≥ normPrice d := by
    have hh : 2*(d+2) ≤ 2^(3*k+3) := by
      rw [pow_add]
      have := Nat.two_pow_pos (3*k)
      omega
    unfold normPrice
    exact_mod_cast hh
  have h₂ : normPrice d ^ 2 * 4^(2*k) ≤ b := by
    apply (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (normPrice_pos d).le h₁ 2) (by positivity : (0:ℝ) ≤ 4^(2*k))).trans
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_mul,← pow_add]
    exact_mod_cast room_power hb (by have := length_price (2*k); omega)
  rw [slotCost,inv_pow,← div_eq_mul_inv]
  exact metric_charge (by have := room_base hb; omega) h₂

end LogRank.Rounds
