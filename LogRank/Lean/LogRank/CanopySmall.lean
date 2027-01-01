module

public import LogRank.CanopyBounds

/-! At the input rank scale, every squared response at depth q is at most the inverse two thousandth power. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Canopy

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {H J X Y Z : Type} [Fintype H] [Fintype J] [Fintype Z]
    {U V : Finset X} {T W : Finset Y} {K : ℕ} {c R δ L : ℝ}


open LogRankConjecture
variable {f : X → Y → Bool} {x : X → H → ℝ} {y : Y → H → ℝ}
variable {k n d e g p q m : ℕ}

variable {r a b : ℕ}

set_option exponentiation.threshold 500000

theorem rate_small (hk : 2^256 ≤ K) :
    (K:ℝ)^2 * rate ((K:ℝ)^2400) 8 * (K:ℝ)^16000 ≤ 1 := by
  have hp : 1 ≤ (K:ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  have h0 := zero_lt_one.trans_le hp
  have h6 : 6^8 ≤ (K:ℝ) := by exact_mod_cast (le_trans (by decide : (6:ℕ)^8 ≤ 2^256) hk)
  rw [rate,← pow_mul,← mul_assoc,← mul_div_assoc,div_mul_eq_mul_div,
    div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  calc
    _ ≤ (K:ℝ)^2 * (K:ℝ) * (K:ℝ)^2400 * (K:ℝ)^16000 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h6 (by positivity)) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← pow_succ,← pow_add,← pow_add]
      exact pow_le_pow_right₀ hp (by decide)

theorem test_small (hk : 2^256 ≤ K) (hr : r+1 ≤ K^q)
    {M t : ℝ} (hm : M ≤ ((r:ℝ)+1)^2)
    (h : t^8 ≤ M * rate ((K:ℝ)^2400) 8 ^ q) :
    t ≤ 1 / ((r:ℝ)+1)^2000 := by
  have hp : 0 < K := by omega
  have h₁ : (r:ℝ)+1 ≤ (K:ℝ)^q := by exact_mod_cast hr
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (by positivity)
  rw [div_pow,one_pow,← pow_mul]
  refine h.trans ?_
  rw [le_div_iff₀ (by positivity)]
  have hf := rate_nonneg (by positivity : 0 < (K:ℝ)^2400) 8
  have hm' := hm.trans (pow_le_pow_left₀ (by positivity) h₁ 2)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm'
    (pow_nonneg hf _)) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ _)
    (mul_nonneg (sq_nonneg _) (pow_nonneg hf _))).trans ?_
  have h2 := pow_le_pow_left₀
    (mul_nonneg (mul_nonneg (sq_nonneg _) hf) (by positivity)) (rate_small hk) q
  rw [one_pow,mul_pow,mul_pow] at h2
  rw [← pow_mul,← pow_mul,Nat.mul_comm q,Nat.mul_comm q]
  rw [← pow_mul,← pow_mul] at h2
  exact h2

end LogRank.Canopy
