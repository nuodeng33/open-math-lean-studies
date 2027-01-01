module

public import LogRank.CanopyPrice
public import LogRank.PaneScale

/-! Select a length by comparing an integer base to the rank cap. -/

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

theorem order_from_power (hK : 1 < K) (h₀ : K ≤ r+1) (h : (r+1)^4806 ≤ K^e) :
    ∃ q : ℕ, 0 < q ∧ r+1 ≤ K^q ∧ 2403*q ≤ e ∧
      (q:ℝ) * log (K:ℝ) ≤ 2*log ((r:ℝ)+1) := by
  let j := Nat.log K (r+1)
  have hl : K^(j+1) ≤ (r+1)^2 := by
    rw [pow_succ,sq]
    exact Nat.mul_le_mul (Nat.pow_log_le_self K (Nat.succ_ne_zero r)) h₀
  have hh := (Nat.lt_pow_succ_log_self hK (r+1) : r+1 < K^(Nat.log K (r+1)+1))
  refine ⟨j+1,Nat.succ_pos _,hh.le,?_,?_⟩
  · apply (Nat.pow_le_pow_iff_right hK).mp
    rw [Nat.mul_comm,pow_mul]
    exact (Nat.pow_le_pow_left hl _).trans (by rw [← pow_mul]; exact h)
  · have h₁ : 0 < K := lt_trans (by decide) hK
    have ht := log_le_log (by positivity)
      (show (K:ℝ)^(j+1) ≤ ((r:ℝ)+1)^2 by exact_mod_cast hl)
    rw [log_pow,log_pow,Nat.cast_ofNat] at ht
    exact ht

theorem small_log
    {N : ℝ} (hh : 1 ≤ (r:ℝ))
    (hn : 5000 * log ((r:ℝ)+1) ≤ PaneScale.coeff d * (log N)^2) :
    log ((((r+1)^4806:ℕ):ℝ) + 1) ≤ PaneScale.coeff d * (log N)^2 := by
  have h1 : 2 ≤ (r:ℝ)+1 := by linarith only [hh]
  have hx : 1 ≤ ((r:ℝ)+1)^4806 := one_le_pow₀ (by linarith only [hh])
  have he : (0:ℝ) ≤ log ((r:ℝ)+1) := Real.log_nonneg (by linarith only [hh])
  apply le_trans _ hn
  rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  apply (log_le_log (by positivity) (show ((r:ℝ)+1)^4806 + 1 ≤ ((r:ℝ)+1)^4807 by
    rw [pow_succ _ 4806]
    exact (add_le_add le_rfl hx).trans ((two_mul _).symm.trans_le
      (mul_comm _ _ |>.trans_le (mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hx)))))).trans
  rw [log_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (by norm_num) he

end LogRank.Canopy
