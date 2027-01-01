module

public import LogRank.CanopyForce
public import LogRank.CanopyDeep

/-! Bounds on the rank height, selection loss and inverse amplitude budget. -/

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

theorem bits (hk : 2^256 ≤ K) (hq : q ≤ K) (hr : r+1 ≤ K^q) :
    height r ≤ K^2 := by
  have hp : (0:ℕ) < K := by omega
  have hh : r < 2^(K^2) := by
    rw [sq,pow_mul]
    exact lt_of_lt_of_le (show r < K^q from hr)
      ((Nat.pow_le_pow_left (Nat.lt_two_pow_self : K < 2^K).le q).trans
        (Nat.pow_le_pow_right (by positivity) hq))
  rcases Nat.eq_zero_or_pos r with hr'|hr'
  · subst r
    rw [height,Nat.log_zero_right,zero_add]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow hr'.ne' hh)

theorem log_le_square (hk : 0 < K) (hq : q ≤ K) (hr : r+1 ≤ K^q) :
    log ((r:ℝ)+1) ≤ (K:ℝ)^2 := by
  have hh := Real.log_le_log (by positivity) (show (r:ℝ)+1 ≤ (K:ℝ)^q by exact_mod_cast hr)
  rw [log_pow] at hh
  rw [sq]
  exact hh.trans ((mul_le_mul_of_nonneg_left
    ((log_le_sub_one_of_pos (Nat.cast_pos.mpr hk)).trans (sub_le_self _ zero_le_one))
    (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hq) (Nat.cast_nonneg _)))

theorem product_cap (hk : 2^256 ≤ K) :
    productScale K 8 ≤ ((K^204004:ℕ):ℝ)^2 := by
  have h4 : 4 ≤ (K:ℝ) := by exact_mod_cast (le_trans (by decide : 4 ≤ (2:ℕ)^256) hk)
  rw [productScale,Nat.cast_pow,← pow_mul,← pow_mul, mul_assoc,← pow_add]
  exact FacetFlow.boost (by linarith) h4 (by decide)

theorem stake_cap (hk : 0 < K) (hq : q ≤ K) (hr : r+1 ≤ K^q) :
    stake K * log ((r:ℝ)+1) ≤ ((K^204004:ℕ):ℝ) := by
  refine (mul_le_mul_of_nonneg_left (log_le_square hk hq hr) (show 0 ≤ stake K by
    unfold stake; positivity)).trans_eq ?_
  rw [stake,← pow_add,Nat.cast_pow]

end LogRank.Canopy
