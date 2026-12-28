module

public import LogRank.ParityMinors
public import LogRank.ParityAsymptotics
public import LogRank.PredictionTransfer

/-! Both candidate notions of matrix rank are bounded by the same explicit cap.
The moment bound is for the displayed table with no sign minimization. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ParityGrid

open Finset Grid Signal FourTree LogRank.Positive
variable {n t m q N k u : ℕ} {X Y I : Type}


open LogRankConjecture

def H [Fintype X] [Fintype Y] (f : X → Y → Bool) :=
  height (max (commMatrix f).rank (Paths.signed f).rank)

theorem panel_ranks (n : ℕ) :
    side n ≤ (commMatrix (table n)).rank ∧ H (table n) ≤ height (cap n + 1) := by
  have h := address_rank n (letters_pos n)
  refine ⟨side_rank_floor n,height_mono (max_le ?_ ?_)⟩
  · exact h.trans (Nat.le_succ _)
  exact (Paths.signed_rank _).trans (Nat.succ_le_succ h)

theorem win_at {p v A : ℕ} (h : A * height (cap n + 1)^p < (side n - 2)^v) :
    A * H (table n)^p < (detCommComplexity (table n))^v ∧
    ∀ k : ℕ, k^v ≤ A * H (table n)^p →
      (2:ℝ)^(k * side n) * moment (table n) (side n) < 1 := by
  have lower := (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (panel_ranks n).2 p)).trans_lt h
  constructor
  · exact lower.trans_le (Nat.pow_le_pow_left (by have := cost_lower n; omega) _)
  intro k hk
  have hk' : k < side n - 2 :=
    lt_of_not_ge fun h' => (hk.trans_lt lower).not_ge (Nat.pow_le_pow_left h' _)
  by_contra! hx
  have hc : 1 ≤ (2:ℝ)^((k+1)*side n) * moment (table n) (side n) := by
    have hpos : 0 ≤ moment (table n) (side n) := by
      unfold moment avg
      exact div_nonneg (sum_nonneg fun _ _ => (side_even n).pow_nonneg _) (by positivity)
    exact hx.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_right _ (Nat.le_succ k))) hpos)
  have := power_gap (side_pos n) hc (price_upper n)
  omega

end LogRank.ParityGrid
