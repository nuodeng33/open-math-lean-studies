module

public import ReverseBounds.Energy

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section


open AlgebraicBoundary

variable {m n c b r d M : ℕ} {D : Finset ℕ}

lemma Ledger.cauchy (h : Ledger b D n c) (hd : 0 < d) (le : d ≤ M) :
    (max ((count M D:ℝ)-d) 0)^2 / (level M-level d+2) ≤ (c:ℝ)+n := by
  let q := level M - level d + 2
  have pos : 0 < q := by unfold q; linarith [level_le hd le]
  rcases le_or_gt ((count M D:ℝ)-d) 0 with neg|big
  · rw [max_eq_right neg,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div]
    positivity
  rw [max_eq_left big.le]
  have he := h.dual hd le (div_pos big pos).le
  let v := (count M D:ℝ)-d
  have id : v^2/q = 2*(v/q)*v - (v/q)^2*q := by
    field_simp
    ring
  exact id.trans_le (sub_le_iff_le_add.mpr he)

/-- A single ledger supplies all thresholds simultaneously. -/
theorem IndependentPoint.thresholds (h : IndependentPoint b m r) :
    ∃ n ≤ m, ∃ D c, Ledger b D n c ∧ r+c ≤ n^2+4*n+1 ∧
      ∀ d M : ℕ, 0 < d → d ≤ M →
        (r:ℝ) + (max ((count M D:ℝ)-d) 0)^2 / (level M-level d+2) ≤
        (n:ℝ)^2+5*n+1 := by
  obtain ⟨n,hn,D,c,led,le⟩ := h.ledger
  refine ⟨n,hn,D,c,led,le,fun d M hd hm => ?_⟩
  have he : (r:ℝ)+c ≤ (n:ℝ)^2+4*n+1 := by exact_mod_cast le
  linarith only [he,led.cauchy hd hm]

theorem actual_thresholds (h : NoIdentity m r) :
    ∃ n ≤ m, ∃ D c, Ledger (2^m) D n c ∧ r+c ≤ n^2+4*n+1 ∧
      ∀ d M : ℕ, 0 < d → d ≤ M →
        (r:ℝ) + (max ((count M D:ℝ)-d) 0)^2 / (level M-level d+2) ≤
        (n:ℝ)^2+5*n+1 :=
  (point_of_noIdentity h).thresholds

theorem Ledger.tail_bound (h : Ledger b D n c) (hr : r+c ≤ n^2+4*n+1)
    (hn : n ≤ m) (hd : 0 < d) (le : d ≤ M)
    {u : ℝ} (hu : 0 ≤ u) (hu' : 2*u ≤ m) :
    (r:ℝ) ≤ (m:ℝ)^2 + 5*m + 1 - 2*u*((m:ℝ)-d) + u^2*(level M-level d+2)
      + 2*u*(n-count M D : ℝ) := by
  have he : (r:ℝ)+c ≤ (n:ℝ)^2+4*n+1 := by exact_mod_cast hr
  have hm : (n:ℝ) ≤ m := by exact_mod_cast hn
  have hx := mul_nonneg (sub_nonneg.mpr hm)
    (show 0 ≤ (m:ℝ)+n-2*u by linarith [Nat.cast_nonneg (α := ℝ) n])
  linarith only [hx,hm,h.dual hd le hu,he]

theorem IndependentPoint.capped (h : IndependentPoint b m r)
    (hd : 0 < d) (le : d ≤ M) (cap : b ≤ M)
    {u : ℝ} (hu : 0 ≤ u) (hu' : 2*u ≤ m) :
    (r:ℝ) ≤ (m:ℝ)^2 + 5*m + 1 - 2*u*((m:ℝ)-d) + u^2*(level M-level d+2) := by
  obtain ⟨n,hn,D,c,led,he⟩ := h.ledger
  simpa only [led.count_cap cap,sub_self,mul_zero,add_zero] using led.tail_bound he hn hd le hu hu'

end
end MultiplicationBudget.ReverseBounds
