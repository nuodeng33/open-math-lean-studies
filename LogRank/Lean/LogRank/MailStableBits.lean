module

public import LogRank.MailStableReply

/-! Give the rank hypothesis to the column-counting step and translate
natural logarithmic budgets to bits. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Mail
open LogRankConjecture
variable {X Y : Type} {a b r : ℕ} {τ : ℝ}

theorem of_sturdy_rank [Fintype X] [Fintype Y] {f : X → Y → Bool}
    (hr : (commMatrix f).rank ≤ r) (ht : 0 < τ) (ha : τ*r ≤ (a : ℝ)*Real.log 2)
    (h : ∀ T : Finset X, T.Nonempty →
      let g := fun (i : ↥T) y => f i y
      (commMatrix g).rank ≤ r →
      Sturdy (Submodule.span ℝ (Set.range (col g))) τ →
      Nat.card (Set.range (col g)) ≤ 2^b) :
    Reply f (a + height r) b := by
  apply of_sturdy hr ht ha
  intro T hn g V hd hv
  exact h T hn ((col_finrank g).symm.trans_le hd) hv

theorem nats_to_bits (k : ℕ) : (k : ℝ) ≤ (↑(2*k) : ℝ) * Real.log 2 := by
  have he := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at he
  have ht : 1 ≤ 2*Real.log 2 := by linarith
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact (le_mul_of_one_le_right (Nat.cast_nonneg k) ht).trans_eq (by ring)

theorem bits_of_log {n k : ℕ} (h : Real.log (n : ℝ) ≤ k) : n ≤ 2^(2*k) := by
  by_cases hz : n = 0
  · exact hz.trans_le (Nat.zero_le _)
  have hp : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hh : (n : ℝ) ≤ 2^(2*k) := by
    rw [← Real.log_le_log_iff hp (by positivity),Real.log_pow]
    exact h.trans (nats_to_bits k)
  exact_mod_cast hh

theorem of_sturdy_log [Fintype X] [Fintype Y] {f : X → Y → Bool}
    (hr : (commMatrix f).rank ≤ r) (ht : 0 < τ) (ha : τ*r ≤ a)
    (h : ∀ T : Finset X, T.Nonempty →
      let g := fun (i : ↥T) y => f i y
      (commMatrix g).rank ≤ r →
      Sturdy (Submodule.span ℝ (Set.range (col g))) τ →
      Real.log (Nat.card (Set.range (col g)) : ℝ) ≤ b) :
    Reply f (2*a + height r) (2*b) := by
  exact of_sturdy_rank hr ht (ha.trans (nats_to_bits a))
    (fun T hn hd hs => bits_of_log (h T hn hd hs))

end LogRank.Mail
