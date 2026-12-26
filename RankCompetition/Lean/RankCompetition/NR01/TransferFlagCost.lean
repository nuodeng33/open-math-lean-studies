module

public import RankCompetition.NR01.TransferGraphCost

/-! The odd allowance in the conjecture is exactly the parity switch
in the graph estimate after removing three labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset

namespace RankCompetition.NR01.Transfer

lemma budget_odd_allowance {m n : ℕ} (hm : 3 ≤ m) (h : n ≤ budget (m-3)) :
    8*n^2 ≤ (8+m%2)*2^m := by
  have he := Nat.pow_le_pow_left h 2
  rw [budget_sq] at he
  have hp : 2^m = 8*2^(m-3) := by
    calc
      _ = 2^(3+(m-3)) := by rw [Nat.add_sub_of_le hm]
      _ = _ := by rw [pow_add]; norm_num
  rw [hp]
  rcases Nat.mod_two_eq_zero_or_one m with h₀|h₀ <;> rw [h₀] <;> split at he <;> omega

lemma budget_pair {m a b : ℕ} (hm : 3 ≤ m)
    (ha : 3*a ≤ budget (m-2)) (hb : 3*b ≤ budget (m-2)) :
    a+b ≤ budget (m-3) := by
  have h := (budget_consecutive (m-3)).2
  rw [show m-3+1=m-2 by omega] at h
  omega

lemma budget_split {m a b : ℕ} (hm : 3 ≤ m)
    (ha : 3*a ≤ budget (m-1)) (hb : 3*b ≤ budget (m-3)) :
    a+b ≤ budget (m-3) := by
  have h := budget_add_two (m-3)
  rw [show m-3+2=m-1 by omega] at h
  omega

lemma budget_triple_four {m a b c : ℕ} (hm : 4 ≤ m)
    (ha : 3*a ≤ budget (m-2)) (hb : 3*b ≤ budget (m-4))
    (hc : 3*c ≤ budget (m-4)) :
    a+(b+c) ≤ budget (m-3) := by
  have h := budget_add_two (m-4)
  have h' := (budget_consecutive (m-4)).1
  rw [show m-4+2=m-2 by omega] at h
  rw [show m-4+1=m-3 by omega] at h'
  omega

lemma budget_triple_five {m a b c : ℕ} (hm : 5 ≤ m)
    (ha : 3*a ≤ budget (m-2)) (hb : 3*b ≤ budget (m-3))
    (hc : 3*c ≤ budget (m-5)) :
    a+(b+c) ≤ budget (m-3) := by
  have h := budget_add_two (m-5)
  have h' := (budget_consecutive (m-3)).2
  rw [show m-5+2=m-3 by omega] at h
  rw [show m-3+1=m-2 by omega] at h'
  omega

end RankCompetition.NR01.Transfer
