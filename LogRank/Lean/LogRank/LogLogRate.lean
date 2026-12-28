module

public import LogRank.NearPower
public import LogRank.ExactThreshold

/-! A uniform quantitative conclusion in the original protocol and real 0/1 rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}


open LogRankConjecture
variable [Fintype X] [Fintype Y] {g : X → Y → Bool}

set_option exponentiation.threshold 20000

theorem power_inequality (hm : 1 ≤ m) (hr : 2^(2^(26*m)) ≤ (commMatrix g).rank) :
    detCommComplexity g ^ m ≤ (commMatrix g).rank ^ 17000 := by
  rw [matrix_eq] at hr ⊢
  obtain ⟨b,hb,hlo,hhi⟩ := near_root hm hr
  apply le_trans (Nat.pow_le_pow_left (explicit_protocol hb hlo).cost_le m)
  rw [← pow_mul,Nat.mul_comm 8500 m,pow_mul]
  apply le_trans (Nat.pow_le_pow_left hhi 8500)
  rw [← pow_mul]

theorem rate (g : X → Y → Bool) :
    detCommComplexity g ^ (Nat.log 2 (Nat.log 2 (commMatrix g).rank) / 26) ≤
      ((commMatrix g).rank+1) ^ 17000 := by
  let r := (commMatrix g).rank
  let m := Nat.log 2 (Nat.log 2 r) / 26
  change _ ^ m ≤ (r+1) ^ 17000
  by_cases hm : m = 0
  · rw [hm,pow_zero]
    exact Nat.one_le_pow _ _ (by omega)
  have h₁ : 26*m ≤ Nat.log 2 (Nat.log 2 r) := Nat.mul_div_le _ _
  have h₂ : 0 < Nat.log 2 r := by
    by_contra! ht
    apply hm
    unfold m
    rw [Nat.eq_zero_of_le_zero ht,Nat.log_zero_right]
  have h₃ : 0 < r := by
    by_contra! ht
    rw [Nat.eq_zero_of_le_zero ht,Nat.log_zero_right] at h₂
    omega
  have h₄ := (Nat.pow_le_pow_right (by decide : 0 < 2) h₁).trans
    (Nat.pow_log_le_self 2 (by omega))
  have h₅ : 2^(2^(26*m)) ≤ r := (Nat.pow_le_pow_right (by decide) h₄).trans
    (Nat.pow_log_le_self 2 (by omega))
  exact (power_inequality (g := g) (by omega : 1 ≤ m) h₅).trans
    (Nat.pow_le_pow_left (Nat.le_succ _) _)

end LogRank.Rounds
