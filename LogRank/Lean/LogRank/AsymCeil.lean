module

public import LogRank.AsymSizes

/-! Round the two budgets so that every positive message count is allowed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Asym

open Finset Real
open scoped Classical
open LogRankConjecture
variable {X Y Z : Type} {a b c d j k m n p q r s t u v B C : ℕ} {f : X → Y → Bool}

/-- Round up without a logarithmic slack in the exponent. -/
theorem ceil_product (hr : 0 < r) (ha : 0 < a) :
    ∃ n, 1 ≤ n ∧ n ≤ r ∧ r ≤ a*n ∧ a*(n-1) < r := by
  refine ⟨(r-1)/a+1,Nat.succ_pos _,?_,?_,?_⟩
  · exact (Nat.add_le_add_right (Nat.div_le_self (r-1) a) 1).trans (by omega)
  · rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mod_add_div (r-1) a
    have := Nat.mod_lt (r-1) ha
    omega
  rw [Nat.add_sub_cancel]
  have := Nat.mod_add_div (r-1) a
  omega

/-- Allocate the rank bit length r to n stages, then the short-side budget a
to those stages. The long-side log cost fits inside r/k plus a linear charge. -/
theorem divide (hr : 1 ≤ r) (hk : 1 ≤ k) (hs : r ≤ a*a)
    (hp : 1140000*k*(height r+1) ≤ a) :
    ∃ n m, 1 ≤ n ∧ n ≤ a ∧ 1 ≤ m ∧ m ≤ 2*a ∧ a ≤ m*n ∧
      2*n+2 ≤ 2^m ∧ r ≤ a*n ∧ 1140000*(m*n) ≤ r/k+3420000*a := by
  let l := height r+1
  have ha : l ≤ a := (Nat.le_mul_of_pos_left _ (by omega : 0 < 1140000*k)).trans hp
  have h₀ : 0 < a := lt_of_lt_of_le (Nat.succ_pos _) ha
  obtain ⟨n,hn,hnr,h₁,h₂⟩ := ceil_product hr h₀
  have hna : n ≤ a := by
    by_contra! h
    exact h₂.not_ge (hs.trans (Nat.mul_le_mul_left _ (by omega)))
  obtain ⟨t,ht,hta,h₃,h₄⟩ := ceil_product h₀ hn
  have hq : 1140000*(l*(n-1)) ≤ r/k := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    rw [show (1140000*(l*(n-1)))*k = (1140000*k*l)*(n-1) by ring]
    exact (Nat.mul_le_mul_right _ hp).trans h₂.le
  refine ⟨n,l+t,hn,hna,by omega,by omega,?_,?_,h₁,?_⟩
  · rw [add_mul,Nat.mul_comm t n]
    omega
  · have hl : n+1 ≤ 2^height r := (Nat.add_le_add_right hnr _).trans (lt_two_height r)
    apply le_trans _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_right l t))
    rw [show l = height r+1 from rfl,pow_succ']
    omega
  have hy : t*n ≤ a+n := by
    rw [Nat.mul_comm]
    rw [Nat.mul_sub,Nat.mul_one] at h₄
    omega
  rw [Nat.mul_sub,Nat.mul_one] at hq
  rw [add_mul]
  omega

end LogRank.Asym
