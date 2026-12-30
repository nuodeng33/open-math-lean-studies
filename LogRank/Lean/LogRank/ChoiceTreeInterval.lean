module

public import LogRank.ChoiceTreeBuild

/-! Choose a leaf width for every sufficiently large rank cap, with an explicit tradeoff between the two budgets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceTree

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock JointAddress JointSelect
variable {s ℓ j p v : ℕ} {t ε : ℝ}

theorem choose_s {L : ℕ} (hL : 408*2^h+256 ≤ L) :
    ∃ s : ℕ, 64 ≤ s ∧ 4*s+408*2^h ≤ L ∧ L+1 ≤ 4*s+408*2^h+4 :=
  ⟨(L-408*2^h)/4,by omega,by omega,by omega⟩

theorem fit_budget (hs : 64 ≤ s)
    (hR : height r ≤ 4*s+408*2^h+4)
    (hk : 2^(408*2^h+132)*k^4 ≤ r) : k ≤ 2^(s-32) := by
  have ht := hk.trans_lt ((lt_two_height r).trans_le
    (Nat.pow_le_pow_right (by decide) hR))
  rw [show 4*s+408*2^h+4 = 408*2^h+132+(s-32)*4 by omega,
    pow_add 2 (408*2^h+132),pow_mul] at ht
  exact (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    (Nat.le_of_mul_le_mul_left ht.le (by positivity))

theorem fit_height (hL : 1024*2^h ≤ Nat.log 2 r) :
    ∃ s : ℕ, 64 ≤ s ∧ 4*s+408*2^h ≤ Nat.log 2 r ∧
      height r ≤ 4*s+408*2^h+4 ∧ height r ≤ 8*s := by
  have he : (0:ℕ) < 2^h := by positivity
  obtain ⟨s,hs,ht,hh⟩ := choose_s (by omega : 408*2^h+256 ≤ Nat.log 2 r)
  exact ⟨s,hs,ht,hh,by unfold height; omega⟩

theorem rank_cap (hL : 1024*2^h ≤ Nat.log 2 r)
    (ht : 4*s+408*2^h ≤ Nat.log 2 r) : 2^(4*s+408*2^h) ≤ r := by
  have hr : r ≠ 0 := by
    intro hh
    have he : (0:ℕ) < 2^h := by positivity
    rw [hh,Nat.log_zero_right] at hL
    omega
  exact (Nat.pow_le_pow_right (by decide) ht).trans (Nat.pow_log_le_self _ hr)

end LogRank.ChoiceTree
