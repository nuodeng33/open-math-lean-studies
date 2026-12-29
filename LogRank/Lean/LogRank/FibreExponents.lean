module

public import LogRank.FibreObstruction

/-! Reparametrize the additive rank budget by any fixed power strictly below one of the tested rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fibre

open Finset Matrix Module Switchboard Axis LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}


def level (r : ℕ) := height r + 5
def count (r : ℕ) := 2^level r
def slots (r n : ℕ) := 32 * (count r)^n
def linearPrice (r n : ℕ) := (2*n+3)*level r + 6

theorem length_cost (r n : ℕ) :
    extraCost r (count r) (slots r n) ≤ linearPrice r n := by
  have hs : height (count r) = level r+1 := by rw [height,count,Nat.log_pow (by decide)]
  have hq : height (slots r n) = 5+level r*n+1 := by
    rw [slots,count,show (32:ℕ) = 2^5 by decide,← pow_mul,← pow_add,height,
      Nat.log_pow (by decide)]
  unfold extraCost indexCost linearPrice
  rw [hs,hq]
  unfold level
  nlinarith

theorem bound_rank [Fintype X] [Fintype Y] (f : X → Y → Bool) (n : ℕ)
    (hr : (commMatrix f).rank ≤ r) :
    (commMatrix (bundle (count r) (slots r n) f)).rank ≤ count r ^ (n+3) := by
  have hr' : r ≤ count r :=
    (lt_two_height r).le.trans (Nat.pow_le_pow_right (by decide) (by unfold level; omega))
  have ht : 32 ≤ count r :=
    Nat.pow_le_pow_right (n := 2) (i := 5) (j := level r) (by decide) (by unfold level; omega)
  apply (rank_bundle _ _ f).trans
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right ((count r)^n) ht))
    (hr.trans hr')).trans_eq
  rw [pow_add]
  ring

theorem fits (hb : 0 < b) (ha : a^(n+3) ≤ r^n) (hr : r ≤ b^(n+3)) :
    2*(10*a+1) ≤ 32*b^n := by
  have he : a ≤ b^n := by
    apply (Nat.pow_le_pow_iff_left (by omega : n+3 ≠ 0)).mp
    rw [← pow_mul,mul_comm n,pow_mul]
    exact ha.trans (Nat.pow_le_pow_left hr n)
  have hp : 0 < b^n := by positivity
  omega

end LogRank.Fibre
