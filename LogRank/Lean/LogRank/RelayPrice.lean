module

public import LogRank.RelayCost
public import LogRank.GradeResult

/-! A fixed polynomial enlargement admits a sufficiently short endpoint protocol by the unconditional rank bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


def side (r : ℕ) := 128*r

theorem factors (hr : 2 ≤ r) : side r*side r*r ≤ r^17 := by
  have hh : 128 ≤ r^7 := (show 128 = 2^7 by decide).trans_le (Nat.pow_le_pow_left hr 7)
  unfold side
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hh)
    (Nat.mul_le_mul_right _ hh))).trans_eq
  ring

theorem small_table [Fintype X] [Fintype Y] {f : X → Y → Bool}
    (hr : 2 ≤ r) (hf : (commMatrix f).rank ≤ r) :
    (commMatrix (table (side r) (side r) f)).rank + 1 ≤ r^18 := by
  have hh := (upper (side r) (side r) f).trans ((Nat.mul_le_mul_left _ hf).trans
    (factors hr))
  exact (Nat.succ_le_succ hh).trans (Nat.pow_lt_pow_right hr (by decide : 17 < 18))

def strength (n : ℕ) := 18*n*17000+1
def threshold (n : ℕ) := (strength n+1)^(393216*(strength n)^2)

set_option exponentiation.threshold 20000 in
theorem affordable [Fintype A] [Fintype B] {M : A → B → Bool}
    (hr : 2 ≤ r) (hk : threshold n ≤ r)
    (hM : (commMatrix M).rank ≤ (r^18)^n) :
    detCommComplexity M ≤ r := by
  by_cases hd : (commMatrix M).rank < threshold n
  · exact (computes_rank_succ M).cost_le.trans (Nat.succ_le_of_lt (hd.trans_le hk))
  have hp : 1 ≤ strength n := Nat.succ_pos _
  apply (Nat.pow_le_pow_iff_left (by omega : strength n ≠ 0)).mp
  have hl := Grade.power_bound (g := M) hp (le_of_not_gt hd)
  apply (hl.trans (Nat.pow_le_pow_left hM 17000)).trans
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by rw [← mul_assoc]; exact Nat.le_succ _)

theorem room {d : ℕ} (hr : 2 ≤ r) (hd : d ≤ r) :
    64*(d+1) < side r := by unfold side;omega

end LogRank.Relay
