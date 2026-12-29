module

public import LogRank.SubtableKeep

/-! At a cost just below the hard threshold the sample width plus a rank minor is exponential only in the original cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Subtable

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


theorem width_exp (hc : c ≤ r) :
    width r c + r ≤ 2^(c+2*Nat.log 2 r+12) := by
  have hr : r+1 ≤ 2^height r := lt_two_height _
  have hh : height r ≤ r+1 := Nat.succ_le_succ (Nat.log_le_self _ _)
  have ht : c+height r+1 ≤ 2*2^height r := by omega
  have hs : width r c ≤ 2^(c+2*Nat.log 2 r+11) := by
    unfold width
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 256 hr) ht)).trans_eq ?_
    rw [show 256 = (2:ℕ)^8 by decide,← pow_succ',← pow_add,← pow_add,← pow_add]
    congr 1
    unfold height
    omega
  have he : height r ≤ c+2*Nat.log 2 r+11 := by unfold height;omega
  have ht' := hr.trans (Nat.pow_le_pow_right (by decide : 0 < 2) he)
  rw [show c+2*Nat.log 2 r+12 = (c+2*Nat.log 2 r+11)+1 by omega,pow_succ]
  omega

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

theorem compact (f : X → Y → Bool) :
    Witness f (2^(detCommComplexity f+11))
      (detCommComplexity f-2*Nat.log 2 (commMatrix f).rank) := by
  let r := (commMatrix f).rank
  let d := detCommComplexity f
  have h₁ : d ≤ r+1 := (computes_rank_succ f).cost_le
  change Witness f (2^(d+11)) (d-2*Nat.log 2 r)
  rcases le_or_gt d (2*Nat.log 2 r) with h|h
  · have hx : r ≤ 2^d := (computes_min f).rank_le
    have hw : Witness f (0+r) 0 := keep (A := ∅) (B := ∅)
      (by simp) (by simp) (Nat.zero_le _)
    refine hw.weaken ?_ (by omega)
    rw [zero_add]
    exact hx.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  let c := d-2*Nat.log 2 r-1
  have hh : c+2*min c (Nat.log 2 r) < d := by omega
  have hw := (hard (show (commMatrix f).rank ≤ r from le_rfl) hh).witness
  have hc : c ≤ r := by omega
  exact hw.weaken ((width_exp hc).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))) (by omega)

end LogRank.Subtable
