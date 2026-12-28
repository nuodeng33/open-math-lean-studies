module

public import LogRank.BlockFactor
public import LogRank.BlockDiagonal
public import LogRank.Criteria

/-! Comparing the true matrix, the two rectangle budgets and worst-case bit depth. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}


open LogRankConjecture

theorem capacity_le (n : ℕ) : capacity n ≤ 2^(2052*n) := by
  rw [capacity,Fintype.card_prod,Fintype.card_fin]
  unfold Key
  rw [Fintype.card_prod,Fintype.card_finset,Fintype.card_fin]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := n)).le)).trans
  rw [← pow_add,← pow_add,show n+n+2050*n = 2052*n by omega]

theorem thin_ones (B : Board n) : Covers (relation B) true (2^(2052*n)) :=
  (width_covers (f := relation B) (b := true) (width_upper B)).mono (capacity_le n)

theorem rank_ceiling (B : Board n) : (commMatrix (relation B)).rank ≤ 2^(2052*n) :=
  (width_rank (width_upper B)).trans (capacity_le n)

theorem depth_ceiling (B : Board n) :
    detCommComplexity (relation B) ≤ 2*n*n + 1 := by
  apply Computes.cost_le
  apply computes_direct
  rw [pow_mul _ (2*n),pow_mul _ 2]
  simp [Square,Letter]

end LogRank.BlockLift
