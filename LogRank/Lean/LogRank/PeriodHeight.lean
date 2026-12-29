module

public import LogRank.PeriodDistribution
public import LogRank.EitherMenu

/-! The real zero-one rank of each difference has at most twice the original bit-length plus two. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {X Y : Type} {n k p q t : ℕ}

open LogRankConjecture
variable [Fintype X] [Fintype Y] {g : X → Spread.Word Y → Bool} {S : Finset (Spread.Word Y)}
  {b c L d r : ℕ}

theorem unsigned_rank (f : X → Y → Bool) :
    (bitMatrix f).rank ≤ (Paths.signed f).rank + 1 := by
  let J := vecMulVec (fun _ : X => (1:ℝ)) (fun _ : Y => 1)
  let D := diagonal (fun _ : X => (1/2:ℝ))
  have he : bitMatrix f = D * (J - Paths.signed f) := by
    ext x y
    cases h : f x y <;> norm_num [D,J,Paths.signed,diagonal_mul,vecMulVec_apply,h]
  rw [he,add_comm]
  exact (rank_mul_le_right _ _).trans ((rank_sub _ _).trans
    (Nat.add_le_add_right (rank_vecMulVec_le _ _) _))

theorem change_height (f : X → Y → Bool) (hr : (bitMatrix f).rank ≤ r) (T : Y → Y) :
    height (bitMatrix (Translates.change T f)).rank ≤ 2*height r+2 := by
  have hs := (Paths.signed_rank f).trans ((Nat.succ_le_succ hr).trans
    (Nat.succ_le_of_lt (lt_two_height r)))
  have ht := (Translates.change_rank T f).trans (Nat.pow_le_pow_left hs _)
  rw [← pow_mul,mul_comm (height r)] at ht
  apply (height_mono ((unsigned_rank _).trans (Nat.succ_le_succ ht))).trans
  apply (height_succ _).trans
  simp [height,Nat.log_pow]

def menuCost (l c : ℕ) := (c+2)*(2*l+2)+2

theorem from_one {f : X → Y → Bool} (hr : (bitMatrix f).rank ≤ r) {T : Y → Y}
    {a : Bool} (h : Covers (Translates.change T f) a (2^c)) :
    Computes (Translates.change T f) (menuCost (height r) c) :=
  (Panels.one_cover h).weaken (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (change_height f hr T)) _)

end LogRank.Periods
