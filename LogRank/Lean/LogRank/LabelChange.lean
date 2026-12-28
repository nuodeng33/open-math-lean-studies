module

public import LogRank.BlockBounds
public import LogRank.MirrorRate

/-! Control the ordinary 0/1 rank after taking cellwise exclusive or. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}


variable {X Y : Type} [Fintype X] [Fintype Y]

def changeBy (f g : X → Y → Bool) (x : X) (y : Y) : Bool := f x y ^^ g x y

theorem change_rank (f g : X → Y → Bool) :
    (bitMatrix (changeBy f g)).rank ≤
      (bitMatrix f).rank + (bitMatrix g).rank + 2*(bitMatrix f).rank*(bitMatrix g).rank := by
  let M := bitMatrix fun x y => f x y && g x y
  have hl : M.rank ≤ (bitMatrix f).rank * (bitMatrix g).rank := by
    rw [← Dilute.rank_table]
    exact rank_pullInputs (Dilute.table f g) (fun x => (x,x)) (fun y => (y,y))
  have he : bitMatrix (changeBy f g) = bitMatrix f - (M - (bitMatrix g - M)) := by
    ext x y
    cases hf : f x y <;> cases hg : g x y <;> norm_num [M,changeBy,hf,hg]
  rw [he]
  have hh := (rank_sub M (bitMatrix g-M)).trans (Nat.add_le_add hl
    ((rank_sub (bitMatrix g) M).trans (Nat.add_le_add le_rfl hl)))
  exact (rank_sub _ _).trans ((Nat.add_le_add le_rfl hh).trans_eq (by ring))

theorem change_cap {f g : X → Y → Bool}
    (hf : (bitMatrix f).rank ≤ n) (hg : (bitMatrix g).rank ≤ m) :
    (bitMatrix (changeBy f g)).rank + 1 ≤ 2*(n+1)*(m+1) := by
  have he := (change_rank f g).trans (Nat.add_le_add
    (Nat.add_le_add hf hg) (Nat.mul_le_mul (Nat.mul_le_mul_left _ hf) hg))
  nlinarith

end LogRank.BlockLift
