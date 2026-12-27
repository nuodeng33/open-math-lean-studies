module

public import LogRank.GateContraction

/-! Real rank of the Boolean gate. The signs are only used for the
probability calculation. The matrix here has entries zero and one. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k : ℕ}

def both (u v : Layer N) := bitMatrix (fun x y => u x y && v x y)

def liftGate (x y z w : Layer N) : Layer N :=
  fun i j => gate (x i j) (y i j) (z i j) (w i j)

theorem liftGate_eq (x y z w : Layer N) :
    bitMatrix (liftGate x y z w) = bitMatrix (fun _ _ => true) -
      ((bitMatrix y - both x y) - (both y z - bitMatrix z)) - (both w x - both z w) := by
  ext i j
  cases hx : x i j <;> cases hy : y i j <;> cases hz : z i j <;> cases hw : w i j <;>
    norm_num [liftGate,gate,both,hx,hy,hz,hw]

theorem liftGate_rank {x y z w : Layer N} (hp : 0 < m)
    (hx : (bitMatrix x).rank ≤ m) (hy : (bitMatrix y).rank ≤ m)
    (hz : (bitMatrix z).rank ≤ m) (hw : (bitMatrix w).rank ≤ m) :
    (bitMatrix (liftGate x y z w)).rank ≤ 7*m^2 := by
  have ha : (bitMatrix (fun _ _ : Fin N => true)).rank ≤ 1 :=
    bit_block_rank (f := fun _ _ : Fin N => true) (b := true) id id (fun _ _ => rfl)
  rw [liftGate_eq]
  have hxy := (meet_rank x y).trans (Nat.mul_le_mul hx hy)
  have hyz := (meet_rank y z).trans (Nat.mul_le_mul hy hz)
  have hzw := (meet_rank z w).trans (Nat.mul_le_mul hz hw)
  have hwx := (meet_rank w x).trans (Nat.mul_le_mul hw hx)
  have hl := (rank_sub _ _).trans (Nat.add_le_add hy hxy)
  have hr := (rank_sub _ _).trans (Nat.add_le_add hyz hz)
  have hh := (rank_sub _ _).trans (Nat.add_le_add hl hr)
  have hu := (rank_sub _ _).trans (Nat.add_le_add ha hh)
  have hv := (rank_sub _ _).trans (Nat.add_le_add hwx hzw)
  apply (rank_sub _ _).trans ((Nat.add_le_add hu hv).trans _)
  nlinarith

end LogRank.FourTree
