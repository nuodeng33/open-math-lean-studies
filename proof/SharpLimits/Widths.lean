module

public import SharpLimits.Seeds

@[expose] public section
namespace MultiplicationBudget.SharpLimits
open Packing Packing.Scale Pools CutRanks Variations AlgebraicBoundary Finset
noncomputable section

variable {m h R j q z t r : ℕ}

lemma scale_width (h R j q z : ℕ) :
    32*h*width R j q z = z*(price h R j*4^q) := by
  unfold width price
  ring

lemma room_width (h R j q m : ℕ) :
    32*h*width R j q (minWidth h R j q m) ≤ m := by
  rw [scale_width,minWidth]
  exact Nat.div_mul_le_self _ _

lemma maximal_width (hp : 0 < h) (hr : 0 < R)
    (hi : z = minWidth h R j q m) (hz : 0 < z) :
    m < 2*price h R j*4^q*z := by
  have p : 0 < price h R j := price_pos hp hr
  have bound : m < (z+1)*(price h R j*4^q) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (by rw [hi]; exact Nat.lt_succ_self _)
  exact bound.trans_le ((Nat.mul_le_mul_right _ (show z+1 ≤ 2*z by omega)).trans_eq (by ring))

lemma minimum_slots (hp : 0 < h) (hr : 0 < R) (fit : 32*h*width R j q z ≤ m) :
    4*(4*width R j q z) ≤ 3*first m h ∧
    2*(3^q*z) ≤ first m h ∧ 2*(3^q*z) ≤ m := by
  have le : 32*width R j q z ≤ first m h := by
    rw [first,Nat.le_div_iff_mul_le hp]
    convert fit using 1
    ring
  have left : 3^q*z ≤ width R j q z := by
    unfold width
    have rp : 0 < R^j := by positivity
    apply le_trans _ (Nat.le_mul_of_pos_left _ rp)
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (by omega)
  have := Nat.div_le_self m h
  unfold first at *
  omega

lemma fee_time (hp : 0 < h) (m t : ℕ) : allowance m h t*t ≤ m := by
  have le : 16*h ≤ rate h := by unfold rate;nlinarith
  calc
    _ = size m h t*(16*h*t) := by unfold allowance; ring
    _ ≤ size m h t*steps h t := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ le)
    _ ≤ _ := Nat.div_mul_le_self _ _

lemma gap_time (e : Efficient m r h t) (le : r ≤ totalCost m) :
    (totalCost m-r)*t ≤ m^2 :=
  (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (rate_pos e.ph))).trans
    (e.fee le)

end
end MultiplicationBudget.SharpLimits
