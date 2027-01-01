import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-! Discrete summation of the Hilbert bound of the filtered thickening. -/
namespace ThickUpper
open Finset

theorem block (x d k : ℕ) :
    d * (x+k).choose k + (x+k).choose (k+1) ≤ (x+d+k).choose (k+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show x+(d+1)+k = x+d+k+1 by omega, Nat.choose_succ_succ, Nat.succ_mul]
    change (_ + _ + _ ≤ (x+d+k).choose k + (x+d+k).choose (k+1))
    have h := Nat.choose_le_choose k (show x+k ≤ x+d+k by omega)
    omega

theorem tail (x d k j : ℕ) (h : j*d ≤ x) :
    d * (∑ i ∈ range j, (x-(i+1)*d+k).choose k) +
      (x-j*d+k).choose (k+1) ≤ (x+k).choose (k+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have step := block (x-(j+1)*d) d k
    rw [show x-(j+1)*d+d+k = x-j*d+k by rw [Nat.succ_mul] at h ⊢; omega] at step
    specialize ih (by rw [Nat.succ_mul] at h; omega)
    rw [sum_range_succ, Nat.mul_add]
    omega

theorem top (a d k : ℕ) :
    d * (∑ i ∈ range (a/d+1), (a-i*d+k).choose k) ≤
      d * (a+k).choose k + (a+(k+1)).choose (k+1) := by
  have h := tail a d k (a/d) (Nat.div_mul_le_self _ _)
  rw [sum_range_succ',Nat.mul_add,Nat.zero_mul,Nat.sub_zero,add_comm]
  have hb := Nat.choose_le_choose (k+1) (show a+k ≤ a+(k+1) by omega)
  omega

theorem cost {a d k H e : ℕ}
    (high : H ≤ e * ∑ i ∈ range (a/d+1), (a-i*d+k).choose k) :
    (a+(k+1))*d*H ≤
      (a+(k+1)+(k+1)*d)*e*(a+(k+1)).choose (k+1) := by
  have key : (a+(k+1)) * (a+k).choose k =
      (a+(k+1)).choose (k+1)*(k+1) := by
    rw [← Nat.add_assoc]
    exact Nat.add_one_mul_choose_eq _ _
  calc
    _ ≤ (a+(k+1))*d*(e * ∑ i ∈ range (a/d+1), (a-i*d+k).choose k) :=
      Nat.mul_le_mul_left _ high
    _ = (a+(k+1))*e*(d * ∑ i ∈ range (a/d+1), (a-i*d+k).choose k) := by ring
    _ ≤ (a+(k+1))*e*(d * (a+k).choose k + (a+(k+1)).choose (k+1)) :=
      Nat.mul_le_mul_left _ (top _ _ _)
    _ = e*d*((a+(k+1)) * (a+k).choose k) +
        (a+(k+1))*e*(a+(k+1)).choose (k+1) := by ring
    _ = _ := by rw [key]; ring

end ThickUpper
