import UnitFrameFlow
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace UnitChart

open Finset
noncomputable section
variable (n r : ℕ)

/-- Coefficient clearing factor. -/
def lower (j : ℕ) : ℝ := (2*(n:ℝ)+r-2*(j+1))

def divis (j : ℕ) : ℝ := ∏ i ∈ range j, lower n r i
def wt (j : ℕ) : ℝ := (-1:ℝ)^j / ((j.factorial:ℝ)*divis n r j)

theorem succDivis (j : ℕ) :
    divis n r (j+1) = divis n r j * lower n r j := by
  rw [divis,prod_range_succ,divis]

theorem lowerPos (j : ℕ) (hr : 3 ≤ r) (hj : j < n) : 0 < lower n r j := by
  have i : (3:ℝ) ≤ r := by exact_mod_cast hr
  have k : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
  unfold lower
  linarith

theorem divisorPos (k : ℕ) (hr : 3 ≤ r) (hk : k ≤ n) :
    0 < divis n r k := by
  induction k with
  | zero => simp [divis]
  | succ j ih =>
    rw [succDivis]; exact mul_pos (ih (by omega)) (lowerPos n r j hr hk)

theorem commSum (k : ℕ) :
    (∑ i ∈ range k, (2*(n:ℝ)+r-2-4*i)) =
      (k:ℝ)*(2*n+r-2*k) := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]; ring

theorem recurrence (j : ℕ) (hr : 3 ≤ r) (hj : j < n) :
    wt n r (j+1) * ((j:ℝ)+1) * lower n r j = -wt n r j := by
  have h := divisorPos n r j hr hj.le
  have h' := lowerPos n r j hr hj
  have h'' : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  rw [wt,wt,succDivis,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  field_simp

theorem cancellation (j : ℕ) (hr : 3 ≤ r) (hj : j < n) :
    wt n r j +
    wt n r (j+1) * (∑ i ∈ range (j+1), (2*(n:ℝ)+r-2-4*i)) = 0 := by
  rw [commSum,Nat.cast_succ,← mul_assoc]
  change wt n r j + wt n r (j+1) * _ * lower n r j = 0
  rw [recurrence n r j hr hj,add_neg_cancel]

end
end UnitChart
