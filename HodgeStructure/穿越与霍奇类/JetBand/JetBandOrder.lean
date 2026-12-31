import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Tactic.Ring

namespace JetBand

def order (m p i : ℕ) := m * (p-i)
def cut (m p : ℕ) := m * (p-1) + 1
def line (m p i : ℕ) := cut m p - i
def low (m p i : ℕ) := min (order m p i) (line m p i)
def high (m p i : ℕ) := max (order m p i) (line m p i)
def tail (m p i : ℕ) := if i < p then line m p i else 0

def Descends (a : ℕ → ℕ) : Prop := ∀ i, a (i+1) ≤ a i - 1

theorem line_descends (m p : ℕ) : Descends (line m p) := by
  intro i
  unfold line
  omega

theorem order_descends {m : ℕ} (hm : 2 ≤ m) (p : ℕ) : Descends (order m p) := by
  intro i
  unfold order
  by_cases h : p ≤ i
  · simp [Nat.sub_eq_zero_of_le (show p ≤ i+1 by omega)]
  rw [show p-i = p-(i+1)+1 by omega, Nat.mul_add, Nat.mul_one]
  omega

theorem cut_large {m p : ℕ} (hm : 2 ≤ m) (hp : 2 ≤ p) :
    p+1 ≤ cut m p := by
  have h := Nat.mul_le_mul_right (p-1) hm
  unfold cut
  omega

theorem first_order {m p : ℕ} (hm : 2 ≤ m) (hp : 2 ≤ p) :
    order m p 0 = cut m p + (m-1) := by
  unfold order cut
  rw [Nat.sub_zero]
  have he : m*p = m*(p-1)+m := by
    calc
      _ = m*(p-1+1) := by rw [Nat.sub_add_cancel (show 1 ≤ p by omega)]
      _ = _ := by rw [Nat.mul_add,Nat.mul_one]
  omega

theorem later_order {m p i : ℕ} (hm : 2 ≤ m)
    (hi : 1 ≤ i) : order m p i ≤ line m p i := by
  induction i,hi using Nat.le_induction with
  | base => simp [order,line,cut]
  | succ j _ hj =>
    exact (order_descends hm p j).trans
      ((Nat.sub_le_sub_right hj 1).trans (by unfold line; omega))

theorem coincident (m p : ℕ) : order m p 1 = line m p 1 := by
  simp [order,line,cut]

end JetBand
