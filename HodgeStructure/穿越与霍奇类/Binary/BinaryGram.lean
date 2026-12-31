import BinaryBudget
import Mathlib.Tactic.Ring

namespace Binary
variable {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [CommRing R] {p : R} {w : I → J → R}

def entry (p : R) (a i : I) (b j : J) : R :=
  if a = i then (if b = j then 1+(p-1)*(p-2) else 2-p)
  else (if b = j then 1 else 0)

omit [Fintype I] [Fintype J] in
theorem split_entry (p z : R) (a i : I) (b j : J) :
    entry p a i b j * z =
    (if a = i then (if b = j then p*(p-2)*z else 0) else 0) +
    (if a = i then (2-p)*z else 0) + (if b = j then z else 0) := by
  unfold entry
  split_ifs <;> ring

def observed (p : R) (w : I → J → R) (a : I) (b : J) : R :=
  ∑ i, ∑ j, entry p a i b j * w i j

theorem evaluate (p : R) (w : I → J → R) (a : I) (b : J) :
    observed p w a b = p * (p-2) * w a b + (2-p) * (∑ j, w a j) + ∑ i, w i b := by
  unfold observed
  simp only [split_entry,Finset.sum_add_distrib,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Fintype.sum_ite_eq,Finset.mul_sum]

theorem restricted (p : R) (hr : ∀ i, ∑ j, w i j = 0) (hc : ∀ j, ∑ i, w i j = 0)
    (a : I) (b : J) : observed p w a b = p * (p-2) * w a b := by
  rw [evaluate,hr,hc,mul_zero,add_zero,add_zero]

theorem injective_test [NoZeroDivisors R] (hp : p * (p-2) ≠ 0)
    (hr : ∀ i, ∑ j, w i j = 0) (hc : ∀ j, ∑ i, w i j = 0)
    (hw : observed p w = 0) : w = 0 := by
  funext i j
  have h := congrFun (congrFun hw i) j
  rw [restricted p hr hc] at h
  exact (mul_eq_zero.mp h).resolve_left hp

end Binary
