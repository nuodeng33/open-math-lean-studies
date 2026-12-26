module

public import TensorFrontiers.TR19.Hopf.Many.Statement
public import Mathlib.Tactic

/-!
# Grouping identical characters in characteristic two

Two applications of the same coefficient recurrence cancel all mixed
terms. Iterating this identity lets the kernel check only one branch per
set bit in the repetition count.
-/

@[expose] public section
set_option autoImplicit false

namespace TensorFrontiers.TR19.Hopf.FiveTest

open Borsuk Many

variable {k : ℕ}

private theorem diagonal (f : Fin k → Fin k → Bit) (hs : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = ∑ i, f i i := by
  let g := fun i j => if i < j then f i j else 0
  have h (i j : Fin k) : f i j = (g i j + g j i) + (if i = j then f i i else 0) := by
    rcases lt_trichotomy i j with hl | rfl | hr
    · simp [g, hl, hl.not_gt, hl.ne]
    · simp [g]
    · simp [g, hr, hr.not_gt, hr.ne', hs i j]
  calc
    _ = ∑ i, ∑ j, ((g i j + g j i) + (if i = j then f i i else 0)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => g j i), twice, zero_add]
      simp

def dropBy (e : Exps k) (s : ℕ) (i : Fin k) : Exps k :=
  fun j => if j = i then e j - s else e j

def step (r : Rule k) (s : ℕ) (g : Exps k → Bit) (e : Exps k) : Bit :=
  ∑ i, if r i = true ∧ s ≤ e i then g (dropBy e s i) else 0

private theorem drop_comm (e : Exps k) (s : ℕ) (i j : Fin k) :
    dropBy (dropBy e s i) s j = dropBy (dropBy e s j) s i := by
  funext t
  unfold dropBy
  split_ifs <;> rfl

private theorem drop_twice (e : Exps k) (s : ℕ) (i : Fin k) :
    dropBy (dropBy e s i) s i = dropBy e (s+s) i := by
  funext t
  by_cases ht : t = i <;> simp [dropBy, ht, Nat.sub_sub]

theorem double_step (r : Rule k) (s : ℕ) (hs : 0 < s) (g : Exps k → Bit) :
    step r s (step r s g) = step r (s+s) g := by
  funext e
  let f := fun i j =>
    if r i = true ∧ s ≤ e i then
      if r j = true ∧ s ≤ dropBy e s i j then g (dropBy (dropBy e s i) s j) else 0
    else 0
  have symm (i j) : f i j = f j i := by
    by_cases h : i = j
    · rw [h]
    unfold f
    rw [drop_comm, show dropBy e s i j = e j by simp [dropBy, Ne.symm h],
      show dropBy e s j i = e i by simp [dropBy, h]]
    split_ifs <;> rfl
  have expand : step r s (step r s g) e = ∑ i, ∑ j, f i j := by
    rw [step]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : r i = true ∧ s ≤ e i
    · simp [hi, step, f]
    · simp [hi, f]
  rw [expand, diagonal f symm, step]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold f
  rw [drop_twice, show dropBy e s i i = e i - s by simp [dropBy]]
  split_ifs <;> first | rfl | (exfalso; grind)

theorem single (r : Rule k) (L : List (Rule k)) :
    Many.coeff (r :: L) = step r 1 (Many.coeff L) := by
  funext e
  rw [Many.coeff, step]
  rfl

theorem pair (r : Rule k) (L : List (Rule k)) :
    Many.coeff (r :: r :: L) = step r 2 (Many.coeff L) := by
  rw [single, single, double_step r 1 (by decide)]

theorem four (r : Rule k) (L : List (Rule k)) :
    Many.coeff (r :: r :: r :: r :: L) = step r 4 (Many.coeff L) := by
  rw [pair, pair, double_step r 2 (by decide)]

end TensorFrontiers.TR19.Hopf.FiveTest
