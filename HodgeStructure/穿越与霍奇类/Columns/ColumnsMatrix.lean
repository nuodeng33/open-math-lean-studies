import ColumnsSecant
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

namespace Columns

variable {m q j i b : ℕ} {u : List ℕ}

variable {R : Type*}
open Finset

structure Col (R : Type*) where
  n : ℕ
  put : R → Fin n

def hit (C : Col R) (s : Finset R) (x : Fin C.n) :=
  (s.filter fun r => C.put r = x).card

def rest (C : Col R) (s : Finset R) (x : Fin C.n) :=
  s.filter fun r => ¬ C.put r = x

theorem total (C : Col R) (s : Finset R) :
    ∑ x, (hit C s x : ℤ) = s.card := by
  have e : ∑ x, hit C s x = s.card := by
    unfold hit
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  rw [← Nat.cast_sum,e]

theorem partition (C : Col R) (s : Finset R) (x : Fin C.n) :
    hit C s x + (rest C s x).card = s.card :=
  card_filter_add_card_filter_not _

theorem distinct {C : Col R} (s : Finset R) (x : Fin C.n)
    (h : Function.Injective C.put) : hit C s x ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  exact h ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

def count : List (Col R) → Finset R → ℤ
  | [], s => if s.card = 0 then 1 else 0
  | C::Cs,s => ∑ x, count Cs (rest C s x)

end Columns
