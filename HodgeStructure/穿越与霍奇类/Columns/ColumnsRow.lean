import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Columns

variable {m q j i b : ℕ} {u : List ℕ}

def valid (m : ℕ) (u : List ℕ) : Prop := ∀ q ∈ u, m ≤ q

def p : List ℕ → ℕ → ℤ
  | [], n => if n = 0 then 1 else 0
  | q::us, n => q*p us n + n*(p us (n-1)-p us n)

def gap (u : List ℕ) (i : ℕ) : ℤ := p u i - p u (i+1)

theorem gap_step (q j : ℕ) (u : List ℕ) :
    gap (q::u) j = ((q:ℤ)-j-1)*gap u j + j*gap u (j-1) := by
  cases j with
  | zero => simp [gap,p]; ring
  | succ j =>
    simp only [gap,p,Nat.succ_sub_one,Nat.cast_succ]
    ring

end Columns
