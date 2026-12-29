import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace CubicBlocks

abbrev Slot := Fin 3
abbrev Block := Matrix Slot Slot ℤ

/-- M² - M + I is the cyclotomic equation of the *negative* of M. -/
def err (M : Block) (i j : Slot) : ℤ :=
  (M * M) i j - M i j + (if i = j then 1 else 0)

/-- Equality on columns kills precisely the differences of coordinate vectors. -/
structure Valid (M : Block) (d : ℤ) : Prop where
  pos : ∀ i j, 0 ≤ M i j
  row : ∀ i, ∑ j, M i j = d
  col : ∀ j, ∑ i, M i j = d
  aug : ∀ i j k, err M i j = err M i k

variable {M : Block} {d : ℤ}

theorem rowSq (h : Valid M d) (i : Slot) : ∑ j, (M * M) i j = d * d := by
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, h.row, ← Finset.sum_mul, h.row]

theorem factor (h : Valid M d) (i j : Slot) :
    3 * err M i j = d * d - d + 1 := by
  have ht : (∑ k, err M i k) = d*d - d + 1 := by
    unfold err
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, rowSq h, h.row]
    simp
  rw [Fin.sum_univ_three, h.aug i 0 j, h.aug i 1 j, h.aug i 2 j] at ht
  linarith

theorem minCost (h : Valid M d) : 2 ≤ d := by
  have p : 0 ≤ d := by
    rw [← h.row 0]
    exact Finset.sum_nonneg fun i _ => h.pos 0 i
  by_contra! hlt
  have hc := factor h 0 0
  interval_cases d <;> norm_num at hc <;> omega

theorem atMin (h : Valid M 2) (i j : Slot) :
    (M * M) i j = M i j + if i = j then 0 else 1 := by
  have e := factor h i j
  unfold err at e
  split <;> split at e <;> first | contradiction | omega

end CubicBlocks
