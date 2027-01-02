import WcBase
import Mathlib.Algebra.BigOperators.Fin

namespace WeightCircle

structure Row where
  n : ℕ
  size : 0 < n
  weight : Fin n → ℕ
  order : Monotone weight

namespace Row
variable (X : Row)

def g : ℝ := X.n
def a : ℝ := 2 * X.g + 1
def budget : ℝ := X.g * X.a
def w (i : Fin X.n) : ℝ := X.weight i
def r (i : Fin X.n) : ℝ := (i.val : ℝ)+1
def total : ℝ := ∑ i, X.w i
def lo (i : Fin X.n) := X.r i ^ 2
def hi (i : Fin X.n) := (X.w i + X.r i)^2
def jump (i : Fin X.n) := X.hi i - X.lo i

theorem rank : 1 ≤ X.g := by
  unfold g
  exact_mod_cast X.size

theorem high : 2 < X.a := by unfold a; linarith [X.rank]

theorem big : 0 < X.budget := by
  unfold budget; exact mul_pos (by linarith [X.rank]) (by linarith [X.high])

theorem nonneg : 0 ≤ X.total := by unfold total w; positivity

theorem arithmetic (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, ((i:ℝ)+1)) = (n:ℝ)*((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linarith only [ih]

theorem twice : (∑ i, X.r i) = X.g*(X.g+1)/2 := by
  unfold r g
  rw [Fin.sum_univ_eq_sum_range (fun i => (i:ℝ)+1)]
  linarith only [arithmetic X.n]

theorem expand (i : Fin X.n) :
    X.jump i = X.w i^2 + 2 * (X.w i * X.r i) := by
  unfold jump hi lo; ring

end Row
end WeightCircle
