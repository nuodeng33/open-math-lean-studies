import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace WeightCircle
variable {ι : Type} [Fintype ι]

theorem together (x y : ι → ℝ)
    (h : ∀ i j, (x i - x j)*(y i - y j) ≥ 0) :
    (∑ i, x i)*(∑ i, y i) ≤ Fintype.card ι * ∑ i, x i*y i := by
  have z : 0 ≤ ∑ i, ∑ j, (x i*y i - x i*y j - x j*y i + x j*y j) := by
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => by
      linarith only [h i j]))
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,
       ← Finset.mul_sum,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at z
  simp_rw [mul_left_comm _ (Fintype.card ι : ℝ),← Finset.mul_sum] at z
  linarith only [z]

theorem block (x y z : ι → ℝ) (h : ∀ i j, 0 ≤ x i * y j + x j * y i - 2 * z i * z j) :
    (∑ i, z i)^2 ≤ (∑ i, x i) * ∑ i, y i := by
  have e := Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
    Finset.sum_nonneg (s := Finset.univ) (fun j _ => h i j))
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
       ← Finset.sum_mul] at e
  linarith only [e]

end WeightCircle
