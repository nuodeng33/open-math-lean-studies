import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import PolarSlope

namespace Polar
open Finset
variable {K I J : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype I] [Fintype J]

def dir (d u : I → J → K) (c : I → K) (j : J) :=
    ∑ i, (d i j * (c i - d i j) - u i j)

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype J] in
theorem expanded (d u : I → J → K) (c : I → K) (j : J) (t : K) :
    (∑ i, ((d i j + t * (c i - d i j))^2 - (d i j)^2 - 2*t*u i j)) =
      2*t*dir d u c j + t^2*∑ i, (c i - d i j)^2 := by
  unfold dir
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem allDir (d u : I → J → K) (c : I → K) (center : ∀ i, ∑ j, d i j = 0) :
    ∑ j, dir d u c j = -(∑ i, ∑ j, ((d i j)^2 + u i j)) := by
  unfold dir
  rw [sum_comm, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, center, zero_mul, sum_add_distrib,
    sq]
  ring

theorem compress (d u : I → J → K) (c : I → K) (center : ∀ i, ∑ j, d i j = 0)
    (off : ∀ i j, 0 ≤ u i j)
    (least : ∀ j (t : K), 0 < t → t ≤ 1 →
       0 ≤ ∑ i, ((d i j + t * (c i - d i j))^2 - (d i j)^2 - 2*t*u i j)) :
    ∀ i j, d i j = 0 ∧ u i j = 0 := by
  have slope (j : J) : 0 ≤ dir d u c j := by
    apply rightSlope _ (∑ i, (c i - d i j)^2)
    · exact sum_nonneg fun _ _ => sq_nonneg _
    intro t ht ht'
    rw [← expanded]
    exact least j t ht ht'
  have e := sum_nonneg (s := univ) (fun j _ => slope j)
  rw [allDir d u c center] at e
  have ok (i : I) (j : J) := add_nonneg (sq_nonneg (d i j)) (off i j)
  intro i j
  have a := single_le_sum (f := fun j => (d i j)^2 + u i j)
    (fun j _ => ok i j) (mem_univ j)
  have b := single_le_sum (f := fun i => ∑ j, ((d i j)^2 + u i j))
    (fun i _ => sum_nonneg (fun j _ => ok i j)) (mem_univ i)
  have z : (d i j)^2 + u i j ≤ 0 := (a.trans b).trans (neg_nonneg.mp e)
  exact ⟨sq_eq_zero_iff.mp (le_antisymm (by linarith [off i j]) (sq_nonneg _)),
    le_antisymm (by linarith [sq_nonneg (d i j)]) (off i j)⟩

end Polar
