import WeavePair

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {B C : Type*} [DecidableEq B] {b : I → B} {t : I × Bool → ℤ}

theorem chooseSign (x : ℤ) (hx : x ≠ 0) :
    ∃ c : ℤ, 2 ≤ |x|+c*x ∧ ∀ y : ℤ, 0 ≤ |y|+c*y := by
  rcases lt_or_gt_of_ne hx with h|h
  · refine ⟨-1,?_,fun y => ?_⟩
    · rw [abs_of_neg h]
      omega
    · linarith [le_abs_self y]
  · refine ⟨1,?_,fun y => ?_⟩
    · rw [abs_of_pos h]
      omega
    · linarith [neg_le_abs y]

theorem fullPrice (hz : ∑ i, t i = 0) (hf : flatOn (side b) t) (i : I) (o : Bool)
    (hi : t (i,o) ≠ 0) : 2 * copies b (b i) ≤ size t := by
  obtain ⟨c,hc,h⟩ := chooseSign _ hi
  rw [← plusMinus t hz c, Fintype.sum_prod_type]
  unfold copies
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [Fintype.sum_bool]
  by_cases he : b j = b i
  · rw [ite_eq_left he,mul_one]
    have hj := hf (j,o) (i,o) (show (b j,o) = (b i,o) by rw [he])
    rw [←hj] at hc
    cases o
    · exact hc.trans (le_add_of_nonneg_left (h _))
    · exact hc.trans (le_add_of_nonneg_right (h _))
  · rw [ite_eq_right he,mul_zero]
    exact add_nonneg (h _) (h _)

theorem oneFullGroup (f : I → C) {s : Set C} (ht : uses (Within (tag f) s) t)
    (hz : ∑ i, t i = 0) (hf : flatOn (side b) t) :
    ∃ i : I, (∀ j, b j = b i → f j ∈ s) ∧ 2 * copies b (b i) ≤ size t := by
  obtain ⟨⟨i,o⟩,hi⟩ := Function.ne_iff.mp ht.1
  refine ⟨i,?_,fullPrice hz hf i o hi⟩
  intro j hj
  by_contra hn
  exact hi ((hf (i,o) (j,o) (show (b i,o) = (b j,o) by rw [hj])).trans
    (ht.2 (j,o) hn))

end
end FiniteHodge
