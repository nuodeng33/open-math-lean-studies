import HalfWords

noncomputable section
open Finset
namespace HalfTest
variable {ι : Type} [Fintype ι]

theorem shared (x y : ι → ℝ) (hx : totalAbs x univ = 6) (hy : totalAbs y univ = 6) :
    ∃ s : Finset ι, 1 ≤ |∑ i ∈ s, x i| ∧ 1 ≤ |∑ i ∈ s, y i| := by
  classical
  by_contra! h0
  have h (s : Finset ι) : Miss (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
    by_cases l : 1 ≤ |∑ i ∈ s, x i|
    · exact .inr (abs_lt.mp (h0 s l))
    · exact .inl (abs_lt.mp (lt_of_not_ge l))
  refine cells (cell_nonneg _ _) (cell_nonneg _ _) (cell_nonneg _ _) (cell_nonneg _ _)
    (cell_nonneg _ _) (cell_nonneg _ _) (cell_nonneg _ _) (cell_nonneg _ _)
    ((pieces x y x).trans hx) ((pieces x y y).trans hy) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [cellX x y,cellY x y,ite_true,Bool.false_eq_true,ite_false] using h (cell x y true true)
  · simpa only [cellX x y,cellY x y,ite_true,Bool.false_eq_true,ite_false] using h (cell x y true false)
  · simpa only [cellX x y,cellY x y,ite_true,Bool.false_eq_true,ite_false] using h (cell x y false true)
  · simpa only [cellX x y,cellY x y,ite_true,Bool.false_eq_true,ite_false] using h (cell x y false false)
  · have t := h (cell x y true true ∪ cell x y true false)
    have g := apart x y (show (true,true) ≠ (true,false) by decide)
    rw [sum_union g,sum_union g,cellX,cellX,cellY,cellY] at t
    simpa [sub_eq_add_neg,add_comm] using t
  · have t := h (cell x y true true ∪ cell x y false true)
    have g := apart x y (show (true,true) ≠ (false,true) by decide)
    rw [sum_union g,sum_union g,cellX,cellX,cellY,cellY] at t
    simpa [sub_eq_add_neg,add_comm] using t
  · have t := h (cell x y true true ∪ cell x y false false)
    have g := apart x y (show (true,true) ≠ (false,false) by decide)
    rw [sum_union g,sum_union g,cellX,cellX,cellY,cellY] at t
    simpa [sub_eq_add_neg,add_comm] using t
  · have t := h (cell x y true false ∪ cell x y false true)
    have g := apart x y (show (true,false) ≠ (false,true) by decide)
    rw [sum_union g,sum_union g,cellX,cellX,cellY,cellY] at t
    simpa [sub_eq_add_neg,add_comm] using t
  · have t := h (cell x y true false ∪ cell x y false false)
    have g := apart x y (show (true,false) ≠ (false,false) by decide)
    rw [sum_union g,sum_union g,cellX,cellX,cellY,cellY] at t
    simpa [sub_eq_add_neg,add_comm] using t
  · have t := h (cell x y false true ∪ cell x y false false)
    have g := apart x y (show (false,true) ≠ (false,false) by decide)
    rw [sum_union g,sum_union g,cellX,cellX,cellY,cellY] at t
    simpa [sub_eq_add_neg,add_comm] using t

end HalfTest
