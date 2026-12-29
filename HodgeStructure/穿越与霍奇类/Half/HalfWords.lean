import HalfCells

noncomputable section
open Finset
namespace HalfTest

variable {ι : Type} [Fintype ι]

def cell (x y : ι → ℝ) (b c : Bool) : Finset ι :=
  univ.filter fun i => decide (0 ≤ x i) = b ∧ decide (0 ≤ y i) = c

def totalAbs (x : ι → ℝ) (s : Finset ι) : ℝ := ∑ i ∈ s, |x i|

omit [Fintype ι] in
theorem cell_nonneg (x : ι → ℝ) (s : Finset ι) : 0 ≤ totalAbs x s :=
  sum_nonneg (fun _ _ => abs_nonneg _)

theorem pieces (x y z : ι → ℝ) :
    totalAbs z (cell x y true true) + totalAbs z (cell x y true false) +
    totalAbs z (cell x y false true) + totalAbs z (cell x y false false) =
       totalAbs z univ := by
  simp only [totalAbs,cell,sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases decide (0 ≤ x i) <;> cases decide (0 ≤ y i) <;> simp

theorem cellX (x y : ι → ℝ) (b c : Bool) :
    ∑ i ∈ cell x y b c, x i = if b then totalAbs x (cell x y b c)
        else -totalAbs x (cell x y b c) := by
  cases b
  · simp only [Bool.false_eq_true,ite_false,totalAbs,← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have h : ¬ 0 ≤ x i := by simpa using (mem_filter.mp hi).2.1
    rw [abs_of_neg (lt_of_not_ge h),neg_neg]
  · simp only [ite_true,totalAbs]
    apply sum_congr rfl
    intro i hi
    exact (abs_of_nonneg (show 0 ≤ x i by simpa using (mem_filter.mp hi).2.1)).symm

theorem cellY (x y : ι → ℝ) (b c : Bool) :
    ∑ i ∈ cell x y b c, y i = if c then totalAbs y (cell x y b c)
        else -totalAbs y (cell x y b c) := by
  have e : cell x y b c = cell y x c b := by simp [cell,and_comm]
  rw [e,cellX]

theorem apart (x y : ι → ℝ) {a b c d : Bool} (h : (a,b) ≠ (c,d)) :
    Disjoint (cell x y a b) (cell x y c d) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  simp only [cell,mem_filter] at h1 h2
  exact h (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2))

end HalfTest
