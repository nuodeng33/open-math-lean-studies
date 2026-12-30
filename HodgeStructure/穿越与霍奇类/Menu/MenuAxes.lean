import MenuRank

open Matrix Module MeasureTheory Set Finset
namespace TestCost
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open TiltChoice

def halfZ : FormEight := !![1,0,1,0,0,1,-1,0;
    0,-2,0,0,0,0,0,0;
    -1,1,1,1,0,0,0,0;
    0,0,0,-2,0,0,0,0;
    0,0,-1,1,1,1,0,0;
    0,0,0,0,0,-2,0,0;
    0,0,0,0,-1,1,1,1;
    0,0,0,0,0,0,0,-2]

theorem half_z : rootZ = (2:ℤ) • halfZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem half_col (i : Eight) : rootZ.col i = (2:ℤ) • halfZ.col i := by
  rw [half_z]; rfl

theorem live_col (i : Eight) : halfZ.col i ≠ 0 := by
  intro h
  apply nonzero_col i
  rw [half_col,h,smul_zero]

theorem transfer2 (x : Eight → ℝ) (i : Eight) :
    (castVec (rootZ.col i) ⬝ᵥ x) = 2 * (castVec (halfZ.col i) ⬝ᵥ x) := by
  have h : castVec (rootZ.col i) = (2:ℝ) • castVec (halfZ.col i) := by
    rw [half_col]
    ext j
    simp [castVec]
  rw [h, smul_dotProduct,smul_eq_mul]

theorem full_sum (x : Eight → ℝ) :
    ∑ i, (castVec (halfZ.col i) ⬝ᵥ x)^2 = 2 * cost (toR rootG) x := by
  have h : (∑ i, (castVec (rootZ.col i) ⬝ᵥ x)^2) =
      4 * ∑ i, (castVec (halfZ.col i) ⬝ᵥ x)^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [transfer2]
    ring
  rw [certificate8,h]
  ring

theorem sub_sum {κ : Type*} [Fintype κ] (e : κ ↪ Eight) (x : Eight → ℝ) :
    ∑ i, (castVec (halfZ.col (e i)) ⬝ᵥ x)^2 ≤ 2 * cost (toR rootG) x := by
  classical
  rw [←full_sum]
  apply le_of_eq_of_le (b := ∑ i ∈ Finset.univ.image e, (castVec (halfZ.col i) ⬝ᵥ x)^2)
  · rw [Finset.sum_image e.injective.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => sq_nonneg _

end
end TestCost
