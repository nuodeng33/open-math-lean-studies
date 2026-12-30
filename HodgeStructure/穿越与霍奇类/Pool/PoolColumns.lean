import PoolLower

open Matrix Module MeasureTheory Set Finset
namespace TestCost
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open TiltChoice

theorem table8 : coefs rootG (fun _ : Eight => (8:ℚ)⁻¹) rootZ.col := by
  intro i j
  rw [← Finset.mul_sum]
  have h := congrArg (fun M => M i j) eight_choices
  simp only [Matrix.mul_apply,transpose_apply] at h
  have ht : (∑ k, (rootZ i k : ℚ) * rootZ j k) = 8 * (rootG i j : ℚ) := by
    exact_mod_cast h
  simp only [Matrix.col_apply]
  rw [ht]
  ring

theorem certificate8 (x : Eight → ℝ) :
    cost (toR rootG) x = (8:ℝ)⁻¹ * ∑ i, (castVec (rootZ.col i) ⬝ᵥ x)^2 := by
  rw [joint_value table8,Finset.mul_sum]
  simp

theorem positive8 (x : Eight → ℝ) : 0 ≤ cost (toR rootG) x := by
  rw [certificate8]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))


def axis8 (i : Eight) : Eight → ℝ := Pi.single i 1

theorem g_symmetric : (toR rootG).IsSymm := by
  apply Matrix.ext
  intro i j
  have he : rootG j i = rootG i j := by
    rw [is_even]
    simp [add_comm]
  exact congrArg (fun z : ℤ => (z : ℝ)) he

theorem g_axis (i : Eight) : toR rootG *ᵥ axis8 i = castVec (rootG.col i) := by
  rw [axis8,mulVec_single_one]
  rfl

theorem at_axis8 (i : Eight) : cost (toR rootG) (axis8 i) = 2 := by
  have hh : ∀ j, rootG j j = 2 := by decide +kernel
  rw [axis8,single_value]
  change ((rootG i i : ℤ) : ℝ) = _
  rw [hh]
  norm_num

theorem one_step8 (x : Eight → ℝ) (i : Eight) (t : ℝ) :
    cost (toR rootG) (x + t • axis8 i) =
       cost (toR rootG) x + 2*t*(castVec (rootG.col i) ⬝ᵥ x) + 2*t^2 := by
  rw [polarize,at_axis8,Matrix.dotProduct_mulVec (axis8 i),
    ← Matrix.mulVec_transpose,g_symmetric.eq,g_axis,dotProduct_comm x]
  ring

end
end TestCost
