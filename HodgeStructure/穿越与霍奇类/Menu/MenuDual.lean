import MenuAxes

open Matrix Module MeasureTheory Set Finset
namespace TestCost
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open TiltChoice

def dual (i : Eight) := rootU *ᵥ halfZ.col i

theorem returns (v : Eight → ℤ) : rootG *ᵥ (rootU *ᵥ v) = v := by
  rw [mulVec_mulVec,unimodular,one_mulVec]

theorem real_norm8 (y : Eight → ℤ) :
    cost (toR rootG) (castVec y) = (norm8 y : ℝ) := by
  rw [cost,← move_vec,norm8]
  simp [dotProduct,castVec]

set_option maxHeartbeats 1700000 in
theorem unit_dual (i : Eight) : norm8 (dual i) = 2 := by
  rw [norm8,dual,returns]
  simp only [dotProduct,Matrix.mulVec,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero]
  fin_cases i <;> decide +kernel

theorem dual_swap (z : Eight → ℤ) (i : Eight) :
    castVec z ⬝ᵥ castVec (dual i) =
      castVec (halfZ.col i) ⬝ᵥ castVec (rootU *ᵥ z) := by
  have he : rootUᵀ = rootU := by
    ext a b
    fin_cases a <;> fin_cases b <;> decide +kernel
  unfold dual
  rw [move_vec,move_vec,dotProduct_mulVec,← mulVec_transpose,← toR_transpose,he,
    dotProduct_comm]

theorem all_tests {z : Eight → ℤ} (hz : z ≠ 0) :
    4 ≤ ∑ i, (castVec z ⬝ᵥ castVec (dual i))^2 := by
  simp_rw [dual_swap]
  rw [full_sum,real_norm8]
  have he : (2:ℝ) ≤ norm8 (rootU *ᵥ z) := by exact_mod_cast lower8 hz
  linarith

end
end TestCost
