module

public import LogRank.LiftSchedule

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset Polynomial
open scoped Classical

def tagFactors {k : ℕ} (w : Fin k → ℝ) : Polynomial ℝ :=
  ∏ i, (1 - C ((w i)⁻¹) * X)

theorem tagFactors_degree {k : ℕ} (w : Fin k → ℝ) : (tagFactors w).natDegree ≤ k := by
  have h (i : Fin k) : (1 - C ((w i)⁻¹) * X).natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans_eq natDegree_X)
  exact (natDegree_prod_le _ _).trans ((sum_le_sum (fun i _ => h i)).trans_eq (by simp))

theorem tagFactors_eval {k : ℕ} (w : Fin k → ℝ) (x : ℝ) :
    (tagFactors w).eval x = ∏ i, (1 - (w i)⁻¹ * x) := by
  rw [tagFactors,Polynomial.eval_prod]
  simp only [eval_sub,eval_mul,eval_one,eval_C,eval_X]

theorem tagFactors_zero {k : ℕ} (w : Fin k → ℝ) : (tagFactors w).eval 0 = 1 := by
  simp [tagFactors_eval]

theorem tagFactors_root {k : ℕ} {w : Fin k → ℝ} (hw : ∀ i, w i ≠ 0) (i : Fin k) :
    (tagFactors w).eval (w i) = 0 := by
  rw [tagFactors_eval]
  exact prod_eq_zero (mem_univ i) (by rw [inv_mul_cancel₀ (hw i),sub_self])

theorem tag_detector {k : ℕ} {w : Fin (k+1) → ℝ} (hw_ne : ∀ i, w i ≠ 0) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ k+1 ∧ p.eval 0 = 0 ∧ ∀ i, p.eval (w i) = 1 := by
  refine ⟨1-tagFactors w,?_,?_,fun i => ?_⟩
  · exact (natDegree_sub_le _ _).trans (max_le (by simp) (tagFactors_degree _))
  · rw [eval_sub,eval_one,tagFactors_zero,sub_self]
  rw [eval_sub,eval_one,tagFactors_root hw_ne i,sub_zero]

end LogRank.NilTest
