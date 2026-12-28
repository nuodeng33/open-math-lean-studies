module

public import LogRank.TagPoly

/-! Record the scaled univariate polynomial at one letter of the dictionary. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset Polynomial Jet
open scoped Classical

variable {Z : Type} {d k : ℕ}

def mark (d : ℕ) (j : Z) (R : Polynomial ℝ) (u : ℝ) : Key Z d → ℝ :=
  ∑ i : Fin (d+1), (R.coeff i.val * u^i.val) •
    Pi.single (⟨List.replicate i.val j, by
      rw [List.length_replicate]
      exact Nat.le_of_lt_succ i.isLt⟩ : Key Z d) (1 : ℝ)

theorem mark_cont (d : ℕ) (j : Z) (R : Polynomial ℝ) : Continuous (mark d j R) := by
  unfold mark
  apply continuous_finsetSum
  intro i _
  exact (continuous_const.mul (continuous_id.pow i.val)).smul continuous_const

theorem mark_zero {R : Polynomial ℝ} (h0 : R.eval 0 = 0) (d : ℕ) (j : Z) :
    mark d j R 0 = 0 := by
  unfold mark
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : i.val = 0
  · have hz : R.coeff i.val = 0 := by rw [hi,coeff_zero_eq_eval_zero,h0]
    rw [hz,zero_mul,zero_smul]
  rw [zero_pow hi,mul_zero,zero_smul]

theorem mark_degree {R : Polynomial ℝ} (h : R.natDegree ≤ k)
    (d : ℕ) (j : Z) (u : ℝ) : DegreeLE (mark d j R u) k := by
  intro a ha
  rw [mark,Finset.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  rw [Pi.smul_apply]
  by_cases hi : k < i.val
  · rw [coeff_eq_zero_of_natDegree_lt (h.trans_lt hi),zero_mul,zero_smul]
  rw [Pi.single_eq_of_ne ?_,smul_zero]
  intro he
  rw [he,List.length_replicate] at ha
  exact hi ha

theorem mark_eval [Fintype Z] {R : Polynomial ℝ} (h : R.natDegree ≤ d)
    (j : Z) (u : ℝ) (x : Z → ℝ) : Jet.eval x ⬝ᵥ mark d j R u = R.eval (u*x j) := by
  rw [mark,dotProduct_sum,eval_eq_sum_range' (Nat.lt_succ_of_le h),← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [dotProduct_smul,dotProduct_single,mul_one,smul_eq_mul,Jet.eval,List.map_replicate,
    List.prod_replicate,mul_pow,mul_assoc]

end LogRank.NilTest
