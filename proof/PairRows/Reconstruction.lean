module

public import PairRows.Matrix

/-! The observation ignores only degree fifteen among the first seventeen coefficients. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

lemma emit_missing (p : Base) (v : Full) : (emit p v).coeff 15 = 0 := by
  rw [emit,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_C_mul,col_missing,mul_zero]

lemma emit_cap (p : Base) (v : Full) : (emit p v).natDegree ≤ 16 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [emit,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  have lo : (col p i).natDegree < j := by
    rw [(col_top p i).2,exponent];split <;> omega
  rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt lo,mul_zero]

lemma read_entry {A B : ℝ[X]} (h : observe A = observe B)
    {j : ℕ} (hj : j ≤ 16) (hne : j ≠ 15) : A.coeff j = B.coeff j := by
  by_cases ht : j = 16
  · subst j; exact congrFun h 15
  have hk : j < 15 := by omega
  have he := congrFun h ⟨j,by omega⟩
  simpa only [observe,exponent,ite_eq_right hne] using he

theorem emit_read (p : Base) {Y : ℝ[X]} (hy : Y.natDegree ≤ 16) (hs : Y.coeff 15 = 0) :
    emit p (readAll p Y) = Y := by
  ext j
  by_cases hj : j ≤ 16
  · by_cases hn : j = 15
    · rw [hn,hs,emit_missing]
    exact read_entry (view_read p Y) hj hn
  rw [coeff_eq_zero_of_natDegree_lt ((emit_cap p _).trans_lt (lt_of_not_ge hj)),
    coeff_eq_zero_of_natDegree_lt (hy.trans_lt (lt_of_not_ge hj))]

end
end MultiplicationBudget.ABCCommon
