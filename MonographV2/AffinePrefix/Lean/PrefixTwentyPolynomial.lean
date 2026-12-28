import PrefixTwentyNumerator
noncomputable section
open Polynomial
namespace MF25.PrefixTwenty
namespace Arm
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
def arm (z y l b c : ℝ) : P :=
  X^6+C z*X^5+C y*X^4+C l*X^3+C b*X^2+C c*X
def corr (e f : ℝ) : P := C (1/2 : ℝ)*X^2+C e*X+C f

theorem arm_cap (z y l b c : ℝ) : (arm z y l b c).natDegree≤6 := by
  unfold arm
  compute_degree!
theorem corr_cap (e f : ℝ) : (corr e f).natDegree≤2 := by
  unfold corr
  compute_degree!
theorem cross (W : P) (e f : ℝ) (i : ℕ) (hi : 2 ≤ i) :
    (W*corr e f).coeff i = (1/2)*W.coeff (i-2)+e*W.coeff (i-1)+f*W.coeff i := by
  have h : W*corr e f = (C (1/2 : ℝ)*W)*X^2+(C e*W)*X^1+C f*W := by unfold corr; ring
  rw [h]
  simp only [coeff_add,coeff_mul_X_pow',ite_eq_left hi,ite_eq_left (show 1 ≤ i by omega), coeff_C_mul]
theorem sq3 (z y l b c : ℝ) : ((arm z y l b c)^2).coeff 3 = 2*c*b := by
  rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,arm,coeff_X_pow,coeff_X] <;> ring
theorem sq4 (z y l b c : ℝ) : ((arm z y l b c)^2).coeff 4 = 2*c*l + 1*b*b := by
  rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,arm,coeff_X_pow,coeff_X] <;> ring
theorem sq5 (z y l b c : ℝ) : ((arm z y l b c)^2).coeff 5 = 2*c*y + 2*b*l := by
  rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,arm,coeff_X_pow,coeff_X] <;> ring
theorem sq6 (z y l b c : ℝ) : ((arm z y l b c)^2).coeff 6 = 2*c*z + 2*b*y + 1*l*l := by
  rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,arm,coeff_X_pow,coeff_X] <;> ring
theorem sq7 (z y l b c : ℝ) : ((arm z y l b c)^2).coeff 7 = 2*c*1 + 2*b*z + 2*l*y := by
  rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,arm,coeff_X_pow,coeff_X] <;> ring
theorem sq8 (z y l b c : ℝ) : ((arm z y l b c)^2).coeff 8 = 2*b*1 + 2*l*z + 1*y*y := by
  rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,arm,coeff_X_pow,coeff_X] <;> ring
theorem sq9 (z y l b c : ℝ) : ((arm z y l b c)^2).coeff 9 = 2*l*1 + 2*y*z := by
  rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,arm,coeff_X_pow,coeff_X] <;> ring
theorem sq10 (z y l b c : ℝ) : ((arm z y l b c)^2).coeff 10 = 2*y*1 + 1*z*z := by
  rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,arm,coeff_X_pow,coeff_X] <;> ring
theorem sq11 (z y l b c : ℝ) : ((arm z y l b c)^2).coeff 11 = 2*z*1 := by
  rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,arm,coeff_X_pow,coeff_X] <;> ring
theorem sq12 (z y l b c : ℝ) : ((arm z y l b c)^2).coeff 12 = 1*1*1 := by
  rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,arm,coeff_X_pow,coeff_X] <;> ring
theorem dc3 (e f : ℝ) : ((corr e f)^2).coeff 3 = e := by
  rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,corr,coeff_X_pow,coeff_X,coeff_C] <;> ring
theorem dc4 (e f : ℝ) : ((corr e f)^2).coeff 4 = 1/4 := by
  rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,corr,coeff_X_pow,coeff_X,coeff_C] <;> ring
theorem dc5 (e f : ℝ) : ((corr e f)^2).coeff 5 = 0 := by
  exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow]; have := corr_cap e f; omega)
theorem dc6 (e f : ℝ) : ((corr e f)^2).coeff 6 = 0 := by
  exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow]; have := corr_cap e f; omega)
theorem dc7 (e f : ℝ) : ((corr e f)^2).coeff 7 = 0 := by
  exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow]; have := corr_cap e f; omega)
theorem dc8 (e f : ℝ) : ((corr e f)^2).coeff 8 = 0 := by
  exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow]; have := corr_cap e f; omega)
theorem dc9 (e f : ℝ) : ((corr e f)^2).coeff 9 = 0 := by
  exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow]; have := corr_cap e f; omega)
theorem dc10 (e f : ℝ) : ((corr e f)^2).coeff 10 = 0 := by
  exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow]; have := corr_cap e f; omega)
theorem dc11 (e f : ℝ) : ((corr e f)^2).coeff 11 = 0 := by
  exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow]; have := corr_cap e f; omega)
theorem dc12 (e f : ℝ) : ((corr e f)^2).coeff 12 = 0 := by
  exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow]; have := corr_cap e f; omega)
end Arm
end MF25.PrefixTwenty
