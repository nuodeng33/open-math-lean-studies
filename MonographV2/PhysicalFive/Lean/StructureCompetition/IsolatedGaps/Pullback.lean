module

public import StructureCompetition.IsolatedGaps.Exception
public import StructureCompetition.PencilSelection.PairTranslation

/-! Ordinary affine pullback in ascending coefficients, with exact leading and next rows. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

variable {Y : ℝ[X]} {n : ℕ} {a b : ℝ}

lemma affine_degree (ha : a ≠ 0) (b : ℝ) : (affine a b).natDegree = 1 := by
  have h : (C b : ℝ[X]).natDegree < (C a * X).natDegree := by
    rw [natDegree_C,natDegree_C_mul ha,natDegree_X]
    decide
  rw [affine,natDegree_add_eq_left_of_natDegree_lt h,natDegree_C_mul ha,natDegree_X]

lemma comp_degree (Y : ℝ[X]) (ha : a ≠ 0) (b : ℝ) :
    (Y.comp (affine a b)).natDegree = Y.natDegree := by
  rw [natDegree_comp,affine_degree ha,mul_one]

lemma compose_affine (a b c d : ℝ) :
    (affine a b).comp (affine c d) = affine (a*c) (a*d+b) := by
  rw [affine,affine,affine,add_comp,C_mul_comp,X_comp,C_comp,map_add,map_mul,map_mul]
  ring

lemma affine_id : affine 1 0 = X := by simp [affine]

lemma scale_coeff (Y : ℝ[X]) (a : ℝ) (j : ℕ) :
    (Y.comp (C a * X)).coeff j = a^j * Y.coeff j := by
  induction Y using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,coeff_add,hp,hq,coeff_add,mul_add]
  | monomial i c =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,mul_pow,← map_pow,
      coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_X_pow]
    split
    next h => subst j;ring
    ring

lemma affine_coeff (Y : ℝ[X]) (a b : ℝ) (j : ℕ) :
    (Y.comp (affine a b)).coeff j = a^j * (taylor b Y).coeff j := by
  rw [← scale_coeff,taylor_apply,comp_assoc,add_comp,X_comp,C_comp,affine]

lemma translate_top (h : Y.natDegree ≤ n) (b : ℝ) :
    (taylor b Y).coeff n = Y.coeff n := by
  rw [translated_row h]
  simp

lemma translate_next (h : Y.natDegree ≤ n) (hn : 0 < n) (b : ℝ) :
    (taylor b Y).coeff (n-1) = Y.coeff (n-1)+(n:ℝ)*Y.coeff n*b := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.succ_sub_one,translated_row h,show n.succ-n = 1 by omega]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.choose_self,
      Nat.cast_one,one_mul,pow_zero,mul_one,Nat.add_comm 1 n,Nat.choose_succ_self_right,pow_one]

lemma top_affine (h : Y.natDegree ≤ n) (a b : ℝ) :
    (Y.comp (affine a b)).coeff n = a^n*Y.coeff n := by
  rw [affine_coeff,translate_top h]

lemma next_affine (h : Y.natDegree ≤ n) (hn : 0 < n) (a b : ℝ) :
    (Y.comp (affine a b)).coeff (n-1) =
      a^(n-1)*(Y.coeff (n-1)+(n:ℝ)*Y.coeff n*b) := by
  rw [affine_coeff,translate_next h hn]

end

end StructureCompetition.IsolatedGaps
