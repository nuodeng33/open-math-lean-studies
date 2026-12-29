module

public import RankCompetition.NR01.SkewBalance
public import RankCompetition.NR01.TransferPoles

/-!
Centering and coordinatewise complementarity for the two balanced families.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Real
open RankCompetition.NR01.Odd.Gon
open scoped Classical
namespace RankCompetition.NR01.Skew

variable {n r : ℕ}

lemma cosine_sine_sum (hn : 3 ≤ n) :
    (∑ i : Fin n, (root i).re) = 0 ∧ (∑ i : Fin n, (root i).im) = 0 := by
  have h := Transfer.Feedback.root_sum hn
  rw [← Complex.re_sum,← Complex.im_sum,h]
  exact ⟨Complex.zero_re,Complex.zero_im⟩

namespace Balanced
variable (p : Balanced n r)

theorem left (hn : 3 ≤ n) (i : Fin n) : p.Y i ⬝ᵥ p.m = 1 := by
  obtain ⟨ha,hb⟩ := cosine_sine_sum hn
  have e := congrArg (fun y => p.Y i ⬝ᵥ y) p.sumX
  have hv : (n : ℝ) ≠ 0 := by positivity
  simp only [dotProduct_sum,dotProduct_smul,smul_eq_mul,p.prod,sum_sub_distrib,form,
    sum_add_distrib,← mul_sum,ha,hb,mul_zero,add_zero,sub_zero,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at e
  exact mul_left_cancel₀ hv (by rw [mul_one];exact e.symm)

theorem right (hn : 3 ≤ n) (i : Fin n) : p.m ⬝ᵥ p.X i = 1 := by
  obtain ⟨ha,hb⟩ := cosine_sine_sum hn
  have e := congrArg (fun y => y ⬝ᵥ p.X i) p.sumY
  have hv : (n : ℝ) ≠ 0 := by positivity
  simp only [sum_dotProduct,smul_dotProduct,smul_eq_mul,p.prod,sum_sub_distrib,form,
    sum_add_distrib,← sum_mul,← mul_sum,ha,hb,mul_zero,zero_mul,add_zero,sub_zero,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at e
  exact mul_left_cancel₀ hv (by rw [mul_one];exact e.symm)

theorem diag (hn : 3 ≤ n) : p.m ⬝ᵥ p.m = 1 := by
  have e := congrArg (fun y => p.m ⬝ᵥ y) p.sumX
  have hv : (n : ℝ) ≠ 0 := by positivity
  simp only [dotProduct_sum,dotProduct_smul,smul_eq_mul,p.right hn,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at e
  exact mul_left_cancel₀ hv (by rw [mul_one];exact e.symm)

theorem centered (hn : 3 ≤ n) (i j : Fin n) :
    (p.Y i - p.m) ⬝ᵥ (p.X j - p.m) = - form (tan (theta n)) (root i) (root j) := by
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,p.left hn,p.right hn,p.diag hn,p.prod]
  ring

theorem separate (i : Fin n) (k : Fin r) : p.Y i k * p.X i k = 0 := by
  have h : p.Y i ⬝ᵥ p.X i = 0 := by rw [p.prod,form_unit,sub_self]
  exact (sum_eq_zero_iff_of_nonneg
    (fun l _ => mul_nonneg (p.y_nn i l) (p.x_nn i l))).mp h k (mem_univ _)

end Balanced

end RankCompetition.NR01.Skew
