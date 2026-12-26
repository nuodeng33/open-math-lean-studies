module

public import ABCCommon.Quotient

/-! PAIR-CHARTS (1) uses an actual three- and four-product space whenever the residue is nonzero. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

variable (p : Base)

def octTail : ℝ[X] :=
  C (2*p 0+p 2)*X^6+C (2*p 1+p 3)*X^5+C (p 0*(p 0+p 2))*X^4+
    C (p 0*(p 1+p 3)+p 1*(p 0+p 2)+p 4)*X^3+C (p 1*(p 1+p 3))*X^2

theorem H_expansion : H p = X^8+octTail p := by
  simp only [H,Lp,L,quart,octTail,map_add,map_mul,map_ofNat]
  ring

lemma octTail_cap : (octTail p).natDegree ≤ 6 := by
  unfold octTail;compute_degree!

theorem H_monic : (H p).Monic := by
  rw [H_expansion]
  exact monic_X_pow_add (degree_le_natDegree.trans_lt
    (by exact_mod_cast ((octTail_cap p).trans_lt (by decide : 6 < 8))))

theorem H_degree : (H p).natDegree = 8 := by
  rw [H_expansion,natDegree_add_eq_left_of_natDegree_lt
    (by rw [natDegree_X_pow];exact (octTail_cap p).trans_lt (by decide)),natDegree_X_pow]

theorem H_seventh : (H p).coeff 7 = 0 := by
  rw [H_expansion,coeff_add,coeff_eq_zero_of_natDegree_lt
    ((octTail_cap p).trans_lt (by decide : 6 < 7))]
  norm_num [coeff_X_pow]

theorem H_residue : residue (H p) (p 0) (p 1) = p 4 := by
  simp only [residue,H_expansion,octTail,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num
  ring

theorem omega_cap : (Ω p).natDegree ≤ 6 := by
  unfold Ω L quart; compute_degree!

theorem U_grow : Grow 3 (U p) :=
  three (H_monic p) (H_degree p) (H_seventh p)

theorem V_grow (h : p 4 ≠ 0) : Grow 4 (V p) :=
  fourth (H_monic p) (H_degree p) (H_seventh p) (by rwa [H_residue])
    ((omega_cap p).trans (by decide))
    (coeff_eq_zero_of_natDegree_lt ((omega_cap p).trans_lt (by decide)))

end
end MultiplicationBudget.ABCCommon
