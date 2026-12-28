module

public import AQuadric.Registers

/-! A-QUADRIC-INFINITY. High coefficients and the entire principal quotient of the square. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

namespace Input

open Polynomial
variable {𝕜 : Type*} [Field 𝕜] (d : Input 𝕜) (x : Point 𝕜)

set_option maxHeartbeats 4000000 in
lemma quotient_high {i : ℕ} (h : 16 ≤ i) (k : i ≤ 24) :
    (d.registerF x^2).coeff i = (d.target*d.registerJ x).coeff i := by
  rw [sq]
  simp only [registerF,registerJ,mul_add,coeff_term,coeff_add,coeff_C_mul,coeff_X_pow]
  interval_cases i <;> norm_num [target,series_get,coeff_X_pow]
  all_goals first | unfold J0 | unfold J1 | unfold J2 | unfold J3 | unfold J4 | unfold J5 | unfold J6 | unfold J8
  all_goals ring

lemma quotient_short : (d.registerF x^2-d.target*d.registerJ x).natDegree < 16 := by
  suffices h : (d.registerF x^2-d.target*d.registerJ x).natDegree ≤ 15 from h.trans_lt (by decide)
  have ha : (d.registerF x^2).natDegree ≤ 24 := by
    rw [natDegree_pow];have := d.F_bound x;omega
  have hb : (d.target*d.registerJ x).natDegree ≤ 24 :=
    natDegree_mul_le.trans (Nat.add_le_add d.target_top.2.le (d.J_bound x))
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_sub,sub_eq_zero]
  by_cases h : i ≤ 24
  · exact d.quotient_high x hi h
  rw [coeff_eq_zero_of_natDegree_lt (ha.trans_lt (lt_of_not_ge h)),
    coeff_eq_zero_of_natDegree_lt (hb.trans_lt (lt_of_not_ge h))]

theorem principal :
    d.registerF x^2 /ₘ d.target = d.registerJ x ∧
    d.registerF x^2 %ₘ d.target = d.registerF x^2-d.target*d.registerJ x :=
  div_modByMonic_unique _ _ d.target_top.1
    ⟨sub_add_cancel ..,degree_lt_degree ((d.quotient_short x).trans_eq d.target_top.2.symm)⟩

end Input

end
end MultiplicationBudget.AQuadric
