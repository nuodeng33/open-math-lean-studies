module

public import AQuadric.Principal

/-! A-QUADRIC-INFINITY. Both low correction coordinates use the true remainder of the square. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

namespace Input

open Polynomial
variable {𝕜 : Type*} [Field 𝕜] (d : Input 𝕜) (x : Point 𝕜)

def chooseQ (j : ℕ) (c : 𝕜) :=
  c*x.g + d.κ^3*(d.S (12+j)-4*c)/8 -
    ((d.registerF x^2 %ₘ d.target).coeff (12+j)+d.κ*d.R (12+j))/2

lemma chosen_two : d.chooseQ x 2 d.a = d.Q2 x := by
  rw [chooseQ,(d.principal x).2,sq]
  simp only [registerF,registerJ,mul_add,coeff_term,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num [target,series_get,coeff_X_pow,Q2]
  ring

lemma chosen_one : d.chooseQ x 1 d.b = d.Q1 x := by
  rw [chooseQ,(d.principal x).2,sq]
  simp only [registerF,registerJ,mul_add,coeff_term,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num [target,series_get,coeff_X_pow,Q1]
  ring

theorem registerQ_eq :
    d.registerQ x = C x.g * X^4 + C (d.chooseQ x 2 d.a)*X^2 + C (d.chooseQ x 1 d.b)*X := by
  rw [chosen_one,chosen_two,registerQ,pow_one]

end Input

end
end MultiplicationBudget.AQuadric
