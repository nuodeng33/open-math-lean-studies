import Mathlib.Tactic
namespace MF25.StrongLinearSlot
variable {K : Type*} [Field K] [CharZero K]

theorem no_common_angle (a b : K)
    (h9 : 12*a^2+36*a-3+20*b=0)
    (h7 : -36*a^2+36*a-15+20*b=0)
    (h6 : 4*a^3-7*a-4*b+1=0) : False := by
  have s : 4*a^2+1=0 := by
    linear_combination (1/12:K)*h9-(1/12:K)*h7
  have z : 4*a+1=0 := by linear_combination (5*a+3)*s-5*h6-h9
  have ha : a= -1/4 := by linear_combination (1/4:K)*z
  rw [ha] at s
  norm_num at s

theorem three_slots (a b : K)
    (h9 : 12*a^2+36*a-3+20*b=0)
    (h5 : 84*a^2-44*a+(48*a-8)*b+1=0)
    (h6 : 4*a^3-7*a-4*b+1=0) : False := by
  have h₁ : 20*a^3+12*a^2+a+2=0 := by linear_combination 5*h6+h9
  have h₂ : 144*a^3-12*a^2+112*a+1=0 := by
    linear_combination ((12*a-2):K)*h9-5*h5
  exact one_ne_zero (α := K) (by linear_combination ((367560*a^2 - 3018*a + 262933)/523880)*h₁+((-51050*a^2 - 34465*a - 1986)/523880)*h₂)

#print axioms three_slots

#print axioms no_common_angle
end MF25.StrongLinearSlot
