import Mathlib.Tactic
namespace MF25.QuinticHalfDifference
variable {K : Type*} [Field K] [CharZero K]

theorem ordinary (h : K)
    (a : 40*h^2-458*h-375=0) (b : 4*h^2+280*h+75=0) : False := by
  have hh : h= -1125/3258 := by
    linear_combination (-1/3258:K)*a+(10/3258:K)*b
  rw [hh] at b
  norm_num at b

theorem exceptional (u v : K) (h7 : 2*v-19=0)
    (h6 : -3*u^2-9*u-4*v+5/4=0) : (u+3/2)^2= -10 := by
  linear_combination (-1/3:K)*h6-(2/3:K)*h7

#print axioms ordinary
#print axioms exceptional
end MF25.QuinticHalfDifference
