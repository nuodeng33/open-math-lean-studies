import Mathlib.Tactic

namespace MF25.BinaryWeight64
variable {K : Type*} [Field K] [CharP K 2]

theorem terminal (a x c q t g l : K) (hx : x^2+1=0) (ht : t=a)
    (hc : c+a*(x^3*q+x*q+1)=0) (hg : g=q*(c+a)+(t+a)*l) (unit : g ≠ 0) : False := by
  have two : (2:K)=0 := CharP.cast_eq_zero K 2
  have x1 : x=1 := by
    have h : (x-1)^2=0 := by linear_combination hx-x*two
    exact sub_eq_zero.mp (pow_eq_zero h)
  rw [x1] at hc
  apply unit
  rw [hg,ht]
  have csum : c+a=0 := by linear_combination hc-(a*q)*two
  rw [csum]
  linear_combination (a*l)*two

end MF25.BinaryWeight64
#print axioms MF25.BinaryWeight64.terminal
