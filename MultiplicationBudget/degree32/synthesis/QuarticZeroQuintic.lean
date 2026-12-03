import Mathlib.Tactic

namespace MF25.QuarticZeroQuintic

variable {K : Type*} [Field K] [CharZero K]

theorem strong_shifts (t f : K) (ht : t ≠ 0) (h₃ : f=t) (h₅ : 9*f=2*t) : False := by
  apply ht
  linear_combination (1/7:K)*h₅ - (9/7:K)*h₃

theorem disjoint_angles (x : K)
    (h₃ : (6*x-1)*(144*x^3-120*x^2+46*x-9)=0)
    (h₁₁ : (3*x-1)^2*(160*x^5-320*x^4+210*x^3-81*x^2+24*x-4)=0) : False := by
  have bad : (1090812363125 : K) = 0 := by
    linear_combination
      (841598026712640*x^6-1833434636350560*x^5+1408214979784900*x^4-
       627096520767704*x^3+202995075649944*x^2-44098308734508*x+3720910414557)*h₃ +
      (-504958816027584*x^3+258462755097696*x^2-95051810912904*x+8099345341972)*h₁₁
  norm_num at bad

#print axioms strong_shifts
#print axioms disjoint_angles
end MF25.QuarticZeroQuintic
