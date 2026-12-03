import Mathlib.Tactic

namespace MF25.EvenDivisorHead


/-- Two quotient divisions simultaneously at all constant translates. -/
theorem translate_divisor {R : Type*} [CommRing R] (d h j k t : R) :
    d^2*h+d*j+k=(d+t)*(d*h+j-t*h)+(k-t*j+t^2*h) := by ring

/-- The coefficient functional that removes the squared constant shift
when the quartic quotient has equal leading and cubic coefficients. -/
theorem affine_remainder {R : Type*} [CommRing R] (k₃ k₄ j₃ j₄ h t : R) :
    (k₃-t*j₃+t^2*h)-(k₄-t*j₄+t^2*h)=(k₃-k₄)-t*(j₃-j₄) := by ring

/-- After the even y^3 row and the odd y^2 row have been imposed, the
next odd row has a universal pivot in the quartic coefficient. -/
theorem odd_pivot {K : Type*} [Field K] [CharZero K] (e : K) :
    let b := 1+e/4
    let c := (5*b-e)/2
    let p₄ := (e-b)/2
    let p₃ := -b/2
    (-2*c-3*b+p₃+3*p₄ = -10) := by
  dsimp
  ring

/-- The primitive operator on y^3 and y^4 recovers the linear coefficient
of the quartic without any choice of ordered factors. -/
theorem even_pivot {K : Type*} [Field K] [CharZero K] (a b s g : K)
    (eqn : (1/8-a-b) - (3/4-a-s) + s/2-g-b = (3/4-a-s)-a) :
    g=2*(a-b)+5*s/2-11/8 := by linear_combination -eqn

theorem nonzero_constant_column {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a e : K) : 11520*a^2+240*a*e-4800*a+5*e^2-182*e+2216 ≠ 0 := by
  have id : 20*(11520*a^2+240*a*e-4800*a+5*e^2-182*e+2216) =
      25*(96*a+e-20)^2+3*(5*e-88)^2+11088 := by ring
  intro hz
  rw [hz, mul_zero] at id
  nlinarith [sq_nonneg (96*a+e-20), sq_nonneg (5*e-88)]

#print axioms nonzero_constant_column
#print axioms translate_divisor
#print axioms affine_remainder
#print axioms odd_pivot
#print axioms even_pivot
end MF25.EvenDivisorHead
