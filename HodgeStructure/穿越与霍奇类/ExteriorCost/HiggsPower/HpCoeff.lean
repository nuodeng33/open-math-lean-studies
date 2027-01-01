import HpQuartic

namespace HiggsPower

variable {K : Type*} [Field K] [CharZero K]

def linForm (s i u : K) := u^2-2*i*s*u+4
def prime (i a : K) := a^3+3*a+2*i

omit [CharZero K] in
theorem primeShift (i u : K) (h : i^2 = -1) :
    prime i (u+i) = u^3+3*i*u^2+4*i := by
  unfold prime
  linear_combination (3*u+i)*h

omit [CharZero K] in
theorem center (s i V u : K) (h : V^2 = 4*s) (hi : i^2 = -1) (hv : V ≠ 0) :
    2*i/V*u^2+V*u+8*i/V = (2*i/V)*linForm s i u := by
  unfold linForm
  field_simp
  linear_combination u*h + 4*s*u*hi

theorem differential (i a d b e t : K) :
    4*news i (a+t*b) (d+t*e) =
    4*news i a d + (4*prime i a*b-2*d*e)*t +
     t^2*(6*a^2*b^2+6*b^2-e^2+4*a*t*b^3+t^2*b^4) := by
  unfold news prime
  ring

end HiggsPower
