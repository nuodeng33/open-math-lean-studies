import Mathlib.Tactic

namespace MF25.CConstantProjection

variable {K : Type*} [Field K] [CharZero K]

theorem coefficient_identity (A B k l χ : K) :
    let h := χ - A*l - B*k + 2*k*l
    let u := 2*k - A
    let v := 2*l - B
    let y30 := 3*A + 2*k
    let y29 := 3*B + 2*l
    let y27 := 3*χ + 4*A*(B+l) + 4*B*(A+k) - 4*A*B + 2*(A+k)*(B+l)
    y30*y29/4 - 4*(y27/2 - y30*y29/4)/3 = 5*u*v/4 - 2*h := by
  dsimp
  ring

theorem centered_identity (A B k l χ : K) :
    let h := χ - A*l - B*k + 2*k*l
    let u := 2*k - A
    let v := 2*l - B
    h - u*v/2 = χ - A*B/2 := by
  dsimp
  ring

omit [CharZero K] in
theorem eliminate_m (m u v j n h : K) (hm : m ≠ 0)
    (hu : m^2*u + 2*m*j = 0) (hv : m^2*v + 2*m*n = 0)
    (he : -h*m^2 + 2*j*n = 0) : 2*h = u*v := by
  apply mul_left_cancel₀ (pow_ne_zero 4 hm)
  linear_combination -2*m^2*he - m^2*v*hu + 2*m*j*hv

theorem scaled_projection {R : Type*} [CommRing R] (lam x y u v g h p : R)
    (hx : lam*x = -u) (hy : lam*y = -v) (hg : lam*g = h)
    (hp : p = g + u*y + v*x) : lam*p = h - 2*u*v := by
  linear_combination lam*hp + hg + u*hy + v*hx

#print axioms coefficient_identity
#print axioms centered_identity
#print axioms eliminate_m
#print axioms scaled_projection

end MF25.CConstantProjection
