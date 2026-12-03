import Mathlib.Tactic
namespace MF25.TiltedFiniteSmallQ
variable {F : Type*} [Field F] [CharZero F]

/-- Substitution T6=T5=sigma=0 into the exact W_{-1} equation. -/
theorem zero_gaps (h n s w : F) (hs : 2*n+3*h*s=0)
    (hw : 8*w-4*n*s-3*h*s^2=0) : 6*h*w+n^2=0 := by
  linear_combination (3*h/4)*hw + ((2*n+3*h*s)/4)*hs

omit [CharZero F] in
/-- On the parallel low-shift ray, the terms involving the quartic slot
cancel upon subtracting a multiple of the sixth row from the fifth. -/
theorem parallel_low (A B s chi ν : F) (hB : B = -ν*A) :
    (chi-A*B+ν*s)-ν*(s-A^2+ν*B)=chi+2*ν*A^2+ν^3*A := by
  rw [hB]
  ring

omit [CharZero F] in
/-- Under the proportionality condition on the pure quartic row, the
zero sigma equation supplies a genuine head restriction. -/
theorem quartic_constraint (a b k l x : F)
    (eqn : 2*k*l-x=(a-k)*(2*l-b)+(b-l)*(2*k-a)) :
    x-a*l-b*k+2*k*l=2*(2*k-a)*(2*l-b) := by
  linear_combination -eqn

theorem two_unit_orders (p : ℤ) : Even (3*p+p) := ⟨2*p,by ring⟩
#print axioms zero_gaps
#print axioms parallel_low
#print axioms quartic_constraint
#print axioms two_unit_orders
end MF25.TiltedFiniteSmallQ
