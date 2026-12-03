import Mathlib.Tactic
namespace MF25.HalfSpecialShifts
variable {K : Type*} [Field K] [CharZero K]

/-- The three projected rows fix the ratio even if the original eighth-slot
budget has zero residue. -/
theorem first_ratio (Y p f t : K) (h6 : 4*p+3*t=0)
    (h3 : 2*Y*p-4*f-3*Y*t/2=0) : f=Y*p := by
  linear_combination (-1/4:K)*h3-(Y/8)*h6

theorem second_ratios (a b p U V t g : K) (hb : b≠0) (hp : p≠0)
    (opposite : b*U = -a*V)
    (angle : V= -12*b*p)
    (h5 : 2*b*t=V)
    (h6 : 4*a*t-2*U-(4*p+3*t)*g=0) :
    t= -6*p ∧ 7*g=24*a := by
  have ht : t= -6*p := by
    apply mul_right_cancel₀ hb
    linear_combination (1/2:K)*h5+(1/2:K)*angle
  have hU : U=12*a*p := by
    apply mul_right_cancel₀ hb
    linear_combination opposite-a*angle
  refine ⟨ht, ?_⟩
  rw [ht,hU] at h6
  apply mul_right_cancel₀ hp
  linear_combination (1/2:K)*h6

/-- The parity account uses the original integer value group. -/
theorem pole_parity (u p c s e : ℤ) (hc : 2*u=p+c) (he : e= -c-2*s) :
    e%2=p%2 := by omega

/-- The surviving fifth coefficient on the first special angle is nonzero. -/
theorem first_angle_fifth (y : K) (hy : y ≠ 0) :
    (-y)*(-4/3)-6*y ≠ 0 := by
  intro h
  apply hy
  linear_combination (-3/14:K)*h

theorem first_angle_even (d₄ d₈ d₀ s : ℤ)
    (h : 2*d₄=d₈+d₀) (h' : 2*d₈+d₀=4*s) : d₈%2=0 := by omega

#print axioms first_angle_fifth
#print axioms first_angle_even
#print axioms first_ratio
#print axioms second_ratios
#print axioms pole_parity
end MF25.HalfSpecialShifts
