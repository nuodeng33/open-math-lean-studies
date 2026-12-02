import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Scalar identities in the common B/C tail and the C square projection. -/
namespace MF25.CommonTail

variable {K : Type*} [Field K]

/-- Recover the quartic coefficient of the B correction from three quotient rows. -/
theorem recover_quartic (A B χ k l s₄ s₂ s₁ : K)
    (h : χ-A*l-B*k+2*k*l ≠ 0) :
    (l*((k-A)*s₄+s₂)+k*((l-B)*s₄+s₁)-(-χ*s₄+l*s₂+k*s₁)) /
        (χ-A*l-B*k+2*k*l) = s₄ := by
  apply (div_eq_iff h).2
  ring

/-- Input (s₄,s₂,s₁)=(1,k,l) gives the coefficient of the quadratic term. -/
theorem quadratic_column (A B χ k l : K) :
    ((k-A)*1+k, (l-B)*1+l, -χ*1+l*k+k*l) =
      (2*k-A,2*l-B,2*k*l-χ) := by
  apply Prod.ext
  · dsimp; ring
  · apply Prod.ext <;> dsimp <;> ring

theorem quadratic_leading (A B k l t₆ t₅ t₃ Z : K) (hz : Z ≠ 0) :
    l/Z*t₆+k/Z*t₅+1/Z*(t₃-A*t₅-B*t₆) =
      (t₃+(k-A)*t₅+(l-B)*t₆)/Z := by
  field_simp
  ring

/-- For a tail with S constant the two orientations coincide after a readout
change. This scalar identity holds as well in a polynomial ring. -/
theorem common_readout {R : Type*} [CommRing R] (c m u e s w : R) :
    c*(m^2-(u+e)^2)+s*(m+u+e)+(w+c*e^2-s*(u+e)) =
      c*(m^2-u^2)+s*m-2*e*c*u+w := by ring

/-- The square projection at a=0 satisfies a univariate equation in b². -/
theorem boundary_square (A B χ b c d : K) :
    (A*B-2*χ)*(b^2)^2 +
      (B*(2*b*c-A*b^2)+A*(2*b*d-B*b^2)-2*(2*c*d-χ*b^2))*b^2 +
      (2*b*c-A*b^2)*(2*b*d-B*b^2) = 0 := by ring

/-- Denominator-cleared exceptional chart for both equal-factor gates.
The first term on the right is an available lower readout when e=x or x². -/
theorem exceptional_chart {R : Type*} [CommRing R] (t e w : R) :
    (t^2*e+w)^2 = t^4*e^2 + t^2*(2*e*w) + w^2 := by ring

/-- The rational C-octic permits a real and a conjugate square in the
same quotient. This is an identity over every commutative ring. -/
theorem mixed_example {R : Type*} [CommRing R] (x : R) :
    (3*x^4-5*x^2-15*x)^2 + (4*x^4+10*x^2+5*x)^2 =
      25*(x^8+2*x^6-2*x^5+3*x^4+10*x^3+x^2-2*x+1)
        +50*x^4+225*x^2+50*x-25 := by ring

#print axioms recover_quartic
#print axioms quadratic_column
#print axioms quadratic_leading
#print axioms common_readout
#print axioms boundary_square
#print axioms exceptional_chart
#print axioms mixed_example

end MF25.CommonTail
