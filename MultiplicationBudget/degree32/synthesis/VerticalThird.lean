import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace MF25.VerticalThird
variable {K : Type*} [Field K] [CharP K 2]

theorem square_derivative (D : K →+ K) (leib : ∀ u v, D (u*v)=u*D v+v*D u)
    (x : K) : D (x^2)=0 := by
  rw [pow_two,leib]
  simp only [←two_mul, CharTwo.two_eq_zero (R := K), zero_mul]

/-- The tied initial equations force an A9-linear relation between squares. -/
theorem tie_obstruction (D : K →+ K) (leib : ∀ u v, D (u*v)=u*D v+v*D u)
    (A₉ A₅ A₃ s t M N δ q : K) (hq : q ≠ 0)
    (d₉ : D A₉=1) (d₅ : D A₅=0) (d₃ : D A₃=0) :
    (A₅*M^2+A₃*N^2)*δ^2 ≠ (A₉+A₅*s^2+A₃*t^2)*q^2 := by
  intro he
  have hd := congrArg D he
  simp only [map_add, leib, square_derivative D leib, d₉, d₅, d₃,
    mul_one, add_zero, mul_comm _ (0 : K), zero_mul, zero_add] at hd
  exact (pow_ne_zero 2 hq) hd.symm

/-- Cancellation that leaves the third direction independent of the line slope. -/
theorem third_direction (x w U γ c : K) :
    w+x^4+x^2*(U+x^2+x*γ)+γ*x^3+c = w+x^2*U+c := by
  linear_combination (x^4+γ*x^3)*(CharTwo.two_eq_zero (R := K))

#print axioms tie_obstruction
#print axioms third_direction
end MF25.VerticalThird
