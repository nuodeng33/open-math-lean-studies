import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Norm.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Parity

namespace MF25.PrefixSign
variable {K : Type*} [Field K]

/-- The three -5 functionals in the A chart are read from only the
second, third and fifth reversed coefficients. -/
theorem lambda_octics (A B χ d f g k l : K)
    (hg : g = χ+A*f+B*d-2*A*B) :
    (2*χ+2*A*B-2*A*(f+l)-2*B*(d+k)+2*(d+k)*(f+l)
      -(g+d*l+f*k)+l*(2*A-d-k)+k*(2*B-f-l)) =
      χ-A*(f-B)-B*(d-A)+2*(d-A)*(f-B) := by rw [hg]; ring

theorem lambda_quartic_power (d f g k l : K) :
    4*g+12*d*f-12*d*(f+l)-12*f*(d+k)+12*(d+k)*(f+l)
      -3*(g+d*l+f*k)+l*(4*d-3*(d+k))+k*(4*f-3*(f+l))
      =g-2*d*l-2*f*k+6*k*l := by ring

/-- If a binary quadratic has an isotropic vector with nonzero second
coordinate, the determinant with the indicated sign is a square. -/
theorem conormal_square {a b c u v : K} (hv : v ≠ 0)
    (h : a*u^2+2*b*u*v+c*v^2=0) :
    ((a*u+b*v)/v)^2 = b^2-a*c := by
  field_simp
  linear_combination a*h

/-- The third square chart extends regularly across the sign wall. -/
theorem moving_quartic {R : Type*} [CommRing R] (e w t γ c h x : R)
    (hc : c = e^2+h+γ*x^3) :
    (t^2*e+w)^2-t^4*(c-h) = 2*t^2*e*w+w^2-t^4*γ*x^3 := by
  rw [hc]; ring

/-- In particular the tangent binary form cannot acquire an isotropic
direction over an odd-degree residue extension. -/
theorem nonsquare_odd {F : Type*} [Field F] [Algebra K F] [FiniteDimensional K F]
    {d : K} (hd : d ≠ 0) (hs : ∀ b : K, b^2 ≠ d)
    (odd : Odd (Module.finrank K F)) (z : F) : z^2 ≠ algebraMap K F d := by
  intro eqn
  obtain ⟨m,hm⟩ := odd
  have N := congrArg (Algebra.norm K) eqn
  rw [map_pow, Algebra.norm_algebraMap, hm, Nat.mul_comm 2 m,
    pow_succ d (m*2), pow_mul] at N
  apply hs (Algebra.norm K z / d^m)
  rw [div_pow, div_eq_iff (pow_ne_zero _ (pow_ne_zero m hd)), N]
  ring

/-- The three arithmetic specializations used for the conormal obstruction. -/
theorem mod101_discriminants (x : ZMod 101) :
    x^2 ≠ 15 ∧ x^2 ≠ 3 ∧ x^2 ≠ 59 := by
  revert x
  decide +kernel

#print axioms lambda_octics
#print axioms lambda_quartic_power
#print axioms conormal_square
#print axioms moving_quartic
#print axioms nonsquare_odd
#print axioms mod101_discriminants
end MF25.PrefixSign
