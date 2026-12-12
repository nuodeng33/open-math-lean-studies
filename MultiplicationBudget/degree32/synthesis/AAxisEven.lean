import Mathlib.Tactic
import Mathlib.RingTheory.Norm.Basic

namespace MF25.AAxisEven

/-- The norm is invariant under every algebra automorphism. One nonzero
anti-invariant element suffices, even without assuming the automorphism
has order two. For a finite extension, finrank is the field degree. -/
theorem even_finrank {F L : Type*} [Field F] [Field L] [Algebra F L] [CharZero L]
    (σ : L ≃ₐ[F] L) (x : L) (hx : x ≠ 0) (hσ : σ x = -x) :
    Even (Module.finrank F L) := by
  rcases Nat.even_or_odd (Module.finrank F L) with he | ho
  · exact he
  have hn : Algebra.norm F x ≠ 0 := ((isUnit_iff_ne_zero.mpr hx).map (Algebra.norm F)).ne_zero
  have heq := Algebra.norm_eq_of_algEquiv σ x
  rw [hσ, show -x = algebraMap F L (-1) * x by simp, map_mul,
    Algebra.norm_algebraMap, ho.neg_one_pow] at heq
  have hneg : (-1 : F) = 1 := mul_right_cancel₀ hn (heq.trans (one_mul _).symm)
  have hbad := congrArg (algebraMap F L) hneg
  norm_num at hbad

/-- Eliminate the common parameter a. The two remaining coefficient rows
are (23,-24) and (63,-66), with determinant -6. -/
theorem quadratic_labels {K : Type*} [Field K] [CharZero K] (l s a P Q : K)
    (h₁ : 2*l^2 - 15*l*s + 9*s^2/2 - 4*a - P + 2*Q = 0)
    (h₂ : 24*l^2 + 12*l*s - 5*s^2 - 16*a + 19*P - 16*Q = 0)
    (h₃ : 88*l^2 - 28*l*s - s^2 - 68*a + 46*P - 32*Q = 0) :
    P = 40*l^2 + 116*l*s - 57*s^2 ∧
    Q = 39*l^2 + 685*l*s/6 - 667*s^2/12 := by
  constructor
  · linear_combination 11*(h₂ - 4*h₁) - 4*(h₃ - 17*h₁)
  · linear_combination (63*(h₂ - 4*h₁) - 23*(h₃ - 17*h₁))/6

#print axioms even_finrank
#print axioms quadratic_labels

end MF25.AAxisEven
