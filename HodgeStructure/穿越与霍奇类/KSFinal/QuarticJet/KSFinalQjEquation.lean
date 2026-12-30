import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace KSFinal
noncomputable section
namespace QuarticJet
open Polynomial

variable {R : Type*} [CommRing R] {H : ℕ} {u b c d e : R}

/-- The family is a sum of two binary quartics, a mixed term
of order one, and a term of order H meeting the line. -/
def F (H : ℕ) (u x y z w : R) : R :=
  x * z ^ 3 + x ^ 3 * z + y * w ^ 3 + y ^ 3 * w + u * x * y * z * w + u ^ H * z ^ 2 * w ^ 2

theorem fixed_line (H : ℕ) (u y z : R) : F H u 0 y z 0 = 0 := by
  simp [F]

theorem central_line (H : ℕ) (u z w : R) :
    F H u 0 0 z w = u ^ H * z ^ 2 * w ^ 2 := by
  simp [F]

def restricted (H : ℕ) (u b c d e : R) : R[X] :=
  F H (C u) (C b + C c * X) (C d + C e * X) 1 X

def linePoly (H : ℕ) (u b c d e : R) : R[X] :=
  C (b + b ^ 3) +
  C (c + 3 * b ^ 2 * c + d ^ 3 + u * b * d) * X +
  C (3 * b * c ^ 2 + 3 * d ^ 2 * e + u * (b * e + c * d) + u ^ H) * X ^ 2 +
  C (c ^ 3 + d + 3 * d * e ^ 2 + u * c * e) * X ^ 3 +
  C (e + e ^ 3) * X ^ 4

theorem expand_line : restricted H u b c d e = linePoly H u b c d e := by
  simp only [restricted, linePoly, F, map_mul, map_add, map_pow, map_ofNat]
  ring

end QuarticJet
end
end KSFinal
