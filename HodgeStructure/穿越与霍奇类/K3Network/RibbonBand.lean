import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic.NoncommRing

namespace KSRibbon

open LaurentPolynomial AddMonoidAlgebra

variable {R : Type} [Ring R]

noncomputable def band (a b c : R) : R[T;T⁻¹] :=
   single (-1 : ℤ) a + single (0 : ℤ) b + single (1 : ℤ) c

structure Table (a b c : R) : Prop where
  left : a * a = 0
  first : a * b + b * a = a
  middle : a * c + b * b + c * a = b
  last : b * c + c * b = c
  right : c * c = 0

theorem expand (a b c : R) :
    band a b c * band a b c =
    single (-2 : ℤ) (a*a) + single (-1 : ℤ) (a*b+b*a) +
    single (0 : ℤ) (a*c+b*b+c*a) + single (1 : ℤ) (b*c+c*b) +
    single (2 : ℤ) (c*c) := by
  simp only [band, add_mul, mul_add, single_mul_single, single_add]
  norm_num
  abel

theorem valid (a b c : R) (h : Table a b c) : band a b c * band a b c = band a b c := by
  rw [expand, h.left, h.first, h.middle, h.last, h.right]
  simp [band]

theorem of_valid (a b c : R) (h : band a b c * band a b c = band a b c) :
    Table a b c := by
  rw [expand] at h
  have he (n : ℤ) := congrArg (fun q : R[T;T⁻¹] => q.coeff n) h
  simp only [band, coeff_add, coeff_single, add_apply, Finsupp.single_apply] at he
  constructor
  · simpa using he (-2)
  · simpa using he (-1)
  · simpa using he 0
  · simpa using he 1
  · simpa using he 2

end KSRibbon