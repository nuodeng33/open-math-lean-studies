import ConicValue
import Mathlib.Algebra.MvPolynomial.Rename

namespace Conic
open MvPolynomial
noncomputable section
variable {I : Type*} {R : Type*} [CommRing R]

abbrev More (I : Type*) := Option (Option I)
def rest (i : I) : More I := some (some i)
def plane (Q : MvPolynomial I R) : MvPolynomial (More I) R :=
  X none * X (some none) + rename rest Q

def point (Q : MvPolynomial I R) (a b : R) : More I → MvPolynomial I R
  | none => C a
  | some none => C b - Q
  | some (some i) => X i

def put (Q : MvPolynomial I R) (a b : R) :
    MvPolynomial (More I) R →+* MvPolynomial I R :=
  eval₂Hom C (point Q a b)

theorem put_rest (Q P : MvPolynomial I R) (a b : R) :
    put Q a b (rename rest P) = P := by
  change (rename rest P).eval₂ C (point Q a b) = P
  rw [eval₂_rename]
  exact eval₂_eta _

theorem at_chart (Q : MvPolynomial I R) (b : R) :
    put Q 1 b (plane Q) = C b := by
  rw [plane, map_add, map_mul, put_rest]
  simp [put, point]

theorem on_chart (Q : MvPolynomial I R) :
    put Q 1 0 (plane Q) = 0 := by rw [at_chart,map_zero]

theorem plane_ne [Nontrivial R] (Q : MvPolynomial I R) :
    plane Q ≠ 0 := by
  intro h
  have e := at_chart Q 1
  rw [h,map_zero,map_one] at e
  exact zero_ne_one e

theorem reduce_plane (p : ℕ) (Q : MvPolynomial I ℤ) :
    reduce p (plane Q) = plane (reduce p Q) := by
  simp [reduce, plane, map_rename]

end
end Conic
