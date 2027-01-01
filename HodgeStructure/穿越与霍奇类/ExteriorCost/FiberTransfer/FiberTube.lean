import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Hom.Basic

namespace FiberTransfer

variable {G I Z V : Type*} [Fintype G]
  [AddCommGroup I] [AddCommGroup Z] [AddCommGroup V]

def combine (c : G → ℤ) (r : G → I → I) (x : I) : I :=
  ∑ g, c g • r g x

theorem commute (c : G → ℤ) (r : G → I → I) (s : G → Z → Z)
    (f : I →+ Z) (equiv : ∀ g x, f (r g x) = s g (f x)) (x : I) :
    f (combine c r x) = combine c s (f x) := by
  unfold combine
  simp [map_sum, map_zsmul, equiv]

theorem transfer_zero (c : G → ℤ) (r : G → I → I) (s : G → V → V)
    (f : I →+ V) (equiv : ∀ g x, f (r g x) = s g (f x))
    (empty : ∀ v, combine c s v = 0) (x : I) :
    f (combine c r x) = 0 :=
  (commute c r s f equiv x).trans (empty _)

end FiberTransfer
