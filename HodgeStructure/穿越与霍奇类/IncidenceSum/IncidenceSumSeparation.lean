import IncidenceSumInverse

namespace IncidenceSum

open Finset
open scoped Classical

variable {M A : Type*} [AddCommGroup M] [AddCommGroup A]

def reflects (R : M →+ A) (T : A →+ M) (f : M →+ M) : Prop :=
  (∀ a, R (T a) = a) ∧ (∀ a, R (f (T a)) = -a)

theorem antisymmetric {f : M →+ M} (h : ∀ z, f (f z) = z) (z : M) :
    f (z-f z) = -(z-f z) := by
  rw [map_sub,h,neg_sub]

theorem twice_read {R : M →+ A} {T : A →+ M} {f : M →+ M} (h : reflects R T f) (x : A) :
    R (T x - f (T x)) = (2:ℕ) • x := by
  rw [map_sub, h.1, h.2, sub_neg_eq_add, two_smul]

end IncidenceSum
