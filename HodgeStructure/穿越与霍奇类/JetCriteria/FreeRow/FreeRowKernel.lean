import FreeRowBoundary
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace FreeRow
namespace Table

variable {U V H A R O : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup H]
    [AddCommGroup A] [AddCommGroup R] [AddCommGroup O]
    (t : Table U V H A R O)

variable {t} (f : Face t)

/-- All boundary strata enter via the sum of single faces. The finite
    residual points on one-deletion loci have matching ruling degrees. -/
structure Edges (W P : Type*) [AddCommGroup W] [AddCommGroup P] where
  push : W →+ V
  span : ∀ b, t.res b = 0 → ∃ w, push w = b
  old : W →+ U
  finite : W →+ P
  left : P →+ U
  right : P →+ U
  common : ∀ x, left x = right x
  square : ∀ w, t.back (push w) =
                 -(f.h (old w) + f.h (old w)) + (left (finite w) - right (finite w))

variable {f} {W P : Type*} [AddCommGroup W] [AddCommGroup P]
    (e : Edges f W P)

include e in
theorem boundaryCup (b : V) (hb : t.res b = 0) :
    ∃ u, f.h u = t.back b := by
  obtain ⟨w,rfl⟩ := e.span b hb
  refine ⟨-(e.old w + e.old w), ?_⟩
  rw [map_neg, map_add, e.square, e.common, sub_self, add_zero]

include e in
theorem vanishes (a : U) : t.send a = 0 ↔ ∃ u, f.h u = a := by
  constructor
  · intro h
    rw [← t.reverse a]
    exact boundaryCup e (t.go a) h
  · rintro ⟨u,rfl⟩
    exact killCup f u

include e in
theorem same (u v : U) : t.send u = t.send v ↔ ∃ a, f.h a = u - v := by
  rw [← sub_eq_zero, ← map_sub, vanishes e]

include e in
theorem kernel : t.send.ker = f.h.range := by
  ext x
  exact vanishes e x

noncomputable def quotient (a : Edges f W P) : U ⧸ f.h.range ≃+ O := by
  rw [← kernel a]
  exact QuotientAddGroup.quotientKerEquivOfSurjective t.send (sendOnto f)

end Table
end FreeRow
