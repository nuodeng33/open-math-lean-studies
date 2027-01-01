import Mathlib.LinearAlgebra.Isomorphisms

namespace KSRootLift

variable {R U M V : Type} [CommRing R]
  [AddCommGroup U] [AddCommGroup M] [AddCommGroup V]
  [Module R U] [Module R M] [Module R V]

/-- A fragment of the exact couple for one central fibre and two adjacent degrees. -/
structure Step (s : R) (p : U →ₗ[R] M) (i : M →ₗ[R] V) : Prop where
  left : ∀ x, s • x = 0 ↔ ∃ u, p u = x
  right : ∀ x, i x = 0 ↔ ∃ y, s • y = x

variable {s : R} {p : U →ₗ[R] M} {i : M →ₗ[R] V}

theorem left_zero (e : Step s p i) (x : U) : s • p x = 0 :=
  (e.left _).mpr ⟨x,rfl⟩

theorem right_zero (e : Step s p i) (x : M) : i (s • x) = 0 :=
  (e.right _).mpr ⟨x,rfl⟩

end KSRootLift