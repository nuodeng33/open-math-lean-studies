import RgGraph
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace RootGroups
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

variable [FiniteDimensional K V]

theorem rows (inj : Function.Injective B) :
    ∃ u v : Fin (Module.finrank K V) → V, ∀ z, (∑ i, B (v i) z • u i) = z := by
  classical
  let b := Module.finBasis K V
  have onto : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := K) (V := V)).symm).mp inj
  choose v h using fun i => onto (b.coord i)
  refine ⟨b, v, ?_⟩
  intro z
  simp only [h, Module.Basis.coord_apply, Module.Basis.sum_repr]

end RootGroups
