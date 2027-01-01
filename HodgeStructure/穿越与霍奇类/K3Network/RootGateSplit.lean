import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Module.Prod

namespace KSRootGate

variable {R U M V : Type} [CommRing R]
  [AddCommGroup U] [AddCommGroup M] [AddCommGroup V]
  [Module R U] [Module R M] [Module R V]

def hop (i : U →ₗ[R] M) : U × M →ₗ[R] U × M :=
  (0 : U × M →ₗ[R] U).prod (i.comp (LinearMap.fst R U M))

def project (π : M →ₗ[R] V) : U × M →ₗ[R] U × V :=
  (LinearMap.fst R U M).prod (π.comp (LinearMap.snd R U M))

theorem hop_zero (i : U →ₗ[R] M) (x : U × M) :
    hop i (hop i x) = 0 := by simp [hop]

theorem project_onto (π : M →ₗ[R] V) (onto : Function.Surjective π) :
    Function.Surjective (project (U:=U) π) := by
  rintro ⟨u,v⟩
  obtain ⟨m,rfl⟩ := onto v
  exact ⟨(u,m),rfl⟩

theorem project_exact (i : U →ₗ[R] M) (π : M →ₗ[R] V)
    (ex : ∀ m, π m = 0 ↔ ∃ u, i u = m) :
    LinearMap.ker (project (U:=U) π) = LinearMap.range (hop i) := by
  ext ⟨u,m⟩
  change ((u, π m) = ((0 : U),(0 : V))) ↔ ∃ x : U × M, ((0 : U),i x.1) = (u,m)
  rw [Prod.mk.injEq,ex]
  constructor
  · rintro ⟨rfl,w,rfl⟩
    exact ⟨(w,0),rfl⟩
  · rintro ⟨x,h⟩
    rw [Prod.mk.injEq] at h
    exact ⟨h.1.symm,x.1,h.2⟩

theorem split_layer (i : U →ₗ[R] M) (π : M →ₗ[R] V)
    (ex : ∀ m, π m = 0 ↔ ∃ u, i u = m) (onto : Function.Surjective π) :
    (∀ x, hop i (hop i x) = 0) ∧
    Nonempty (((U × M) ⧸ LinearMap.range (hop i)) ≃ₗ[R] U × V) := by
  refine ⟨hop_zero i,?_⟩
  rw [← project_exact i π ex]
  let l := LinearMap.quotKerEquivOfSurjective (project (U:=U) π) (project_onto π onto)
  exact ⟨l⟩

end KSRootGate