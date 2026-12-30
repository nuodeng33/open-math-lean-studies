import ReuseKernel
import Mathlib.LinearAlgebra.Span.Basic

open Module
noncomputable section
namespace Reuse

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

open Submodule
variable {J W : Type*} [AddCommGroup W] [Module K W]

def hull (K : Type*) [Field K] {V J : Type*} [AddCommGroup V] [Module K V]
    (x : J → V) : Submodule K V :=
  span K (Set.range x)

theorem contains (x : J → V) (i : J) : x i ∈ hull K x :=
  subset_span ⟨i,rfl⟩

theorem images (x : J → V) (f : V →ₗ[K] W) :
    hull K (fun j => f (x j)) = map f (hull K x) := by
  rw [hull,hull,map_span,← Set.range_comp]
  rfl

theorem requirement [FiniteDimensional K V] {x : J → V} {y : J → W}
    (f : V →ₗ[K] W) (h : ∀ i, f (x i) = y i) :
    finrank K (hull K y) ≤ finrank K V := by
  have inc : hull K y ≤ LinearMap.range f := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨x i, h i⟩
  exact (Submodule.finrank_mono inc).trans (LinearMap.finrank_range_le f)

end Reuse
end
