import KSFullLevelStrand

namespace KSLevel
open Finset
open scoped Matrix Manifold ContDiff
noncomputable section

variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
  {I J : Type} {A : ℤ → Submodule ℂ M} {B : ℤ → Submodule ℂ N}
  {C : ℤ → Submodule ℂ P} {d e : ℤ}

/-- Homogeneous part of a direct sum (finite support). -/
def total (G : I → Weight M) : Weight (I →₀ M) := fun n =>
  { carrier := {x | ∀ i, x i ∈ G i n}
    zero_mem' := fun _ => Submodule.zero_mem _
    add_mem' := fun u v i => Submodule.add_mem _ (u i) (v i)
    smul_mem' := fun r _ u i => Submodule.smul_mem _ r (u i) }

/-- Homogeneous part of the product. No global bound on the union of
supports in a Cartesian product is assumed. -/
def product (G : I → Weight M) : Weight (I → M) := fun n =>
  { carrier := {x | ∀ i, x i ∈ G i n}
    zero_mem' := fun _ => Submodule.zero_mem _
    add_mem' := fun u v i => Submodule.add_mem _ (u i) (v i)
    smul_mem' := fun r _ u i => Submodule.smul_mem _ r (u i) }

theorem single (G : I → Weight M) (i : I) (j : ℤ) {x : M} (h : x ∈ G i j) :
    Finsupp.single i x ∈ total G j := by
  intro k
  by_cases u : k=i
  · subst k
    rwa [Finsupp.single_eq_same]
  rw [Finsupp.single_eq_of_ne u]
  exact Submodule.zero_mem _

theorem select (G : I → Weight M) (i : I) :
    Hom (G i) (total G) 0 (Finsupp.singleAddHom i) := by
  refine ⟨fun r x => (Finsupp.smul_single r i x).symm,?_⟩
  intro j x h
  rw [add_zero]
  exact single _ _ _ h

theorem project (G : I → Weight M) (i : I) :
    Hom (product G) (G i) 0 (⟨⟨fun x : I → M => x i,rfl⟩,fun _ _ => rfl⟩ : (I → M) →+ M) :=
  ⟨fun _ _ => rfl,fun j x h => by rw [add_zero]; exact h i⟩

end
end KSLevel