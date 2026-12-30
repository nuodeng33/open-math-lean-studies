import KSFullLevelFamily

namespace KSLevel
open Finset
open scoped Matrix Manifold ContDiff
noncomputable section

variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
  {I J : Type} {A : ℤ → Submodule ℂ M} {B : ℤ → Submodule ℂ N}
  {C : ℤ → Submodule ℂ P} {d e : ℤ}

theorem sumRule {G : I → Weight M} (T : (I →₀ M) →+ N)
    (h : ∀ i, Hom (G i) B d (T.comp (Finsupp.singleAddHom i))) :
    Hom (total G) B d T := by
  have expansion (x : I →₀ M) : x = ∑ i ∈ x.support, Finsupp.single i (x i) :=
    (Finsupp.sum_single x).symm
  constructor
  · intro r x
    rw [expansion x,smul_sum,map_sum,map_sum,smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finsupp.smul_single]
    exact (h i).scales _ _
  intro j x e
  rw [expansion x,map_sum]
  exact Submodule.sum_mem _ fun i _ => (h i).degree j _ (e i)

theorem mapOut {G : I → Weight M} {T : I → M →+ N}
    (h : ∀ i, Hom (G i) B d (T i)) :
    Hom (total G) B d (KSLane.out T) := by
  apply sumRule
  intro i
  exact (h i).agrees (fun x => (KSLane.outAt _ _ _).symm)

theorem mapIn {G : I → Weight N} {T : I → M →+ N}
    (h : ∀ i, Hom A (G i) d (T i)) :
    Hom A (product G) d (KSLane.into T) := by
  exact ⟨fun r x => funext fun i => (h i).scales r x,fun j x e i => (h i).degree _ _ e⟩

theorem mapColumns {G : I → Weight M} {H : J → Weight N} {T : I → J → M →+ N}
    (h : ∀ i j, Hom (G i) (H j) d (T i j)) :
    Hom (total G) (product H) d (KSLane.matrix T) :=
  mapIn fun j => mapOut fun i => h i j

end
end KSLevel