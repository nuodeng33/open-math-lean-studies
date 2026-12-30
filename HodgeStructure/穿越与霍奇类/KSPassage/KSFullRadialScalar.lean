import KSFullSlotInputs

namespace KSRadial
open KSKoszul KSOperator KSSlot KSWeighted
open KSLevel (Hom Weight)
open scoped Matrix Manifold ContDiff
noncomputable section

variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
  {i j k : ℤ}

variable (f g : ℂ × ℂ)

theorem disjoint {x : Box M} {y : Box N} (h : x ∈ single M i) (u : y ∈ single N j)
    (e : i ≠ j) (a : Fin 4) : x a=0 ∨ y a=0 := by
  by_cases p : position a = i
  · exact Or.inr (u a (by omega))
  exact Or.inl (h a p)

theorem disjointPair {x : Both M} {y : Both N} (h : x ∈ paired M i) (u : y ∈ paired N j)
    (e : i ≠ j) (a b : Fin 4) : x a b=0 ∨ y a b=0 :=
  disjoint (col h a) (col u a) (by omega) b

theorem enters {x : Box (M →ₗ[ℂ] N)} (h : x ∈ single (M →ₗ[ℂ] N) i) :
    Hom (base M) (single N) i (intoOne x).toAddMonoidHom := by
  apply KSLevel.byLinear
  intro j y p
  by_cases e : j=0
  · subst j
    rw [zero_add]
    intro a b
    change x a y=0
    rw [h _ b,LinearMap.zero_apply]
  rw [p e,map_zero]
  exact Submodule.zero_mem _

theorem leaves {x : Box (M →ₗ[ℂ] N)} (h : x ∈ single (M →ₗ[ℂ] N) i) :
    Hom (single M) (base N) i (fromOne x).toAddMonoidHom := by
  apply KSLevel.byLinear
  intro j y p v
  change (∑ a, revertRow x a (y a))=0
  apply Finset.sum_eq_zero
  intro a _
  rcases disjoint (reverses h) p (by omega) a with t|t
  · rw [t,LinearMap.zero_apply]
  rw [t,map_zero]

end
end KSRadial