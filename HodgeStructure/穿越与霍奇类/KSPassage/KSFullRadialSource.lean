import KSFullRadialSupport

namespace KSRadial
open KSKoszul KSOperator KSSlot KSWeighted
open KSLevel (Hom Weight)
open scoped Matrix Manifold ContDiff
noncomputable section

variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
  {i j k : ℤ}

variable (f g : ℂ × ℂ)

theorem starts {x : Both M} (h : x ∈ paired M i) :
    Hom (paired ℂ) (base M) i (sourceMap (R:=ℂ) x).toAddMonoidHom := by
  apply KSLevel.byLinear
  intro j y p v
  change (∑ a, ∑ b, y a b • unwhole x a b)=0
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  rcases disjointPair p (unpair h) (by omega) a b with e|e
  · rw [e,zero_smul]
  rw [e,smul_zero]

theorem ends {x : Both (M →ₗ[ℂ] ℂ)} (h : x ∈ paired (M →ₗ[ℂ] ℂ) i) :
    Hom (base M) (paired ℂ) i (targetMap x).toAddMonoidHom := by
  apply KSLevel.byLinear
  intro j y p
  by_cases e : j=0
  · subst j
    rw [zero_add]
    apply access.mpr
    intro a b v
    change x a b y = 0
    rw [access.mp h a b v,LinearMap.zero_apply]
  rw [p e,map_zero]
  exact Submodule.zero_mem _

theorem passes {x : Both (M →ₗ[ℂ] N)} (h : x ∈ paired (M →ₗ[ℂ] N) i) :
    Hom (single M) (single N) i (middleMap x).toAddMonoidHom := by
  apply KSLevel.byLinear
  intro j y p b v
  change (∑ a, restore x a b (y a))=0
  apply Finset.sum_eq_zero
  intro a _
  by_cases e : position a = j
  · rw [block h a b (by omega),LinearMap.zero_apply]
  rw [p a e,map_zero]

end
end KSRadial