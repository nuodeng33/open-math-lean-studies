import KSFullRadialScalar

namespace KSRadial
open KSKoszul KSOperator KSSlot KSWeighted
open KSLevel (Hom Weight)
open scoped Matrix Manifold ContDiff
noncomputable section

variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
  {i j k : ℤ}

variable (f g : ℂ × ℂ)

theorem removes {x : Box M} (h : x ∈ single M i) :
    Hom (paired ℂ) (single M) i (remove (R:=ℂ) x).toAddMonoidHom := by
  apply KSLevel.byLinear
  intro j y p a u
  change (∑ b, y b a • revertRow (parity x) b)=0
  apply Finset.sum_eq_zero
  intro b _
  rcases disjoint (row p a) (reverses (KSSlot.signed h)) (by omega) b with v|v
  · rw [v,zero_smul]
  rw [v,smul_zero]

theorem swapped (M : Type) [AddCommGroup M] [Module ℂ M] :
    Hom (paired M) (paired M) 0 (KSOperator.swapped (M:=M) (R:=ℂ)).toAddMonoidHom := by
  apply KSLevel.byLinear
  intro j x h
  rw [add_zero]
  exact KSSlot.swap h

theorem adds {x : Box (M →ₗ[ℂ] ℂ)} (h : x ∈ single (M →ₗ[ℂ] ℂ) i) :
    Hom (single M) (paired ℂ) i (adjoin x).toAddMonoidHom := by
  apply KSLevel.byLinear
  intro j y p
  apply access.mpr
  intro a b u
  change parity x a (y b)=0
  by_cases z : position a = i
  · rw [p b (by omega),map_zero]
  rw [KSSlot.signed h _ z,LinearMap.zero_apply]

theorem remains {x : Box M} (h : x ∈ single M i) :
    Hom (paired ℂ) (single M) i (remain (R:=ℂ) x).toAddMonoidHom :=
  ((removes h).comp (swapped ℂ)).equal (zero_add _)

theorem returns {x : Box (M →ₗ[ℂ] ℂ)} (h : x ∈ single (M →ₗ[ℂ] ℂ) i) :
    Hom (single M) (paired ℂ) i (addBack x).toAddMonoidHom :=
  ((swapped ℂ).comp (adds h)).equal (add_zero _)

end
end KSRadial