import KSFullWeightedTensor

namespace KSWeighted
open KSLevel KSUnary Finset
open scoped Matrix Manifold ContDiff
noncomputable section

variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
  {I J : Type} {A : ℤ → Submodule ℂ M} {B : ℤ → Submodule ℂ N}
  {C : ℤ → Submodule ℂ P} {d e : ℤ}

open KSBar (atom read segment)
open KSPlane (Δ)
variable {S : KSBar.Complex M} {T : KSBar.Complex N}

/-- Augmentation is a quasi-isomorphism on each integer strand.
Both primitives in the equivalence are required to have degree i−1. -/
theorem primitive (h : Compatible A S) (i : ℤ) {x : KSBar.Group M}
    (a : x ∈ group A i) (v : S.D x = 0) :
    (∃ y, y ∈ group A (i-1) ∧ S.D y=x) ↔
      ∃ t, t ∈ A (i-1) ∧ S.d t=KSBar.augmentation x := by
  constructor
  · rintro ⟨y,e,rfl⟩
    have p := (augmentation A).degree _ _ e
    rw [add_zero] at p
    exact ⟨_,p,(S.commute _).symm⟩
  rintro ⟨t,u,q⟩
  have b := S.contraction x
  rw [v,map_zero,add_zero] at b
  have c := h.cone.degree _ _ a
  rw [←sub_eq_add_neg] at c
  have d := (unit A).degree _ _ u
  rw [add_zero] at d
  exact ⟨_,Submodule.add_mem _ c d,by rw [map_add,b,S.sectionMap,q,sub_add_cancel]⟩

theorem aggregate (h : Compatible A S) :
    KSLevel.Complex (group A) S.D ∧
    Hom (group A) A 0 KSBar.augmentation ∧
    Hom A (group A) 0 KSBar.unit ∧
    Hom (group A) (group A) (-1) S.cone ∧
    (∀ i {x : M}, x ∈ A i → S.d x = 0 →
      ∃ z, z ∈ group A i ∧ S.D z=0 ∧ KSBar.augmentation z=x) ∧
    (∀ i {x : KSBar.Group M}, x ∈ group A i → S.D x = 0 →
      ((∃ y, y ∈ group A (i-1) ∧ S.D y=x) ↔
        ∃ t, t ∈ A (i-1) ∧ S.d t=KSBar.augmentation x)) :=
  ⟨h.resolution,augmentation A,unit A,h.cone,lifts A,primitive h⟩

end
end KSWeighted