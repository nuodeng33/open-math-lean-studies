import KSFullVisibleReverse

namespace KSClasses
open KSLevel
open scoped Matrix Manifold ContDiff
noncomputable section

variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {A : Weight M} {B : Weight N} {C : Weight P}
    {D : M →+ M} {E : N →+ N} {L : P →+ P}
    (a : KSLevel.Complex A D) (b : KSLevel.Complex B E) (c : KSLevel.Complex C L)

/-- Homogeneous cycles in the ambient vector space. -/
def cycles (a : KSLevel.Complex A D) (i : ℤ) : Submodule ℂ M where
  carrier := {x | x ∈ A i ∧ D x=0}
  zero_mem' := ⟨Submodule.zero_mem _,map_zero _⟩
  add_mem' p q := ⟨Submodule.add_mem _ p.1 q.1,by rw [map_add,p.2,q.2,zero_add]⟩
  smul_mem' r _ p := ⟨Submodule.smul_mem _ r p.1,by rw [a.moves.scales,p.2,smul_zero]⟩

def previous (i : ℤ) : A (i-1) →ₗ[ℂ] cycles a i where
  toFun x := ⟨D x.val,by
    have u := a.moves.degree _ _ x.property
    rw [sub_add_cancel] at u
    exact ⟨u,a.closed x.val⟩⟩
  map_add' _ _ := Subtype.ext (map_add D _ _)
  map_smul' _ _ := Subtype.ext (a.moves.scales _ _)

def boundaries (i : ℤ) := LinearMap.range (previous a i)

theorem exactAt (i : ℤ) (x : cycles a i) :
    x ∈ boundaries a i ↔ ∃ y ∈ A (i-1), D y=x.val := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.val,y.property,rfl⟩
  rintro ⟨y,h,u⟩
  exact ⟨⟨y,h⟩,Subtype.ext u⟩

abbrev H (i : ℤ) := ↥(cycles a i) ⧸ (boundaries a i)

def cls (i : ℤ) (x : cycles a i) : H a i := Submodule.Quotient.mk x

theorem vanishes (i : ℤ) (x : cycles a i) :
    cls a i x=0 ↔ ∃ y ∈ A (i-1), D y=x.val := by
  rw [cls,Submodule.Quotient.mk_eq_zero,exactAt]

theorem equality (i : ℤ) (x y : cycles a i) :
    cls a i x = cls a i y ↔ ∃ v ∈ A (i-1), D v=x.val-y.val := by
  rw [cls,cls,Submodule.Quotient.eq,exactAt]
  rfl

end
end KSClasses