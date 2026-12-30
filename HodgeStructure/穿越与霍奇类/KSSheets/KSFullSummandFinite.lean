import KSFullUniformLinked

namespace KSSummand
open KSUniform KSKoszul KSHomotopy
open scoped Matrix Manifold ContDiff
noncomputable section

variable {J : Type} {M : Type} [AddCommGroup M] [Module (R J) M]

theorem increases {s t : Set J} (p : s ⊆ t) {x : M} (h : e s • x = x) : e t • x = x := by
  calc
    _ = e t • (e s • x) := by rw [h]
    _ = _ := by rw [←mul_smul,KSUniform.sub p,h]

def finite (J M : Type) [AddCommGroup M] [Module (R J) M] : Submodule (R J) M where
  carrier := {x | ∃ s : Set J, s.Finite ∧ e s • x = x}
  zero_mem' := ⟨∅,Set.finite_empty,smul_zero _⟩
  add_mem' := by
    rintro x y ⟨s,p,h⟩ ⟨t,q,k⟩
    exact ⟨s ∪ t,p.union q,by
      rw [smul_add,increases (show s ⊆ s ∪ t from Set.subset_union_left) h,
          increases (show t ⊆ s ∪ t from Set.subset_union_right) k]⟩
  smul_mem' := by
    rintro r x ⟨s,p,h⟩
    exact ⟨s,p,by rw [smul_comm,h]⟩

abbrev Small (J M : Type) [AddCommGroup M] [Module (R J) M] := ↥(finite J M)

def restrict {s : Set J} (p : s.Finite) : M →ₗ[R J] Small J M where
  toFun x := ⟨e s • x,s,p,by rw [←mul_smul,idem]⟩
  map_add' x y := Subtype.ext (smul_add _ _ _)
  map_smul' r x := Subtype.ext (smul_comm (e s) r x)

def includeSmall : Small J M →ₗ[R J] M := (finite J M).subtype

theorem composite {s : Set J} (p : s.Finite) (x : M) :
    includeSmall (restrict p x) = e s • x := rfl

theorem opposite {s : Set J} (p : s.Finite) (x : Small J M) :
    restrict p (includeSmall x) = e s • x := rfl

end
end KSSummand