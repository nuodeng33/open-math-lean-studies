import PrismCap
namespace Sections
open Module Submodule
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def stock (T B : Submodule K V) : Submodule K (Tri V) := T.prod (T.prod B)

def stock_eq (T B : Submodule K V) : stock T B ≃ₗ[K] (T × T × B) where
  toFun x := (⟨x.val.1,x.property.1⟩,⟨x.val.2.1,x.property.2.1⟩,⟨x.val.2.2,x.property.2.2⟩)
  invFun x := ⟨(x.1.val,x.2.1.val,x.2.2.val),x.1.property,x.2.1.property,x.2.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem stock_used (T B : Submodule K V) : used (stock T B) = T := by
  apply le_antisymm
  · apply sup_le
    · rintro _ ⟨x,hx,rfl⟩; exact hx.1
    · rintro _ ⟨x,hx,rfl⟩; exact hx.2.1
  · exact le_sup_of_le_left fun v hv => ⟨(v,0,0),⟨hv,T.zero_mem,B.zero_mem⟩,rfl⟩

theorem stock_ok {T B : Submodule K V} (h : T ≤ B) : closedJet (stock T B) := by
  unfold closedJet
  rw [stock_used]
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨T.zero_mem,T.zero_mem,h hx⟩

theorem stock_value [FiniteDimensional K V] (T B : Submodule K V) :
    jNeed (stock T B)=finrank K T+finrank K B := by
  rw [jNeed,stock_used,(stock_eq T B).finrank_eq,finrank_prod,finrank_prod]
  omega

end
end Sections
