import CapCount
namespace Chapter10.WeakJacobian.Paper.Pert.Cylinder
open Set Filter Topology
noncomputable section
variable {ι : Type*}
theorem middle_eq (r:ℝ) (A:ι→Set (C×ℝ)) (n s i:ι) (hn:i≠n) (hs:i≠s) :
    liftPart r A n s i = forward r '' A i := by
  ext x
  simp [liftPart,hn,hs]
def middleHomeomorph (r:ℝ) (hr:0<r) (A:ι→Set (C×ℝ)) (n s i:ι) (hn:i≠n) (hs:i≠s) :
    (A i) ≃ₜ (relativeLift r A n s i) := by
  let F : A i → relativeLift r A n s i := fun p => ⟨⟨forward r p.val,
    mem_iUnion.mpr ⟨i,Or.inl ⟨p.val,p.property,rfl⟩⟩⟩,Or.inl ⟨p.val,p.property,rfl⟩⟩
  have mm (x:relativeLift r A n s i) : x.val.val ∈ forward r '' A i := by
    have h := x.property
    change x.val.val ∈ liftPart r A n s i at h
    rwa [middle_eq r A n s i hn hs] at h
  have pm (x:relativeLift r A n s i) : x.val.val ∈ punctured r := by
    obtain ⟨p,_,he⟩:=mm x
    rw [←he]
    exact forward_mem r hr p
  let G : relativeLift r A n s i → A i := fun x => ⟨backward (⟨x.val.val,pm x⟩:punctured r),by
    obtain ⟨p,hp,he⟩:=mm x
    have eq : (⟨x.val.val,pm x⟩:punctured r) = ⟨forward r p,forward_mem r hr p⟩ := Subtype.ext he.symm
    rw [eq,backward_forward r hr p]
    exact hp⟩
  refine ⟨⟨F,G,?_,?_⟩,?_,?_⟩
  · intro p
    apply Subtype.ext
    exact backward_forward r hr p.val
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    exact forward_backward r hr _
  · exact (((continuous_forward r).comp continuous_subtypeVal).subtype_mk _).subtype_mk _
  · exact ((continuous_backward r).comp ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)).subtype_mk _
#print axioms middleHomeomorph
end
end Chapter10.WeakJacobian.Paper.Pert.Cylinder
