import HaloFirst
namespace Sections
open Module Submodule
noncomputable section
variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]
namespace Mirror

theorem first_product (P Q : Ideal (Mirror k A)) :
    head (P • Q) = head P • head Q := by
  apply le_antisymm
  · have ht : P • Q ≤ gate k (head P • head Q) := by
      apply Submodule.smul_le.mpr
      intro x hx y hy
      exact smul_mem_smul (show piA x ∈ head P from ⟨x,hx,rfl⟩)
        (show piA y ∈ head Q from ⟨y,hy,rfl⟩)
    rintro _ ⟨x,hx,rfl⟩
    exact ht hx
  · apply Submodule.smul_le.mpr
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨x*y,smul_mem_smul hx hy,rfl⟩

theorem one_fibre (x : Mirror k A) (h : piA x = 0) : upD (piD x)=x := by
  simpa [h] using halves x

theorem first_kernel (P : Ideal (Mirror k A)) :
    P.restrictScalars k ⊓ LinearMap.ker piA = (fringe P).map upD := by
  ext x; constructor
  · intro h
    have he := one_fibre x h.2
    refine ⟨piD x,?_,he⟩
    change upD (piD x) ∈ P
    rw [he]
    exact h.1
  · rintro ⟨f,hf,rfl⟩; exact ⟨hf,rfl⟩

end Mirror
end
end Sections
