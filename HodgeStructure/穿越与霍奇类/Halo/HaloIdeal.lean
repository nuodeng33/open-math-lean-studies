import HaloUpper
namespace Sections
open Module Submodule
noncomputable section
variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]
namespace Mirror

variable (k)
def tangent (I J : Ideal A) (ho : ∀ a ∈ I, ∀ b ∈ J, a*b=0) :
    Ideal (Mirror k A) where
  carrier := {x | piA x ∈ I ∧ ∀ t ∈ J, piD x t = 0}
  zero_mem' := by
    refine ⟨I.zero_mem,fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx,hf⟩ ⟨hy,hg⟩
    refine ⟨I.add_mem hx hy,?_⟩
    intro t ht
    simp [hf _ ht,hg _ ht]
  smul_mem' := by
    rintro x y ⟨hy,hg⟩
    refine ⟨I.mul_mem_left (piA x) hy,?_⟩
    intro t ht
    rw [smul_eq_mul,next_mul,hg _ (J.mul_mem_left _ ht),ho _ hy _ ht,map_zero,add_zero]

theorem head_tangent (I J : Ideal A) (ho : ∀ a ∈ I, ∀ b ∈ J, a*b=0) :
    head (tangent k I J ho)=I := by
  ext x; constructor
  · rintro ⟨y,hy,rfl⟩; exact hy.1
  · intro hx; exact ⟨upA x,⟨hx,fun _ _ => rfl⟩,rfl⟩

theorem fringe_tangent (I J : Ideal A) (ho : ∀ a ∈ I, ∀ b ∈ J, a*b=0) :
    fringe (tangent k I J ho)=(J.restrictScalars k).dualAnnihilator := by
  ext f
  rw [mem_dualAnnihilator]
  exact ⟨fun h => h.2,fun h => ⟨I.zero_mem,h⟩⟩

end Mirror
end
end Sections
