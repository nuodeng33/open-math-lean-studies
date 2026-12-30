import HaloRank
namespace Sections
open Module Submodule
noncomputable section
variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]
namespace Mirror


theorem act_left (x : Mirror k A) (f : Dual k A) :
    upD (act (piA x) f)=x*upD f := by
  apply mirror_ext <;> simp [act_apply]

theorem act_fringe (P : Ideal (Mirror k A)) (f : Dual k A) (hf : f ∈ fringe P)
    (a : A) : act a f ∈ fringe P := by
  rw [fringe_iff,←a_left (k:=k) a, act_left]
  exact P.mul_mem_left _ hf

theorem act_outer (P : Ideal (Mirror k A)) (f : Dual k A) (m : Ideal A)
    (a : A) (ha : a ∈ head P) : act a f ∈ fringe (gate k m • P) := by
  obtain ⟨x,hx,rfl⟩ := ha
  rw [fringe_iff,act_left,mul_comm]
  have h : upD f ∈ gate k m := m.zero_mem
  exact smul_mem_smul h hx

def mate (P : Ideal (Mirror k A)) : Ideal A where
  carrier := {x | ∀ f ∈ fringe P, f x=0}
  zero_mem' := fun f _ => map_zero f
  add_mem' := by
    intro x y hx hy f hf
    rw [map_add,hx f hf,hy f hf,zero_add]
  smul_mem' := by
    intro a x hx f hf
    exact hx _ (act_fringe P f hf a)

theorem mate_iff (P : Ideal (Mirror k A)) (a : A) :
    a ∈ mate P ↔ ∀ f ∈ fringe P, f a=0 := Iff.rfl

end Mirror
end
end Sections
