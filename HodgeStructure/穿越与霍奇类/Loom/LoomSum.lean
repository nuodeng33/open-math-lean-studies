import LoomAdd
namespace Sections
open Module Submodule
noncomputable section
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
variable {W Y H : Type*} [AddCommGroup W] [Module K W] [AddCommGroup Y] [Module K Y]
    [AddCommGroup H] [Module K H]
variable (b : V →ₗ[K] W →ₗ[K] H) (c : U →ₗ[K] Y →ₗ[K] H)
variable [FiniteDimensional K V] [FiniteDimensional K W] [FiniteDimensional K U] [FiniteDimensional K Y]

def hit (t s : ℕ) :=
  ∃ T : Submodule K V, ∃ S : Submodule K W, mute b T S ∧ finrank K T=t ∧ finrank K S=s

theorem mix_law (t s : ℕ) : hit (stack b c) t s ↔
    ∃ i j u v, hit b i j ∧ hit c u v ∧ i+u=t ∧ j+v=s := by
  constructor
  · rintro ⟨P,Q,h,rfl,rfl⟩
    have hx := opposite b c h
    refine ⟨_,_,_,_,⟨_,_,hx.1,rfl,rfl⟩,⟨_,_,hx.2,rfl,rfl⟩,head_cost P,?_⟩
    rw [add_comm]; exact tail_cost Q
  · rintro ⟨i,j,u,v,⟨P,Q,hb,rfl,rfl⟩,⟨T,S,hc,rfl,rfl⟩,rfl,rfl⟩
    refine ⟨P.prod T,Q.prod S,?_,prod_cost P T,prod_cost Q S⟩
    intro x hx y hy
    rw [stack_value,hb _ hx.1 _ hy.1,hc _ hx.2 _ hy.2,add_zero]

end
end Sections
