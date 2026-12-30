import LoomLine
namespace Sections
open Module Submodule
noncomputable section
variable {K : Type*} [Field K]

theorem dim3 (K : Type*) [Field K] : finrank K (Row3 K) = 3 := by
  rw [finrank_pi,Fintype.card_fin]

theorem blankL {V W H : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup H] [Module K H] (b : V →ₗ[K] W →ₗ[K] H) :
    hit b 0 (finrank K W) := by
  refine ⟨⊥,⊤,?_,finrank_bot _ _,finrank_top _ _⟩
  intro x hx y _
  rw [show x=0 from hx,map_zero,LinearMap.zero_apply]

theorem blankR {V W H : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup H] [Module K H] (b : V →ₗ[K] W →ₗ[K] H) :
    hit b (finrank K V) 0 := by
  refine ⟨⊤,⊥,?_,finrank_top _ _,finrank_bot _ _⟩
  intro x _ y hy
  rw [show y=0 from hy,map_zero]

theorem one_each (K : Type*) [Field K] : hit (alternating K) 1 1 := by
  let x : Row3 K := fun _ => 1
  have hn : x ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  let T := Submodule.span K {x}
  refine ⟨T,T,?_,finrank_span_singleton hn,finrank_span_singleton hn⟩
  intro v hv w hw
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [map_smul,map_smul,LinearMap.smul_apply]
  have hz : alternating K x x = 0 := sub_self _
  rw [hz,smul_zero,smul_zero]

end
end Sections
