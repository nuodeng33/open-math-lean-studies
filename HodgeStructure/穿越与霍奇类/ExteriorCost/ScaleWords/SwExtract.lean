import SwRoot

namespace ScaleWords

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {a x y z : Module.End K V} {i j m n : ℕ}
variable {D : Submodule K (Module.End K V)}
variable {F G : Module.End K (Module.End K V)}

theorem kill_high [CharZero K] (l : ∀ z ∈ D, ad a z ∈ D) (h : High a 3 x) :
    ∃ F, Filtered a D F ∧ F x = 0 := by
  induction h with
  | zero => exact ⟨1,filters_one a D,rfl⟩
  | term g p => exact ⟨_,cut_filters l g,pure_kill p⟩
  | scale c _ ih =>
    obtain ⟨F,u,e⟩ := ih
    exact ⟨F,u,by rw [map_smul,e,smul_zero]⟩
  | @add x y _ _ ih ij =>
    obtain ⟨F,u,e⟩ := ih
    obtain ⟨G,v,f⟩ := ij
    refine ⟨F*G,filters_mul u v,?_⟩
    have m : (F*G) x = 0 := by
      rw [filters_comm u v]
      change G (F x) = 0
      rw [e,map_zero]
    rw [map_add,m,zero_add]
    change F (G y) = 0
    rw [f,map_zero]

theorem lift_low [CharZero K] (l : ∀ z ∈ D, ad a z ∈ D) (h : High a 3 y)
    (r : Pure a 2 x) (p : x+y ∈ D) : x ∈ D := by
  obtain ⟨F,u,t⟩ := kill_high l h
  have z := u.sends _ p
  rwa [map_add,u.keeps _ r,t,add_zero] at z

end ScaleWords
