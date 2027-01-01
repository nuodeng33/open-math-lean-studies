import SwRec

namespace ScaleWords

variable {K V H : Type} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup H] [Module K H]
variable {b : H →ₗ[K] V} {t : V →ₗ[K] H}
variable {a x y u v : Module.End K V}
variable {A M N : Module.End K H}
variable {L : Submodule K (Module.End K H)}

theorem read_high (s : ∀ h, b (M (M h)) = x (b (M h)))
    (r : High a 1 x) (d : High a 2 (down b t M)) (p : Tail M A) :
    High a 3 (down b t A) := by
  induction p with
  | zero => rw [map_zero]; exact High.zero
  | sq => rw [read_square s]; exact high_mul r d
  | mul p ih => rw [read_tail s p]; exact lower (high_mul r ih) (by omega)
  | add _ _ hl hr => rw [map_add]; exact hl.add hr
  | scale c _ ih => rw [map_smul]; exact ih.scale c

theorem edge [CharZero K] (h : Pure a 1 x) (k : Pure a 1 y)
    (u₁ : Tail x u) (v₁ : Tail y v)
    (step : ∀ h, b (M (M h)) = ((1+(x+u))*(1+(y+v))-1) (b (M h)))
    (init : down b t M = -((x+u)*(y+v)))
    (m : Tail M A) (hit : M+A ∈ L)
    (stable : ∀ z ∈ enters b t L, ad a z ∈ enters b t L) :
    x*y ∈ enters b t L := by
  have w : High a 2 (down b t M) := by
    rw [init]; exact high_neg (high_mul (first h u₁) (first k v₁))
  have p := read_high step (extra (first h u₁) (first k v₁)) w m
  apply lift_low stable ((top h k u₁ v₁).add (high_neg p)) (pure_mul h k)
  have y₁ : down b t (M+A) ∈ enters b t L := ⟨_,hit,rfl⟩
  convert (enters b t L).neg_mem y₁ using 1
  rw [map_add,init]; abel

end ScaleWords
