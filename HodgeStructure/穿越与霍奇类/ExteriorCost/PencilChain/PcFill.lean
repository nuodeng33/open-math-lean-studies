import PcJoint

namespace PencilChain
variable {V H J : Type} {K : Type} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup H] [Module K H]
variable {P : ℕ → Module.End K V} {U : ℕ → V →ₗ[K] H}
variable {T : ℕ → H →ₗ[K] V} {R : ℕ → Module.End K V}

variable {keep : ℕ → J → Prop} {F : V →ₗ[K] J → K}
variable {n : ℕ} {j : J} {e : V}

theorem fill (h : Chart P U T R)
    (t : Tests P n F keep j e) (z : ∀ i, n < i → P i = 0) :
    Tubes P U (diff P T) := by
  have sq := eq_sq t z
  refine ⟨sq,eq_swap t z,h.ray,?_,?_,?_,?_⟩
  · intro i x
    rw [read,map_sub,sq,sq]
  · intro i v
    rw [send h,insert,insert,ite_eq_left (by omega),ite_eq_left (by omega),sub_self]
  · intro i v
    rw [send h,insert,insert,ite_eq_right (by omega),ite_eq_left (by omega),map_zero,zero_sub]
  · intro i v
    rw [send h,insert,insert,ite_eq_left (by omega),ite_eq_right (by omega),map_zero,sub_zero]

theorem aperture [CharZero K] (h : Chart P U T R)
    (t : Tests P n F keep j e) (z : ∀ i, n < i → P i = 0)
    (L : Submodule K (Module.End K H)) (a : Closed L)
    (b : ∀ k ≤ n, prod U (diff P T) k ∈ L) :
    ∃ Z ∈ L, One Z (U 0 e) :=
  ⟨_,act (fill h t z) L a 0 n (fun k _ g => b k (by omega)),
    capture (fill h t z) (exact_chart h) t⟩

end PencilChain
