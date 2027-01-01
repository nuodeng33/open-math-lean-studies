import SwEven

namespace ScaleWords

variable {K V H : Type} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup H] [Module K H]
variable {b : H →ₗ[K] V} {t : V →ₗ[K] H}
variable {a x y u v : Module.End K V}
variable {A M N : Module.End K H}
variable {L : Submodule K (Module.End K H)}

def Along (b : H →ₗ[K] V) (t : V →ₗ[K] H)
    (L : Submodule K (Module.End K H)) (a : Module.End K V) :=
  ∃ A ∈ L, (∀ h, a (b h) = b (A h)) ∧ ∀ z, A (t z) = t (a z)

theorem transfer_ad (br : Bracket L) (h : Along b t L a)
    (z : Module.End K V) (u : z ∈ enters b t L) : ad a z ∈ enters b t L := by
  obtain ⟨A,m,p,q⟩ := h
  obtain ⟨B,n,rfl⟩ := u
  refine ⟨ad A B,br _ m _ n,?_⟩
  ext v
  change b (A (B (t v)) - B (A (t v))) = a (b (B (t v))) - b (B (t (a v)))
  rw [map_sub,p,q]

theorem collides [CharZero K] (br : Bracket L)
    {J : V →ₗ[K] H} {D : H →ₗ[K] V}
    (lift_a : Along b t L a) (h : Pure a 1 x) (k : Pure a 1 y)
    (u₁ : Tail x u) (v₁ : Tail y v)
    (c : Meeting b t J D (x+u) (y+v))
    (m : Tail (J.comp D) A) (hit : J.comp D+A ∈ L) :
    x*y ∈ enters b t L :=
  product_read h k u₁ v₁ c m hit (transfer_ad br lift_a)

end ScaleWords
