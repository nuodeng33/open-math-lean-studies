import SwResult

namespace ScaleWords

variable {K V H : Type} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup H] [Module K H]
variable {b : H →ₗ[K] V} {t : V →ₗ[K] H}
variable {a x y u v : Module.End K V}
variable {A M N : Module.End K H}
variable {L : Submodule K (Module.End K H)}
variable {J : V →ₗ[K] H} {D : H →ₗ[K] V}

structure Meeting (b : H →ₗ[K] V) (t J : V →ₗ[K] H) (D : H →ₗ[K] V)
    (x y : Module.End K V) : Prop where
  last : ∀ h, b (J (D h)) = D h
  both : ∀ h, D (J (D h)) = ((1+x)*(1+y)-1) (D h)
  start : ∀ v, D (t v) = -(x (y v))

theorem meet_init (h : Meeting b t J D x y) :
    down b t (J.comp D) = -(x*y) := by
  ext v
  exact (h.last _).trans (h.start v)

theorem meet_step (h : Meeting b t J D x y) (q : H) :
    b (J.comp D (J.comp D q)) = ((1+x)*(1+y)-1) (b (J.comp D q)) := by
  simp only [LinearMap.comp_apply]
  rw [h.last,h.both,h.last]

theorem product_read [CharZero K] (h : Pure a 1 x) (k : Pure a 1 y)
    (u₁ : Tail x u) (v₁ : Tail y v)
    (c : Meeting b t J D (x+u) (y+v))
    (m : Tail (J.comp D) A) (hit : J.comp D+A ∈ L)
    (stable : ∀ z ∈ enters b t L, ad a z ∈ enters b t L) :
    x*y ∈ enters b t L :=
  edge h k u₁ v₁ (meet_step c) (meet_init c) m hit stable

end ScaleWords
