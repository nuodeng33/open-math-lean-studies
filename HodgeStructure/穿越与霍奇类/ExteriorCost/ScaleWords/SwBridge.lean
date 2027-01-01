import SwGenerated

namespace ScaleWords

variable {K V H : Type} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup H] [Module K H]
variable {b : H →ₗ[K] V} {t : V →ₗ[K] H}
variable {a x y u v : Module.End K V}
variable {A M N : Module.End K H}
variable {L : Submodule K (Module.End K H)}
variable {S T : Set (Module.End K V)}

structure Deck (b : H →ₗ[K] V) (t : V →ₗ[K] H) (L : Submodule K (Module.End K H))
    (S T : Set (Module.End K V)) : Prop where
  br : Bracket L
  zero : ∀ v, b (t v) = 0
  scale : t.comp b ∈ L
  mix : ∀ x ∈ S, ∀ y ∈ T, FromMarks b t L (x*y)
  c : ∀ x ∈ S, ∀ y ∈ T, Commute x y
  left : SquareSpan S 1
  right : SquareSpan T 1

theorem rules [CharZero K] (h : Deck b t L S T) : Rules S T (returns b t L) := by
  refine ⟨h.scale,h.c,h.left,h.right,?_⟩
  intro p hp x hx y hy
  exact jordan h.br h.zero h.scale hp (generated h.br (h.mix x hx y hy))

theorem all_even [CharZero K] (h : Deck b t L S T)
    (p : x ∈ S) (q : y ∈ T) (i j : ℕ) (e : (i+j)%2=0) :
    t.comp ((x^i*y^j).comp b) ∈ L :=
  pair (rules h) p q i j e

end ScaleWords
