import MoMake

namespace SignalPair
open Finset
variable {I : Type} [Fintype I] {M : I → I → ℤ} {t h r : ℤ} {x y : I → ℤ}

def Can (I : Type) [Fintype I] (h t r : ℤ) : Prop :=
  ∃ (A B : I → I → ℤ) (J : ℤ),
    Rows A B h J ∧ |J| = 2*t ∧ AllTypes A B r

variable [Nonempty I] {A B : I → I → ℤ} {J : ℤ}

theorem joint (R : Rows A B h J) (e : |J| = 2*t) (w : AllTypes A B r) :
    window (h*Fintype.card I) t r ∧
    (∀ c, Sgn c → ∀ u v z, Gives A B u v c z →
        price h u v z = h*Fintype.card I + t) ∧
    (∀ s, Excess A B s ↔ 2*t ≤ s) := by
  have w' := necessary R w
  rw [e,show 2*t/2 = t by omega] at w'
  refine ⟨w',?_,?_⟩
  · intro c g u v z H
    rw [exact_price R H g,e,show 2*t/2 = t by omega]
  · intro s
    rw [threshold R,e]

variable {H : Type} [Fintype H] [Nonempty H]

theorem all_counts :
    Can I (Fintype.card H) t r ↔
      window ((Fintype.card H : ℤ)*Fintype.card I) t r := by
  constructor
  · rintro ⟨_,_,_,R,e,w⟩
    exact (joint R e w).1
  · intro w
    classical
    obtain ⟨a⟩ := ‹Nonempty I›
    obtain ⟨b⟩ := ‹Nonempty H›
    obtain ⟨μ,_,_,g⟩ := available a b (fun i => Equiv.swap i a)
      (fun i => Equiv.swap_apply_left i a) w

    have pt := w.1
    exact ⟨_,_,_,checks g pt,abs_of_pos (by omega),ready g pt w.2.1⟩

end SignalPair
