module

public import LogRank.TraceCoverResilient

/-! A common restriction of every table above the stated cost, with trace obstructions in both directions after any permitted deletions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.TraceCover

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q n r k h d m u l g a : ℕ}
open Angle Real
variable [Fintype X] [Fintype Y] [Fintype Z]
variable {t b c : ℝ} {f : X → Y → Bool} {z : X → Z → ℝ}

open LogRank.Positive

theorem robust {p j : ℕ} (hr : (commMatrix f).rank ≤ r) (ha : 0 < a)
    (hb : r ≤ a*4^j+1) (hd : Cascade.price r p j < detCommComplexity f) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J)
      (l : I ↪ X) (e : J ↪ Y) (S : Finset I) (T : Finset J),
      let g := fun i j => f (l i) (e j)
      S.Nonempty ∧ T.Nonempty ∧
      ∀ U ⊆ S, ∀ V ⊆ T, ∀ q ≤ p, S.card ≤ 2^q*U.card → T.card ≤ 2^q*V.card →
        Reserve (block g U V) a (p-q) ∧
        Reserve (block (Function.swap g) V U) a (p-q) := by
  obtain ⟨I,J,_,_,l,e,_,_,S,T,_,_,_,hS,hT,h⟩ := Cascade.persistent hr ha hb hd
  refine ⟨I,J,‹_›,‹_›,l,e,S,T,hS,hT,?_⟩
  intro U hu V hv q hq hx hy
  have hh := h U hu V hv q hq hx hy
  exact ⟨reserve hh.1,reserve hh.2⟩

end LogRank.TraceCover
