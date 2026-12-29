module

public import LogRank.RelayPad

/-! Each nonzero shift interchanges at most one unordered pair of occupied points. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

open Spread
variable {f : X → Y → Bool} {z w t' : Word Y}

theorem two_points {x y u v : Y} (h : unit x + unit y = unit u + unit v) :
    x = y ∨ x = u ∨ x = v := by
  by_contra! hn
  have ht := congrFun h x
  simp [unit,hn.1,hn.2.1,hn.2.2] at ht

theorem same_pair (hs : occupied z) (he : occupied (t'+z))
    (hs' : occupied w) (he' : occupied (t'+w)) :
    t' = 0 ∨ z = w ∨ z = t'+w := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy⟩ := he
  obtain ⟨u,hu⟩ := hs'
  obtain ⟨v,hv⟩ := he'
  have h : unit x + unit y = unit u + unit v := by
    rw [hx,hy,hu,hv,add_comm t' z,add_comm t' w,
      Spread.cancel2 (binary_word Y),Spread.cancel2 (binary_word Y)]
  rcases two_points h with hxy|hxu|hxv
  · subst y
    exact Or.inl (add_right_cancel ((hy.symm.trans hx).trans (zero_add z).symm))
  · subst u
    exact Or.inr (Or.inl (hx.symm.trans hu))
  subst v
  exact Or.inr (Or.inr (hx.symm.trans hv))

def change (t : Word Y) (f : X → Y → Bool) := Translates.change (t+·) (pad f)

theorem equal_change (hs : occupied z) (he : occupied (t'+z))
    (hs' : occupied w) (he' : occupied (t'+w)) (f : X → Y → Bool) (x : X) :
    change t' f x z = change t' f x w := by
  rcases same_pair hs he hs' he' with h|h|h
  · subst t'
    simp [change,Translates.change]
  · rw [h]
  rw [h]
  simp only [change,Translates.change,Spread.cancel2 (binary_word Y)]
  exact Bool.xor_comm _ _

end LogRank.Relay
