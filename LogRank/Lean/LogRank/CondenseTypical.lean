module

public import LogRank.CondenseRefuse

/-! The exceptional words here are pairs of independent lists. No independence of the exceptional events is required. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Condense

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool}

def Robust (f : X → Y → Bool) (m c : ℕ) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I) (_ : Nonempty J)
    (l : I ↪ X) (e : J ↪ Y) (E : Finset (Word I J m)),
    (commMatrix (fun i j => f (l i) (e j))).rank ≤ 2^(c+1) ∧
    2^(m/32)*E.card < Fintype.card (Word I J m) ∧
    ∀ w ∉ E, c < detCommComplexity (fun i j => f (l (xs w i)) (e (ys w j)))

theorem robust [Fintype X] [Fintype Y] (hn : c+2*height n+10 ≤ n)
    (hh : c+2*min c (Nat.log 2 (commMatrix f).rank) < detCommComplexity f) :
    Robust f (2^n) c := by
  obtain ⟨I,J,hi,hj,h₁,h₂,l,e,hr,hx⟩ := resist hh
  let F := fun i j => f (l i) (e j)
  refine ⟨I,J,hi,hj,h₁,h₂,l,e,_,hr,rare F (budget hn hr),?_⟩
  intro w hw
  exact lt_of_not_ge fun hc => hx (typical le_rfl hw ((computes_iff _).mpr hc))

theorem Robust.choose (h : Robust f m c) :
    ∃ (l : Fin m → X) (e : Fin m → Y), c < detCommComplexity (fun i j => f (l i) (e j)) := by
  obtain ⟨I,J,hi,hj,h₁,h₂,l,e,E,_,hs,he⟩ := h
  obtain ⟨w,hw⟩ := Subtable.outside hs
  exact ⟨l ∘ xs w,e ∘ ys w,he w hw⟩

end LogRank.Condense
