module

public import LogRank.CascadeGeometric

/-! Extract the rank scale and two rigid subsets simultaneously. A dyadic square is charged once across the entire descent. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Cascade

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure Abundant
variable {s j a z N l p : ℕ} {f : X → Y → Bool}

def price (r p j : ℕ) :=
  (height r+1)*(p+4+height r)+200000*(2^j-1)+3

variable [Fintype X] [Fintype Y]

theorem protocol (h : Rule f a p) (hr : (commMatrix f).rank ≤ r)
    (ha : r ≤ a*4^j+1) : detCommComplexity f ≤ price r p j := by
  let t := (height r+1)/2
  have he : r ≤ 4^t := by
    rw [show 4^t = 2^(2*t) from (pow_mul 2 2 t).symm]
    exact (lt_two_height r).le.trans (Nat.pow_le_pow_right (by decide) (by unfold t;omega))
  have hb : (bitMatrix f).rank ≤ min (4^t) (a*4^j)+1 := hr.trans (by omega)
  apply (steps a p r t j h hr hb).cost_le.trans
  unfold total price
  gcongr
  unfold t
  omega

theorem witness (hr : (commMatrix f).rank ≤ r) (ha : r ≤ a*4^j+1)
    (hd : price r p j < detCommComplexity f) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (l : I ↪ X) (e : J ↪ Y)
      (s m : ℕ) (S : Finset I) (T : Finset J),
      s ≤ r ∧ s ≤ a*4^m+1 ∧ Core (fun i j => f (l i) (e j)) s (spend p m) S T := by
  have hn : ¬ Rule f a p := fun h => hd.not_ge (protocol h hr ha)
  unfold Rule at hn
  dsimp only at hn
  push Not at hn
  obtain ⟨I,J,_,_,l,e,m,hs,hh,hno⟩ := hn
  obtain ⟨h₁,h₂⟩ := not_or.mp hno
  obtain ⟨S,hS⟩ := not_forall.mp h₁
  obtain ⟨T,hT⟩ := not_forall.mp h₂
  exact ⟨I,J,‹_›,‹_›,l,e,_,m,S,T,(rank_pullInputs f l e).trans hr,hs,le_rfl,hh,hS,hT⟩

end LogRank.Cascade
