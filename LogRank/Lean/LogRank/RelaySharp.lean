module

public import LogRank.RelayMatch

/-! A uniform lower comparison on all polynomial extensions, with a rank-preserving binary example attaining it up to an additive logarithm. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


open Spread

theorem completion [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    (∀ x y, pad f x (unit y) = f x y) ∧ (commMatrix (pad f)).rank = (commMatrix f).rank ∧
      Switchboard.Common (fun i x : Word Y => i+x) ∧
      ∀ t, detCommComplexity (change t f) ≤ 2+max 1 (detCommComplexity f) :=
  ⟨inside f,pad_rank f,Switchboard.translations,fun t => (send (computes_min f) t).cost_le⟩

theorem side_cost (hr : 2 ≤ r) : height (side r) ≤ 7+height r := by
  have hs : side r < 2^(7+height r) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left (lt_two_height r) (by decide)
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by unfold side;omega) hs)

theorem result [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (f : X → Y → Bool)
    (hr : (commMatrix f).rank = r) (hk : 2 ≤ r) (hn : threshold n ≤ r) :
    ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V) (F : U → V → Bool),
      r ≤ (commMatrix F).rank ∧ (commMatrix F).rank ≤ 16384*r^3 ∧
      detCommComplexity f ≤ detCommComplexity F ∧
      Lasts F n (detCommComplexity f) (4*height r) ∧
      (∀ x y, pad F x (unit y) = F x y) ∧ (commMatrix (pad F)).rank = (commMatrix F).rank ∧
      Switchboard.Common (fun i x : Word V => i+x) ∧
      ∀ t, detCommComplexity (change t F) ≤ detCommComplexity f + 2*height r + 17 := by
  subst r
  obtain ⟨U,V,hU,hV,F,hf,hs,hl,hu,he⟩ := full (f := f) hk hn
  obtain ⟨hz,ht,hp,hc⟩ := completion F
  refine ⟨U,V,hU,hV,F,hf,hs.trans_eq (by unfold side; ring),hl,he,hz,ht,hp,?_⟩
  intro t
  have hh := side_cost hk
  apply (hc t).trans
  omega

end LogRank.Relay
