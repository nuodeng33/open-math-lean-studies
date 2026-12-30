module

public import LogRank.AsymPay

/-! Individual communication bounds for either prescribed side of the original protocol model. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Asym

open Finset Real
open scoped Classical
open LogRankConjecture
variable {X Y Z : Type} {a b c d j k m n p q r s t u v B C : ℕ} {f : X → Y → Bool}

/-- The prescribed party has the smaller cost. The same protocol bounds the
other party and is correct on all inputs, with no constraint on speaking order. -/
theorem directional [Fintype X] [Fintype Y] (hf : (commMatrix f).rank ≤ r) (i : Bool) :
    ∃ P : Protocol X Y, P.eval = f ∧
      sent i P ≤ 2^(1600010*root r) ∧
      sent (!i) P ≤ 2^(1140010*((height (root r)+1)*root r)) ∧
      P.depth ≤ sent false P + sent true P := by
  cases i
  · obtain ⟨P,he,h₁,h₂⟩ := fast_left (root_pos r) (root_square r) hf
    exact ⟨P,he,h₁,h₂,depth_le P⟩
  have hs : (commMatrix (Function.swap f)).rank ≤ r := by
    change (commMatrix f).transpose.rank ≤ r
    rwa [Matrix.rank_transpose]
  obtain ⟨P,he,h₁,h₂⟩ := (fast_left (root_pos r) (root_square r) hs).swap
  exact ⟨P,he,h₂,h₁,depth_le P⟩

end LogRank.Asym
