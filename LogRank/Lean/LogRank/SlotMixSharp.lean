module

public import LogRank.SlotMixInterval

/-! Matching upper and lower orders for the full-table product condition at every sufficiently large real rank budget. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotMix

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StatePick SlotEntropy PairLaw
open scoped Kronecker
variable {D T : Type} {s t M : ℝ}

/-- Every sufficiently large rank budget has a witness. It has a short
deterministic protocol, yet all pairs of unit Gram masks fail simultaneously
below the indicated budget, even with unlimited final factor dimension. -/
theorem worst (hr : limit 16 ≤ r) :
    ∃ (X : Type) (_ : Fintype X) (f : X → X → Bool),
      (commMatrix f).rank ≤ r ∧
      detCommComplexity f ≤ 6*height (commMatrix f).rank ∧
      ∀ k : ℕ, 2^70*k^4 ≤ (r+1)*height (r+1)^2 → ¬ ProductRate.Cheap f k := by
  obtain ⟨n,hn,h₁,h₂⟩ := interval hr
  refine ⟨Domain n,inferInstance,exampleTable n,(rank_limit n).trans h₁,protocol hn,?_⟩
  intro k hk
  apply hard hn
  by_contra! hl
  exact (Nat.pow_lt_pow_left hl (by decide : 4 ≠ 0)).not_ge
    (Nat.le_of_mul_le_mul_left (hk.trans (at_cap hn h₂)) (by positivity))

/-- Tight order for a fixed pair of masks on the entire table. The lower
bound holds even when communication is linear in the bit length of the rank. -/
theorem sharp (hr : limit 16 ≤ r) :
    (∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r → ∀ k : ℕ, 4 ≤ k →
        4*((r+1)*height (r+1)^2) ≤ k^4 → ProductRate.Cheap f k) ∧
    (∃ (X : Type) (_ : Fintype X) (f : X → X → Bool),
      (commMatrix f).rank ≤ r ∧
      detCommComplexity f ≤ 6*height (commMatrix f).rank ∧
      ∀ k : ℕ, 2^70*k^4 ≤ (r+1)*height (r+1)^2 → ¬ ProductRate.Cheap f k) := by
  refine ⟨?_,worst hr⟩
  intro X Y _ _ f hf k hk hp
  exact Weave.uniform f hf hk (by rwa [mul_assoc])

end LogRank.SlotMix
