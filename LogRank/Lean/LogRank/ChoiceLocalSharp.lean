module

public import LogRank.ChoiceLocalLevel

/-! The sharp whole-table scale persists at every fixed loss. A variable loss comes with an explicit factor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceLocal

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle SlotEntropy PairLaw SlotMove SlotMix SlotVariance PairBlock ChoiceWeight
open scoped Kronecker
variable {D T : Type} {s j ℓ : ℕ} {M t ε p : ℝ}

open JointAddress (Resists)
open ChoiceTree (low high)

/-- The polynomial in the rank bit length is present on both sides of
the comparison, even when the two masks can react to the retained sets. -/
theorem sharp (hm : 1024 ≤ ℓ) (hr : ℓ ≤ Nat.log 2 r) :
    (∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r → ∀ k : ℕ, 4 ≤ k →
        4*demand r ≤ k^4 → ProductRate.Cheap f k) ∧
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Nonempty X) (_ : Nonempty Y)
      (f : X → Y → Bool),
      (commMatrix f).rank ≤ r ∧ height r ≤ 16*height (commMatrix f).rank ∧
      low ℓ ≤ detCommComplexity f ∧
      (detCommComplexity f:ℝ) ≤ 6*height r + high ℓ ∧
      ProductRate.Each f 1 (detCommComplexity f+1) ∧
      ∀ k : ℕ, 2^ℓ*k^4 ≤ demand r → ∀ b : ℕ, (b:ℝ) ≤ low ℓ →
        Resists f k b ∧ ¬ ProductRate.Patch f k b := by
  constructor
  · intro X Y _ _ f hf k hk hp
    exact Weave.uniform f hf hk (by rwa [mul_assoc])
  obtain ⟨h,hu,hv⟩ := ChoiceTree.select_level hm
  obtain ⟨X,Y,_,_,_,_,f,h₁,h₂,h₃,h₄,h₅,h₆⟩ := level (hu.trans hr)
  obtain ⟨ha,hb⟩ := ChoiceTree.limits hu hv
  refine ⟨X,Y,inferInstance,inferInstance,inferInstance,inferInstance,f,h₁,h₂,
    ha.trans (Nat.cast_le.mpr h₃),?_,h₅,?_⟩
  · apply le_trans (by exact_mod_cast h₄ :
      (detCommComplexity f:ℝ) ≤ 6*height r + ((200*3^h:ℕ):ℝ))
    apply add_le_add le_rfl
    exact le_trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (by decide : 200 ≤ 204))) hb
  intro k hk b hz
  have hh : 0 < 2^h := by positivity
  exact h₆ k ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (by omega : 408*2^h+121 ≤ ℓ))).trans hk) b (Nat.cast_le.mp (hz.trans ha))

end LogRank.ChoiceLocal
