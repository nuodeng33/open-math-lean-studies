module

public import LogRank.ChoiceLocalBoundary

/-! Matching budgets up to constants for each fixed positive retention fraction. -/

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

/-- Fix the retained fraction before the rank cap. The adversary can
choose both sets, then both masks, with full knowledge of the table. -/
theorem fixedLoss (b : ℕ) (hr : 2048*(b+1) ≤ Nat.log 2 r) :
    let a := 2048*(b+1)
    (∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r → ∀ k : ℕ, 4 ≤ k →
        4*demand r ≤ k^4 → ProductRate.Cheap f k) ∧
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Nonempty X) (_ : Nonempty Y)
      (f : X → Y → Bool),
      (commMatrix f).rank ≤ r ∧ height r ≤ 16*height (commMatrix f).rank ∧
      (detCommComplexity f:ℝ) ≤ 6*height r + high a ∧
      ∀ k : ℕ, 2^a*k^4 ≤ demand r →
        Resists f k b ∧ ¬ ProductRate.Patch f k b := by
  intro a
  obtain ⟨h, X,Y,_,_,_,_,f,h₁,h₂,_,hd,_,hh⟩ := sharp (by omega) hr
  have hb : (b:ℝ) ≤ low a := by
    have he : (b:ℝ)+1 ≤ ((b:ℝ)+1)^ParityGrid.exponent := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by simp : (1:ℝ) ≤ (b:ℝ)+1) ParityGrid.exp_bounds.1
    unfold low a
    push_cast
    rw [show 2048*((b:ℝ)+1)/2048 = b+1 by ring]
    linarith
  exact ⟨h,X,Y,inferInstance,inferInstance,inferInstance,inferInstance,f,h₁,h₂,hd,
    fun k hk => hh k hk b hb⟩

end LogRank.ChoiceLocal
