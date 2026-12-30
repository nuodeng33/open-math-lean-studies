module

public import LogRank.BrookRunRound
public import LogRank.RolloverLeading

/-! Communication from ordinary real rank given the weighted inverse. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BrookRun

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
open Slope
open WeightToll (bill grow)
open Precision (Radix)
variable {X Y Z V I : Type} {a b d j k m n p q r s t u v B C G K L : ℕ} {f : X → Y → Bool} {c A : ℝ}
set_option exponentiation.threshold 66000


open Filter

theorem coefficient : 17828 / √31314000 < (3186:ℝ)/1000 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow (3186:ℝ),Real.sq_sqrt (by norm_num)]
  norm_num

theorem leading {C : ℝ} (hc : 2 ≤ C) (hi : Grade.BrookCap.Inverse C) :
    ∀ᶠ r : ℕ in atTop, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r →
      let J := 2+log ((r:ℝ)+1)
      (detCommComplexity f:ℝ)+1 ≤ exp (17828 / √31314000 * √(J * log J)) := by
  obtain ⟨n,hn⟩ := rounded hc hi
  have h := Rollover.convert (a := 15657000) (b := 17828) (by decide) (by decide) n hn
  simpa only [Nat.cast_ofNat,show 2*(15657000:ℝ) = 31314000 by norm_num] using h

end LogRank.BrookRun
