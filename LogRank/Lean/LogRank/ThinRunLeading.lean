module

public import LogRank.ThinRunRound
public import LogRank.RolloverLeading
public import LogRank.QuadraticScaleFitBudget
public import LogRank.WeightTollBase

/-! The ordinary rank bound with an alphabet of logarithmic size at most B^6. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ThinRun

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
open Slope
open QuadraticScale (gain powers unscale price)
open WeightToll (bill grow)
open Precision (Radix)
variable {X Y Z V I : Type} {a b d j k m n p q r s t u v B C G K L : ℕ} {f : X → Y → Bool} {c : ℝ}
set_option exponentiation.threshold 66000

open Filter

theorem coefficient : 32760 / √58360000 < (4289:ℝ)/1000 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow (4289:ℝ),Real.sq_sqrt (by norm_num)]
  norm_num

theorem leading :
    ∀ᶠ r : ℕ in atTop, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r →
      let J := 2+log ((r:ℝ)+1)
      (detCommComplexity f:ℝ)+1 ≤ exp (32760 / √58360000 * √(J * log J)) := by
  obtain ⟨n,hn⟩ := rounded
  have h := Rollover.convert (a := 29180000) (b := 32760) (by decide) (by decide) n hn
  simpa only [Nat.cast_ofNat,show 2*(29180000:ℝ) = 58360000 by norm_num] using h

end LogRank.ThinRun
