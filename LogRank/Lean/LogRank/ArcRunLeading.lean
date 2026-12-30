module

public import LogRank.ArcRunRound
public import LogRank.RolloverLeading

/-! Communication from ordinary real rank using a separate quadratic correction at every spectral cutoff. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ArcRun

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

theorem coefficient : 24376 / √42892000 < (3722:ℝ)/1000 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow (3722:ℝ),Real.sq_sqrt (by norm_num)]
  norm_num

theorem leading :
    ∀ᶠ r : ℕ in atTop, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r →
      let J := 2+log ((r:ℝ)+1)
      (detCommComplexity f:ℝ)+1 ≤ exp (24376 / √42892000 * √(J * log J)) := by
  obtain ⟨n,hn⟩ := rounded
  have h := Rollover.convert (a := 21446000) (b := 24376) (by decide) (by decide) n hn
  simpa only [Nat.cast_ofNat,show 2*(21446000:ℝ) = 42892000 by norm_num] using h

end LogRank.ArcRun
