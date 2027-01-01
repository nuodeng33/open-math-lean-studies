module

public import LogRank.FrostRunRound
public import LogRank.RolloverLeading

/-! Extract the improved leading constant from the discrete protocol. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FrostRun

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
open Slope
open WeightToll (bill grow)
open Precision (Radix)
variable {X Y Z V I : Type} {a b d j k m n p q r s t u v B C G K L : ℕ} {f : X → Y → Bool} {c : ℝ}
set_option exponentiation.threshold 66000

open Filter

theorem coefficient : 16386 / √32504000 < (23:ℝ)/8 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow (23:ℝ),Real.sq_sqrt (by norm_num)]
  norm_num

theorem leading (hi : Grade.BasinCap.Inverse) :
    ∀ᶠ r : ℕ in atTop, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r →
      let J := 2+log ((r:ℝ)+1)
      (detCommComplexity f:ℝ)+1 ≤ exp (16386 / √32504000 * √(J * log J)) := by
  obtain ⟨n,hn⟩ := rounded hi
  have h := Rollover.convert (a := 16252000) (b := 16386) (by decide) (by decide) n hn
  simpa only [Nat.cast_ofNat,show 2*(16252000:ℝ) = 32504000 by norm_num] using h

end LogRank.FrostRun
