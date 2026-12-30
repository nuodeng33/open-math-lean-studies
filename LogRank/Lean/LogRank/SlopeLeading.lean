module

public import LogRank.SlopeDiscrete
public import LogRank.SlopeParams
public import LogRank.RolloverLeading

/-! An eventual bound for unrestricted ordinary real rank. The threshold is large. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slope

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b d j k m n p q r s t u v B C G K : ℕ} {f : X → Y → Bool} {c : ℝ}
set_option exponentiation.threshold 66000

open Filter

theorem coefficient : 63000 / √69254400 < (7571:ℝ)/1000 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow (7571:ℝ),Real.sq_sqrt (by norm_num)]
  norm_num

theorem leading :
    ∀ᶠ r : ℕ in atTop, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r →
      let J := 2+log ((r:ℝ)+1)
      (detCommComplexity f:ℝ)+1 ≤ exp (63000 / √69254400 * √(J * log J)) := by
  obtain ⟨n,hn⟩ := feasible
  have h := Rollover.convert (a := 34627200) (b := 63000) (by decide) (by decide) n
  have hd : ∀ p s B : ℕ, n ≤ p → Parameters p s B →
      ∀ r, r+1 ≤ B^(34627200*p) → ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
        (commMatrix f).rank ≤ r → detCommComplexity f ≤ B^63000 := by
    intro p s B hp hs r hr X Y _ _ f hf
    obtain ⟨k,c,hc⟩ := hn p s B hp hs
    exact discrete hc hf hr
  norm_num only [Nat.cast_ofNat,show 2*(34627200:ℝ) = 69254400 by norm_num] at h
  exact h hd

end LogRank.Slope
