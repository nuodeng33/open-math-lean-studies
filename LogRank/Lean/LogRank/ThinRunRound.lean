module

public import LogRank.ThinRunDiscrete
public import LogRank.QuadraticScaleFitBudget
public import LogRank.WeightTollBase

/-! Pay for the previous multiple of 120 using the rounding slack. -/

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

theorem exponent_bound (hp : 10000000 ≤ p) :
    p*(29180000*p) ≤ (120*(p/120)) * (29185712*(120*(p/120))) := by
  have hh : 100000*p ≤ 100004*(120*(p/120)) := by omega
  have hw := Nat.mul_le_mul hh hh
  let n := 120*(p/120)
  change p*(29180000*p) ≤ n*(29185712*n)
  change 100000*p*(100000*p) ≤ 100004*n*(100004*n) at hw
  nlinarith only [hw,Nat.zero_le (n^2)]

theorem rounded :
    ∃ n, ∀ p s B : ℕ, n ≤ p → Parameters p s B →
      ∀ r, r+1 ≤ B^(29180000*p) → ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
        (commMatrix f).rank ≤ r → detCommComplexity f ≤ B^32760 := by
  obtain ⟨n,hn⟩ := Slope.feasible
  obtain ⟨m,hm⟩ := Precision.radix
  refine ⟨max 10000000 (120*(m+n)),?_⟩
  intro p s B hp h r hr X Y _ _ f hf
  obtain ⟨hp₀,hp₁⟩ := max_le_iff.mp hp
  let q := p/120
  have hq : 120*q ≤ p := by unfold q;omega
  have hs : 0 < s := by have := h.two;omega
  have hparams : Parameters (120*q) s (s^(120*q)) :=
    ⟨by unfold q; omega,h.big,(Nat.mul_le_mul_left _ hq).trans h.scale,rfl⟩
  obtain ⟨k,c,hc⟩ := hn (120*q) s _ (by unfold q;omega) hparams
  have hL := hm q s _ (by unfold q;omega) hparams
  have h' : r+1 ≤ (s^(120*q))^(29185712*(120*q)) := by
    apply hr.trans
    rw [h.power,← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right hs (exponent_bound hp₀)
  apply (ThinRun.discrete hc hL hf h').trans
  rw [h.power]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_right hs hq) _

end LogRank.ThinRun
