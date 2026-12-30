module

public import LogRank.BasinRunDiscrete

/-! Pass to the preceding multiple of 120. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BasinRun

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
open Slope
open WeightToll (bill grow)
open Precision (Radix)
variable {X Y Z V I : Type} {a b d j k m n p q r s t u v B C G K L : ℕ} {f : X → Y → Bool} {c : ℝ}
set_option exponentiation.threshold 66000

theorem exponent_bound (hp : 10000000 ≤ p) :
    p*(14528000*p) ≤ (120*(p/120)) * (14530012*(120*(p/120))) := by
  have hh : 100000*p ≤ 100004*(120*(p/120)) := by omega
  have hw := Nat.mul_le_mul hh hh
  let n := 120*(p/120)
  change p*(14528000*p) ≤ n*(14530012*n)
  change 100000*p*(100000*p) ≤ 100004*n*(100004*n) at hw
  nlinarith only [hw,Nat.zero_le (n^2)]

theorem large_c :
    ∃ n, ∀ p s B : ℕ, n ≤ p → Parameters p s B →
      ∃ k c, Settings p s B k c ∧ (2:ℝ)^6400 ≤ c := by
  obtain ⟨n,hn⟩ := Slope.feasible
  obtain ⟨m,hm⟩ := exists_nat_ge (((2:ℝ)^6400)^1000)
  refine ⟨max m n,?_⟩
  intro p s B hp h
  obtain ⟨k,c,hc⟩ := hn p s B (max_le_iff.mp hp).2 h
  refine ⟨k,c,hc,?_⟩
  apply le_of_pow_le_pow_left₀ (by decide : 1000 ≠ 0) (zero_le_one.trans hc.one)
  rw [hc.root]
  have hs : p ≤ s := le_trans (Nat.le_mul_of_pos_left _ (by decide)) h.scale
  exact hm.trans (Nat.cast_le.mpr ((max_le_iff.mp hp).1.trans hs))

theorem rounded (hi : Grade.BasinCap.Inverse) :
    ∃ n, ∀ p s B : ℕ, n ≤ p → Parameters p s B →
      ∀ r, r+1 ≤ B^(14528000*p) → ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
        (commMatrix f).rank ≤ r → detCommComplexity f ≤ B^16386 := by
  obtain ⟨n,hn⟩ := large_c
  obtain ⟨m,hm⟩ := Precision.radix
  refine ⟨max 10000000 (120*(m+n)),?_⟩
  intro p s B hp h r hr X Y _ _ f hf
  obtain ⟨hp₀,hp₁⟩ := max_le_iff.mp hp
  let q := p/120
  have hq : 120*q ≤ p := by unfold q;omega
  have hs : 0 < s := by have := h.two;omega
  have hparams : Parameters (120*q) s (s^(120*q)) :=
    ⟨by unfold q; omega,h.big,(Nat.mul_le_mul_left _ hq).trans h.scale,rfl⟩
  obtain ⟨k,c,hc,hA⟩ := hn (120*q) s _ (by unfold q;omega) hparams
  have hL := hm q s _ (by unfold q;omega) hparams
  have h' : r+1 ≤ (s^(120*q))^(14530012*(120*q)) := by
    apply hr.trans
    rw [h.power,← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right hs (exponent_bound hp₀)
  apply (BasinRun.discrete hc hA hi hL hf h').trans
  rw [h.power]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_right hs hq) _

end LogRank.BasinRun
