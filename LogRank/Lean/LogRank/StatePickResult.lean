module

public import LogRank.StatePickShort

/-! A direct spectral extraction from the retained labels gives a uniform bound for every finite Boolean matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.StatePick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth
variable {t c e : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

open Jet Rounds Compression Grade Blend Tuned
variable {s j a u N l p v C : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 10000

theorem uniform (f : X → Y → Bool) :
    let J := 2+log (((commMatrix f).rank:ℝ)+1)
    (detCommComplexity f : ℝ) ≤ exp (8922*√(J*(1+log (J/(1+log J))))) := by
  intro J
  have hJ : 1 ≤ J := by
    unfold J
    linarith only [log_nonneg (show 1 ≤ ((commMatrix f).rank:ℝ)+1 by simp)]
  have hu := (sides hJ).1
  have hm : 0 < scale J := by unfold scale;positivity
  change _ ≤ exp (8922*scale J)
  by_cases hx : 12000 ≤ J/scale J
  · obtain ⟨k,v,b,h,hv,hb⟩ := Tuned.choose hJ hx
    have hp := h.support.big
    have hp' : 0 < b := by omega
    obtain ⟨h₁,h₂⟩ := capacities hp' hv
    have hh := StatePick.discrete (f := f) le_rfl h h₁ h₂
    apply (show (detCommComplexity f:ℝ) ≤ (b:ℝ)^2221 by exact_mod_cast hh).trans
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_pow,Nat.cast_ofNat]
    linarith only [hb,hm]
  have hs : J < 12000*scale J := (div_lt_iff₀ hm).mp (lt_of_not_ge hx)
  have hM : 1 ≤ scale J := by
    unfold scale
    exact Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hJ hu)
  exact (small f hM hs).trans (Real.exp_le_exp.mpr (by linarith only [hm]))

end LogRank.StatePick
