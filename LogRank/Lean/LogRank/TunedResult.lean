module

public import LogRank.TunedTuning

/-! An explicit unconditional communication bound for arbitrary Boolean tables, using ordinary real bit rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tuned

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Jet Rounds Compression
variable {s j a z N l p v : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 10000

open Real
variable [Fintype X] [Fintype Y]

theorem capacities (hb : 0 < b) (hl : 2+log ((r:ℝ)+1) ≤ (2*k:ℕ)*log (b:ℝ)) :
    r+1 ≤ b^(2*k) ∧ 2*√((r:ℝ)+1) ≤ (b:ℝ)^k := by
  have ha : 2^2*((r:ℝ)+1) ≤ (b:ℝ)^(2*k) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by norm_num) (by positivity),log_pow,log_pow,Nat.cast_ofNat]
    linarith only [hl,Blend.small_log]
  constructor
  · have ht : (r:ℝ)+1 ≤ (b:ℝ)^(2*k) := by
      exact le_trans (le_mul_of_one_le_left (by positivity) (by norm_num)) ha
    exact_mod_cast ht
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),← pow_mul,Nat.mul_comm k 2]
  exact ha

theorem uniform (f : X → Y → Bool) :
    let J := 2+log (((commMatrix f).rank:ℝ)+1)
    (detCommComplexity f : ℝ) ≤ exp (13100*√(J*(1+log (J/(1+log J))))) := by
  intro J
  have hJ : 1 ≤ J := by
    unfold J
    linarith only [log_nonneg (show 1 ≤ ((commMatrix f).rank:ℝ)+1 by simp)]
  have hu := (sides hJ).1
  have hm : 0 < scale J := by unfold scale;positivity
  change _ ≤ exp (13100*scale J)
  by_cases hx : 12000 ≤ J/scale J
  · obtain ⟨k,v,b,h,hv,hb⟩ := choose hJ hx
    have hp := h.support.big
    have hp' : 0 < b := by omega
    obtain ⟨h₁,h₂⟩ := capacities hp' hv
    have hh := discrete (f := f) le_rfl h h₁ h₂
    apply (show (detCommComplexity f:ℝ) ≤ (b:ℝ)^3256 by exact_mod_cast hh).trans
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_pow,Nat.cast_ofNat]
    linarith only [hb,hm]
  have hs : J < 12000*scale J := (div_lt_iff₀ hm).mp (lt_of_not_ge hx)
  have hd : (detCommComplexity f:ℝ) ≤ (↑(commMatrix f).rank:ℝ)+1 := by
    exact_mod_cast (computes_rank_succ f).cost_le
  apply hd.trans
  apply (log_le_iff_le_exp (by positivity)).mp
  linarith only [hs,hm,show J = 2+log (((commMatrix f).rank:ℝ)+1) from rfl]

end LogRank.Tuned
