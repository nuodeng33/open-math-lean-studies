module

public import LogRank.RolloverCeiling
public import LogRank.StatePickShort

/-! A square-root communication estimate covers the range before the adjacent-cap comparison. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rollover

open Finset Real
open scoped Classical
open Filter LogRankConjecture Refine
open Refine.All
variable {X Y : Type} {a b n k p q r : ℕ} {J : ℝ} {f : X → Y → Bool}

theorem small [Fintype X] [Fintype Y] (hf : (commMatrix f).rank ≤ r) :
    log ((detCommComplexity f:ℝ)+1) ≤ 15+(2+log ((r:ℝ)+1))/2 := by
  obtain ⟨m,hd,hr⟩ := StatePick.fallback f
  have hx : (2:ℝ)^(2*m) ≤ 2^2*((r:ℝ)+1) := by
    exact_mod_cast (hr.trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hf 1)))
  have he := log_le_log (by positivity) hx
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at he
  have ht : (detCommComplexity f:ℝ)+1 ≤ 2^19*(2:ℝ)^m := by
    have h : 0 < (2:ℕ)^m := by positivity
    exact_mod_cast (show detCommComplexity f+1 ≤ 2^19*2^m by omega)
  apply (log_le_log (by positivity) ht).trans
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast at he ⊢
  linarith only [he,log_two_lt_d9]

theorem small_power (h : r+1 ≤ power 191 40) :
    2+log ((r:ℝ)+1) ≤ 21000000 := by
  have ht : base (2^96) 40 = 2^96 := max_eq_left (by decide)
  have hu : (r:ℝ)+1 ≤ ((base (2^96) 40:ℝ)^40)^(191*40) := by
    unfold power at h
    exact_mod_cast h
  have hh := log_le_log (by positivity) hu
  rw [log_pow,log_pow,ht,log_base] at hh
  push_cast at hh
  linarith only [hh,log_two_lt_d9]

theorem simple (hj : 2 ≤ J) (hu : J ≤ 21000000) :
    15+J/2 ≤ 4800/√382*√(J*shape J) := by
  have hp : 0 < J := by linarith only [hj]
  have hl : 0 < log J := log_pos (by linarith only [hj])
  have hs : 129 ≤ shape J :=
    le_add_of_nonneg_right (log_nonneg ((one_le_div (by positivity)).mpr
      (by linarith only [log_le_sub_one_of_pos hp])))
  have hs' : 0 < shape J := by linarith only [hs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,div_pow,sq_sqrt (by norm_num),sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hu hp.le,
    mul_le_mul_of_nonneg_left hs hp.le,hj]

end LogRank.Rollover
