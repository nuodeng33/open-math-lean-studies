module

public import LogRank.RefineAllSharp
public import LogRank.RefineCompare

/-! Retain the limiting coefficient without a positive slack in the exponent. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Refine

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend
variable {X Y Z V I : Type} {a b c d j k m n p q r s t u v B C G K : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 74000

open Filter

/-- Unrestricted deterministic communication with the logarithmic correction,
uniformly over every finite real rank cap. -/
theorem corrected [Fintype X] [Fintype Y] (hf : (commMatrix f).rank ≤ r) :
    let J := 2 + log ((r:ℝ)+1)
    (detCommComplexity f:ℝ)+1 ≤
      exp (72000 / √5756 * √(J*(129+log (J/(1+log J)))) ) :=
  outcome hf (parameters_sharp r)

/-- The leading coefficient itself applies for sufficiently large rank caps. -/
theorem leading :
    ∀ᶠ r : ℕ in atTop, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r →
      let J := 2 + log ((r:ℝ)+1)
      (detCommComplexity f:ℝ)+1 ≤ exp (72000 / √5756 * √(J * log J)) := by
  have hh : Tendsto (fun r : ℕ => log ((r:ℝ)+1)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_atTop_mono
      (fun r : ℕ => le_add_of_nonneg_right (a := (r:ℝ)) zero_le_one)
      tendsto_natCast_atTop_atTop)
  filter_upwards [hh.eventually (eventually_ge_atTop (exp (exp 129)))] with r hr
  intro X Y _ _ f hf J
  have hj : 0 < J := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2)
    (le_add_of_nonneg_right (log_nonneg (by simp)))
  have hJ : 1 ≤ J := by
    unfold J
    linarith only [log_nonneg (show 1 ≤ (r:ℝ)+1 by simp)]
  have hpos : 0 < 1 + log J := by have := log_nonneg hJ;positivity
  have hu : 129 ≤ log (1+log J) := (le_log_iff_exp_le hpos).mpr
    (le_add_of_nonneg_of_le zero_le_one ((le_log_iff_exp_le hj).mpr
      (hr.trans (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)))))
  apply (corrected hf).trans
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ hj.le
  rw [log_div hj.ne' hpos.ne']
  linarith only [hu]

end LogRank.Refine
