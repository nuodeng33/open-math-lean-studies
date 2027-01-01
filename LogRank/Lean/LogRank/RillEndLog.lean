module

public import LogRank.RillEnd

/-! Remove the additive constants in the two logarithms. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RillRun

open Real Matrix LogRankConjecture Filter
variable {a c : ℝ}

private theorem remove_shift (ha : 0 < a) (hac : a < c) :
    ∀ᶠ r : ℕ in atTop,
      let J := 2+log ((r:ℝ)+1)
      a * √(J * log J) ≤ c * √(log (r:ℝ) * log (log (r:ℝ))) := by
  let b := c/a
  have hb : 1 < b := (one_lt_div ha).mpr hac
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have ht : Tendsto (fun r : ℕ => log (r:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun r : ℕ => log (log (r:ℝ))) atTop atTop := tendsto_log_atTop.comp ht
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (3/(b-1))),
    hl.eventually (eventually_ge_atTop 1)] with r hr hr' hw hl'
  intro J
  have h₁ : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hr₀ := zero_lt_one.trans_le h₁
  have hL := zero_lt_one.trans_le hr'
  have hJ : 1 ≤ J := by
    unfold J
    linarith only [log_nonneg (show 1 ≤ (r:ℝ)+1 by linarith only [h₁])]
  have hJb : J ≤ b*log (r:ℝ) := by
    have h := log_le_log (by positivity : (0:ℝ) < r+1)
      (show (r:ℝ)+1 ≤ 2*r by linarith only [h₁])
    rw [log_mul (by norm_num) hr₀.ne'] at h
    unfold J
    linarith only [h,log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num),
      (div_le_iff₀ (sub_pos.mpr hb)).mp hw]
  have hlog : log J ≤ b * log (log (r:ℝ)) := by
    have h := log_le_log (zero_lt_one.trans_le hJ) hJb
    rw [log_mul hb₀.ne' hL.ne'] at h
    linarith only [h,log_le_sub_one_of_pos hb₀,
      mul_le_mul_of_nonneg_left hl' (sub_nonneg.mpr hb.le)]
  have hab : a*b = c := mul_div_cancel₀ _ ha.ne'
  apply (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (mul_le_mul hJb hlog (log_nonneg hJ) (by positivity))) ha.le).trans_eq
  rw [mul_mul_mul_comm b _ b,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hb₀.le,
    ← mul_assoc,hab]

theorem standard (h : ∀ n : ℕ, 8 ≤ n → Before n) (hc : √8 < c) :
    ∀ᶠ r : ℕ in atTop, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r →
      (detCommComplexity f:ℝ)+1 ≤ exp (c * √(log (r:ℝ) * log (log (r:ℝ)))) := by
  obtain ⟨a,ha,hac⟩ := exists_between hc
  filter_upwards [leading h ha,remove_shift ((Real.sqrt_nonneg _).trans_lt ha) hac]
    with r hr hj X Y _ _ f hf
  exact (hr X Y f hf).trans (exp_le_exp.mpr hj)

end LogRank.RillRun
