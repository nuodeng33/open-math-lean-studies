module

public import LogRank.WillowDigits

/-! Absorb the rank overhead below the logarithmic scale of a polynomial price. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Willow

open Real Filter
variable {A M a b c d θ x C : ℝ}

/-- Pick the price coefficient and the price-to-rank ratio with strict slack. -/
theorem ratio (hc : √(8*θ) < c) :
    ∃ a b : ℝ, √8 < a ∧ √θ < b ∧ a*b < c := by
  rw [Real.sqrt_mul (by norm_num)] at hc
  let a := √8 + (c-√8*√θ)/(√θ+1)
  have ha : √8 < a := lt_add_of_pos_right _ (div_pos (sub_pos.mpr hc) (by positivity))
  have ha' : 0 < a := (sqrt_nonneg _).trans_lt ha
  have hp : a * (√θ+1) = c + √8 := by
    unfold a
    rw [add_mul,div_mul_cancel₀ _ (by positivity)]
    ring
  have hu : √θ < c/a := (lt_div_iff₀ ha').mpr (by linarith only [ha,hp])
  obtain ⟨b,hb,hb'⟩ := exists_between hu
  exact ⟨a,b,ha,hb,(mul_comm _ _).trans_lt ((lt_div_iff₀ ha').mp hb')⟩

private theorem profile_cap (hθ : 0 ≤ θ) (hM : 0 ≤ M)
    (hd : θ < d) (hb : d < b^2) (hb₀ : 0 < b)
    (hx : 1 ≤ x) (ht : 1 ≤ log x)
    (he : (2+log (M+1))/(d-θ) ≤ log x)
    (hw : d*log d/(b^2-d) ≤ log (log x))
    (hA : A^2 ≤ M*x^θ) : profile (A^2) ≤ b*√(log x * log (log x)) := by
  have h₀ := zero_lt_one.trans_le hx
  have ht₀ := zero_lt_one.trans_le ht
  have hd₀ := hθ.trans_lt hd
  have hr : A^2+1 ≤ (M+1)*x^θ := by
    rw [add_mul,one_mul]
    exact add_le_add hA (Real.one_le_rpow hx hθ)
  have hl := Real.log_le_log (by positivity) hr
  rw [log_mul (by positivity) (by positivity),log_rpow h₀] at hl
  have hu : shift (A^2) ≤ d*log x := by
    unfold shift
    linarith only [hl,(div_le_iff₀ (sub_pos.mpr hd)).mp he]
  have hh := shift_ge (sq_nonneg A)
  have hv := Real.log_le_log (zero_lt_one.trans_le hh) hu
  rw [log_mul hd₀.ne' ht₀.ne'] at hv
  have hg := log_nonneg hh
  have hgt := log_nonneg ht
  unfold profile
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (mul_nonneg (zero_le_one.trans hh) hg),mul_pow,sq_sqrt (by positivity)]
  apply (mul_le_mul hu hv hg (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (sub_pos.mpr hb)).mp hw) ht₀.le]

private theorem rank_cap (hk : 0 < d) (hx : 1 ≤ x) (ht : 3 ≤ log x)
    (hc : 2*C^2/d^2 ≤ log (log x)) :
    C*√(shift x) ≤ d*√(log x * log (log x)) := by
  have ht' : 1 ≤ log x := by linarith only [ht]
  have hp := log_nonneg ht'
  have h₀ := zero_lt_one.trans_le hx
  have ht₀ := zero_lt_one.trans_le ht'
  have h := Real.log_le_log (by positivity : 0 < x+1)
    (show x+1 ≤ 2*x by linarith only [hx])
  rw [log_mul (by norm_num) h₀.ne'] at h
  have h' : shift x ≤ 2*log x := by
    unfold shift
    linarith only [h,ht,Real.log_two_lt_d9]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (zero_le_one.trans (shift_ge (zero_le_one.trans hx))),
    mul_pow,sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h' (sq_nonneg C),
    mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp hc) ht₀.le]

theorem absorb (hθ : 0 ≤ θ) (hM : 0 ≤ M) (ha : 0 < a) (hb : √θ < b)
    (hc : a*b < c) (C : ℝ) :
    ∀ᶠ r : ℕ in atTop, ∀ A : ℝ, A^2 ≤ M*(r:ℝ)^θ →
      C*√(shift r) + a*profile (A^2) ≤ c*√(log (r:ℝ) * log (log (r:ℝ))) := by
  have hb₀ := (sqrt_nonneg _).trans_lt hb
  have hh : θ < b^2 := by
    rw [← Real.sq_sqrt hθ]
    exact pow_lt_pow_left₀ hb (sqrt_nonneg _) (by decide)
  obtain ⟨d,hd,hd'⟩ := exists_between hh
  have ht : Tendsto (fun r : ℕ => log (r:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun r : ℕ => log (log (r:ℝ))) atTop atTop := tendsto_log_atTop.comp ht
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop 3),
    ht.eventually (eventually_ge_atTop ((2+log (M+1))/(d-θ))),
    hl.eventually (eventually_ge_atTop (d*log d/(b^2-d))),
    hl.eventually (eventually_ge_atTop (2*C^2/(c-a*b)^2))] with r hr hr' he hw hg A hA
  have hx : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have ht' : 1 ≤ log (r:ℝ) := by linarith only [hr']
  have h₁ := rank_cap (sub_pos.mpr hc) hx hr' hg
  have h₂ := profile_cap hθ hM hd hd' hb₀ hx ht' he hw hA
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ ha.le]

end LogRank.Willow
