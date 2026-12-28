module
public import SignBudget.GrowthThreshold
public import SignBudget.EndpointLaw

/-! The endpoint exponent, two descriptions of exponential gaps and
the ordinary error limits in §10.4. No regularity of the gap sequence
and no attainment assumption on the program infimum are imposed. -/
@[expose] public section
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SignBudget.Endpoint

theorem endpoint_unique (m : ℕ) {q c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun x : ℝ => E m (1-x) / x^q) (𝓝[>] 0) (𝓝 c)) :
    q = order m := by
  have ht : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝[>] 0) :=
    Real.tendsto_exp_atBot_nhdsGT.comp tendsto_neg_atTop_atBot
  have he : Tendsto (scaled m q) atTop (𝓝 c) := by
    apply (h.comp ht).congr
    intro t
    change E m (1-Real.exp (-t)) / (Real.exp (-t)) ^ q = E m (1-Real.exp (-t)) * Real.exp (q*t)
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,neg_mul,
      Real.exp_neg (t*q),div_inv_eq_mul,mul_comm t q]
  have hf : FitsBetween m q 1 := ⟨_,c,hc,he,fun _ _ => ⟨le_rfl,by rw [one_mul]⟩⟩
  exact tendsto_nhds_unique (exponent_unique zero_lt_one hf) (order_limit m)

end SignBudget.Endpoint

namespace SignBudget.Rate
open GapScale

variable {D : ℕ → ℝ} {a : ℝ}

theorem inputLog_scale_iff (hD : ∀ m, D m ∈ Ioo (0:ℝ) 1) (ha : 0 < a) :
    Tendsto (fun m : ℕ => Real.log (inputLog (D m)) / m) atTop (𝓝 (-a * Real.log 2)) ↔
    Tendsto (fun m : ℕ => Real.log (D m) / m) atTop (𝓝 (-a * Real.log 2)) := by
  refine ⟨?_,inputLog_scale hD ha⟩
  intro h
  have h₀ : -a * Real.log 2 < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos ha) logTwo
  have hc (x : ℝ) : Tendsto (fun m : ℕ => x/m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ge (m : ℕ) : D m ≤ inputLog (D m) := by
    obtain ⟨hl,hr⟩ := hD m
    rw [inputLog,Real.log_div (by positivity) (sub_pos.mpr hr).ne']
    linarith [Real.log_nonneg (show 1 ≤ 1 + D m by linarith),
      Real.log_le_sub_one_of_pos (sub_pos.mpr hr)]
  have he : ∀ᶠ m in atTop, D m ≤ 1/2 := by
    filter_upwards [h.eventually_lt (hc (Real.log (1/2))) h₀,eventually_gt_atTop (0:ℕ)]
      with m hm hm'
    apply le_trans (ge m)
    exact (Real.log_le_log_iff (inputLog_pos (hD _).1 (hD _).2) (by norm_num)).mp
      ((div_lt_div_iff_of_pos_right (by positivity : 0 < (m:ℝ))).mp hm).le
  have hl := h.sub (hc (Real.log 4))
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl h
  · filter_upwards [he] with m hm
    obtain ⟨hd,hr⟩ := hD m
    rw [sub_le_iff_le_add,←add_div,←Real.log_mul hd.ne' (by norm_num)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.log_le_log (inputLog_pos hd hr)
    apply le_trans (Real.log_le_sub_one_of_pos (div_pos (by positivity) (sub_pos.mpr hr)))
    rw [sub_le_iff_le_add,div_le_iff₀ (sub_pos.mpr hr)]
    nlinarith
  exact Eventually.of_forall fun m =>
    div_le_div_of_nonneg_right (Real.log_le_log (hD m).1 (ge m)) (by positivity)

theorem lowerCurve_growth (ha : 0 ≤ a) (ha' : a < 1) :
    (1-a) * (Real.log (endpointRate Endpoint.order) / Real.log 2) ≤ lowerCurve a := by
  have hp : (0:ℝ)<1/2 := by norm_num
  have h1 : (1:ℝ)/2<1 := by norm_num
  have h : endpointRate Endpoint.order ≤ (2:ℝ) ^ lowerCurve 0 :=
    (fixed_gap Endpoint.order Endpoint.squeeze_limit hp h1).1.trans_eq (fixed_spectrum hp h1).1
  have hg : 0 < endpointRate Endpoint.order :=
    zero_lt_one.trans_le (endpointRate_bounds Endpoint.order Endpoint.squeeze_limit).1
  have hlog := Real.log_le_log hg h
  rw [Real.log_rpow (by norm_num : (0:ℝ) < 2)] at hlog
  have h0 := (div_le_iff₀ logTwo).mpr hlog
  have ht := (curves_transfer le_rfl ha ha').1
  rw [sub_zero,div_one] at ht
  exact (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ha'.le)).trans ht

private theorem actual_error (hD : ∀ m, D m ∈ Ioo (0:ℝ) 1) (m : ℕ) :
    E m (D m) = Real.exp (-squeeze m (inputLog (D m))) := by
  have hp := squeeze_E_pos m (inputLog_pos (hD m).1 (hD m).2)
  rw [inputLog,gapAt_of_gap (hD m).1 (hD m).2] at hp
  rw [squeeze,inputLog,gapAt_of_gap (hD m).1 (hD m).2,neg_neg,Real.exp_log hp]

theorem error_zero_of_scale (hD : ∀ m, D m ∈ Ioo (0:ℝ) 1) (ha : 0 ≤ a) (ha' : a < 1)
    (h : Tendsto (fun m : ℕ => Real.log (inputLog (D m)) / m) atTop (𝓝 (-a * Real.log 2))) :
    Tendsto (fun m => E m (D m)) atTop (𝓝 0) := by
  let u := fun m => inputLog (D m)
  have hs : GapScale a u := ⟨ha,fun m => inputLog_pos (hD m).1 (hD m).2,h⟩
  have hl : 0 < liminf (logRate u) atTop := by
    rw [(hs.invariant (reference_scale ha)).1]
    have hpos := mul_pos (lowerCurve_pos ha ha') logTwo
    rw [lowerCurve,div_mul_cancel₀ _ logTwo.ne'] at hpos
    exact hpos
  obtain ⟨c,hc,hc'⟩ := exists_between hl
  have he := (le_liminf_iff hs.above.isCoboundedUnder_ge hs.below).mp le_rfl c hc'
  have ht : Tendsto (fun m => Real.log (squeeze m (u m))) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
    filter_upwards [he,eventually_gt_atTop (0:ℕ)] with m hm hm'
    exact ((lt_div_iff₀ (by positivity : 0 < (m:ℝ))).mp hm).le
  have hw : Tendsto (fun m => squeeze m (u m)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp ht).congr fun m => Real.exp_log (squeeze_pos m (hs.pos m))
  exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp hw).congr fun m => (actual_error hD m).symm

theorem error_one_of_scale (hD : ∀ m, D m ∈ Ioo (0:ℝ) 1) (ha : 1 < a)
    (h : Tendsto (fun m : ℕ => Real.log (inputLog (D m)) / m) atTop (𝓝 (-a * Real.log 2))) :
    Tendsto (fun m => E m (D m)) atTop (𝓝 1) := by
  let u := fun m => inputLog (D m)
  have hs : GapScale a u := ⟨zero_le_one.trans ha.le,
    fun m => inputLog_pos (hD m).1 (hD m).2,h⟩
  obtain ⟨c,hc,hc'⟩ := exists_between (mul_neg_of_neg_of_pos (sub_neg.mpr ha) logTwo)
  have ht : Tendsto (fun m => Real.log (squeeze m (u m))) atTop atBot := by
    refine tendsto_atBot_mono' atTop ?_ (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hc')
    filter_upwards [(hs.threshold ha.le).eventually_lt_const hc,eventually_gt_atTop (0:ℕ)]
      with m hm hm'
    exact ((div_lt_iff₀ (by positivity : 0 < (m:ℝ))).mp hm).le
  have hw : Tendsto (fun m => squeeze m (u m)) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp ht).congr fun m => Real.exp_log (squeeze_pos m (hs.pos m))
  have he := hw.neg.rexp
  rw [neg_zero,Real.exp_zero] at he
  exact he.congr fun m => (actual_error hD m).symm

#print axioms SignBudget.Endpoint.endpoint_unique
#print axioms inputLog_scale_iff
#print axioms lowerCurve_growth
#print axioms error_zero_of_scale
#print axioms error_one_of_scale
end SignBudget.Rate
end
