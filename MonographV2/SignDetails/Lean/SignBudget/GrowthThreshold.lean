module

public import SignBudget.GapSpectrum
public import SignBudget.Stretch

@[expose] public section

/-!
# Locating the critical window

The critical root rate is equivalent to an input gap of 2^(-m+o(m)).
Inside that window the error itself can follow any prescribed trajectory
in (0,1) whose negative logarithm is subexponential in both directions.
-/

set_option autoImplicit false
open Set Filter Topology
noncomputable section
namespace SignBudget.Rate
open GapScale

variable {a b t ε : ℝ} {D u : ℕ → ℝ}

theorem lowerCurve_zero :
    Real.log (3/2)/2 / Real.log 2 ≤ lowerCurve 0 := by
  have h := reference_scale (le_refl (0:ℝ))
  apply (div_le_div_iff_of_pos_right logTwo).mpr
  have ht : Tendsto (fun m : ℕ => ((m:ℝ)-1) * (Real.log (3/2)/2) / m)
      atTop (𝓝 (Real.log (3/2)/2)) := by
    have hh : Tendsto (fun m : ℕ => (1:ℝ)/m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hi : Tendsto (fun m : ℕ => (m:ℝ)/m) atTop (𝓝 1) := fraction_id
    have hl := (hi.sub hh).mul_const (Real.log (3/2)/2)
    rw [sub_zero,one_mul] at hl
    exact hl.congr' (Eventually.of_forall fun m => by dsimp; ring)
  refine ht.liminf_eq.ge.trans
    (liminf_le_liminf ?_ ht.isBoundedUnder_ge h.above.isCoboundedUnder_ge)
  refine Eventually.of_forall fun m => ?_
  have hb := squeeze_log_gain m (h.pos m)
  have he : Real.log (referenceGap 0 m) = 0 := by simp [referenceGap]
  rw [he,add_zero] at hb
  exact div_le_div_of_nonneg_right hb (by positivity)

theorem lowerCurve_pos (ha : 0 ≤ a) (ha' : a < 1) : 0 < lowerCurve a := by
  have hh : 0 < lowerCurve 0 := lt_of_lt_of_le
    (div_pos (div_pos (Real.log_pos (by norm_num)) (by norm_num)) logTwo) lowerCurve_zero
  exact (mul_pos (div_pos (sub_pos.mpr ha') (by norm_num)) hh).trans_le
    (curves_transfer le_rfl ha ha').1

private theorem error_pos_lt (m : ℕ) (hd : 0 < t) (h1 : t < 1) :
    0 < E m t ∧ E m t < 1 := by
  have h := sub_pos.mpr h1
  exact ⟨(pow_pos (div_pos h (by positivity)) _).trans_le (degree_lower m hd h1),
    (linear_upper m hd h1).trans_lt ((div_lt_one (by positivity : 0 < 1+t)).mpr (by linarith))⟩

private theorem gain_clip (he : 0 < ε) (he' : ε < 1) :
    min 0 (Real.log (-Real.log ε)) - Real.log 2 ≤ Real.log (1-ε) ∧
    Real.log (1-ε) ≤ min 0 (Real.log (-Real.log ε)) := by
  have hl := Real.log_le_sub_one_of_pos he
  have hp : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg he he')
  have hmin : Real.log (min 1 (-Real.log ε)) = min 0 (Real.log (-Real.log ε)) := by
    rcases le_total 1 (-Real.log ε) with h|h
    · rw [min_eq_left h,Real.log_one,min_eq_left (Real.log_nonneg h)]
    · rw [min_eq_right h,min_eq_right (Real.log_nonpos hp.le h)]
  rw [←hmin,←Real.log_div (by positivity) (by norm_num)]
  have hu : min 1 (-Real.log ε) / 2 ≤ 1-ε := by
    have h := Real.add_one_le_exp (-Real.log ε)
    rw [Real.exp_neg,Real.exp_log he] at h
    rw [← one_div,le_div_iff₀ he] at h
    rcases le_total 1 (-Real.log ε) with h₁|h₁
    · rw [min_eq_left h₁]
      nlinarith [mul_le_mul_of_nonneg_right h₁ he.le]
    · rw [min_eq_right h₁]
      nlinarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr he'.le)]
  exact ⟨Real.log_le_log (by positivity) hu,
    Real.log_le_log (sub_pos.mpr he') (le_min (by linarith) (by linarith))⟩

private theorem gain_tendsto (hD : ∀ m, D m ∈ Ioo (0:ℝ) 1) {c : ℝ}
    (h : Tendsto (fun m : ℕ => min 0 (Real.log (-Real.log (E m (D m))) / m))
      atTop (𝓝 c)) :
    Tendsto (fun m : ℕ => Real.log (1-E m (D m)) / m) atTop (𝓝 c) := by
  have hz : Tendsto (fun m : ℕ => Real.log 2 / m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl := h.sub hz
  rw [sub_zero] at hl
  have hb (m : ℕ) := error_pos_lt m (hD m).1 (hD m).2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl h
  · intro m
    have he := div_le_div_of_nonneg_right (gain_clip (hb m).1 (hb m).2).1
      (by positivity : 0 ≤ (m:ℝ))
    rwa [sub_div,←min_div_div_right (by positivity : 0 ≤ (m:ℝ)),zero_div] at he
  · intro m
    have he := div_le_div_of_nonneg_right (gain_clip (hb m).1 (hb m).2).2
      (by positivity : 0 ≤ (m:ℝ))
    rwa [←min_div_div_right (by positivity : 0 ≤ (m:ℝ)),zero_div] at he

private theorem clipped_rate (hu : GapScale a u) :
    Tendsto (fun m => min 0 (logRate u m)) atTop (𝓝 (min 0 ((1-a)*Real.log 2))) := by
  obtain ⟨hl,_,hr⟩ := hu.logRate_bounds
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [(le_liminf_iff hu.above.isCoboundedUnder_ge hu.below).mp hl x hx]
      with m hm
    exact lt_min (lt_min_iff.mp hx).1 hm
  · intro x hx
    rcases min_lt_iff.mp hx with h|h
    · exact Eventually.of_forall fun m => (min_le_left _ _).trans_lt h
    · filter_upwards [(limsup_le_iff hu.below.isCoboundedUnder_le hu.above).mp hr x h]
        with m hm
      exact (min_le_right _ _).trans_lt hm

/-- The gain over the zero polynomial has a true root limit at all scales. -/
theorem gain_limit (hD : ∀ m, D m ∈ Ioo (0:ℝ) 1) (ha : 0 ≤ a)
    (h : Tendsto (fun m : ℕ => Real.log (inputLog (D m)) / m) atTop (𝓝 (-a * Real.log 2))) :
    Tendsto (fun m : ℕ => (1-E m (D m)) ^ ((m:ℝ)⁻¹)) atTop
      (𝓝 ((2:ℝ) ^ min 0 (1-a))) := by
  have hu : GapScale a (fun m => inputLog (D m)) :=
    ⟨ha,fun m => inputLog_pos (hD m).1 (hD m).2,h⟩
  have hh := clipped_rate hu
  have he (m : ℕ) : gapAt (inputLog (D m)) = D m :=
    gapAt_of_gap (hD m).1 (hD m).2
  simp only [logRate,squeeze,he] at hh
  have hv := (gain_tendsto hD hh).rexp
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),mul_comm,
    min_mul_of_nonneg _ _ logTwo.le,zero_mul]
  apply hv.congr'
  exact Eventually.of_forall fun m =>
    (by simp only [Real.rpow_def_of_pos (sub_pos.mpr
      (error_pos_lt m (hD m).1 (hD m).2).2), div_eq_mul_inv])


private theorem inputLog_ge (hd : 0 < t) (h1 : t < 1) : t ≤ inputLog t := by
  rw [inputLog,Real.log_div (by positivity) (sub_pos.mpr h1).ne']
  linarith [Real.log_nonneg (show 1 ≤ 1 + t by linarith),
    Real.log_le_sub_one_of_pos (sub_pos.mpr h1)]

private theorem reference_strict (ha : 1 ≤ a) (hb : 0 ≤ b) (hba : b < a) :
    (1-a)*Real.log 2 < liminf (logRate (referenceGap b)) atTop := by
  have he : liminf (logRate (referenceGap b)) atTop = Real.log 2 * lowerCurve b := by
    unfold lowerCurve
    rw [mul_div_cancel₀ _ logTwo.ne']
  rw [he]
  rcases lt_or_ge b 1 with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) logTwo.le).trans_lt
      (mul_pos logTwo (lowerCurve_pos hb h))
  · rw [(curves_threshold h).1,mul_comm (Real.log 2)]
    exact mul_lt_mul_of_pos_right (by linarith) logTwo

/-- Converse to the threshold law, without assuming that the input
sequence has an exponential rate. -/
theorem exponent_of_output (hD : ∀ m, D m ∈ Ioo (0:ℝ) 1) (ha : 1 ≤ a)
    (h : Tendsto (fun m : ℕ => Real.log (-Real.log (E m (D m))) / m) atTop
      (𝓝 ((1-a)*Real.log 2))) :
    Tendsto (fun m : ℕ => Real.log (D m) / m) atTop (𝓝 (-a * Real.log 2)) := by
  have h₀ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) logTwo.le
  apply tendsto_order.mpr
  constructor
  · intro x hx
    have hc := (tendsto_const_nhds (x := (0:ℝ))).min h
    rw [min_eq_right h₀] at hc
    have he := gain_tendsto hD hc
    have hz : Tendsto (fun m : ℕ => Real.log 2 / m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hl := (he.sub hz).sub_const (Real.log 2)
    rw [sub_zero,show (1-a)*Real.log 2 - Real.log 2 = -a*Real.log 2 by ring] at hl
    filter_upwards [hl.eventually_const_lt hx,eventually_gt_atTop (0:ℕ)] with m hm hm'
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hm'
    obtain ⟨hd,h1⟩ := hD m
    have hlog := Real.log_le_log (sub_pos.mpr (error_pos_lt m hd h1).2) (gain_upper m hd h1)
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_mul (by positivity)
      hd.ne'] at hlog
    apply hm.trans_le
    field_simp
    linarith
  · intro x hx
    have hba : max 0 (-x / Real.log 2) < a :=
      max_lt (zero_lt_one.trans_le ha) ((div_lt_iff₀ logTwo).mpr (by linarith))
    obtain ⟨b,hb,hb'⟩ := exists_between hba
    obtain ⟨hb₀,hbx⟩ := max_lt_iff.mp hb
    have hv := reference_scale hb₀.le
    obtain ⟨y,hy,hy'⟩ := exists_between (reference_strict ha hb₀.le hb')
    have he := (le_liminf_iff hv.above.isCoboundedUnder_ge hv.below).mp le_rfl y hy'
    filter_upwards [he,h.eventually_lt_const hy,eventually_gt_atTop (0:ℕ)] with m hg hf hm
    have hmp : 0 < (m:ℝ) := by exact_mod_cast hm
    have hcmp : Real.log (-Real.log (E m (D m))) <
        Real.log (squeeze m (referenceGap b m)) :=
      (div_lt_div_iff_of_pos_right hmp).mp (hf.trans hg)
    obtain ⟨hd,h1⟩ := hD m
    have hlog : squeeze m (inputLog (D m)) < squeeze m (referenceGap b m) := by
      rw [← Real.log_lt_log_iff (squeeze_pos m (inputLog_pos hd h1)) (squeeze_pos m (hv.pos m))]
      unfold squeeze inputLog
      rw [gapAt_of_gap hd h1]
      exact hcmp
    have ht : inputLog (D m) < referenceGap b m :=
      lt_of_not_ge fun hn => hlog.not_ge (squeeze_mono m (hv.pos _) hn)
    have hlt := Real.log_lt_log hd ((inputLog_ge hd h1).trans_lt ht)
    rw [referenceGap,Real.log_exp] at hlt
    have hu : -b * Real.log 2 < x := by
      apply (div_lt_iff₀ logTwo).mp at hbx
      linarith
    exact (div_lt_iff₀ hmp).mpr (hlt.trans (mul_lt_mul_of_pos_right hu hmp))

/-- Characterization of all input sequences in and below the transition. -/
theorem threshold_iff (hD : ∀ m, D m ∈ Ioo (0:ℝ) 1) (ha : 1 ≤ a) :
    Tendsto (fun m : ℕ => Real.log (-Real.log (E m (D m))) / m) atTop
      (𝓝 ((1-a)*Real.log 2)) ↔
    Tendsto (fun m : ℕ => Real.log (D m) / m) atTop (𝓝 (-a * Real.log 2)) := by
  refine ⟨exponent_of_output hD ha,?_⟩
  intro h
  have hs : GapScale a (fun m => inputLog (D m)) :=
    ⟨zero_le_one.trans ha,fun m => inputLog_pos (hD m).1 (hD m).2,
      inputLog_scale hD (zero_lt_one.trans_le ha) h⟩
  have he (m : ℕ) : gapAt (inputLog (D m)) = D m :=
    gapAt_of_gap (hD m).1 (hD m).2
  exact (hs.threshold ha).congr fun m => by simp only [logRate,squeeze,he]


/-- Every prescribed interior error is achieved by the error curve.
This asserts existence of a gap, not attainment of the polynomial infimum. -/
theorem exists_gap_at_error (m : ℕ) (he : 0 < ε) (he' : ε < 1) :
    ∃ δ ∈ Ioo (0:ℝ) 1, E m δ = ε := by
  let t := -Real.log ε
  have ht : 0 < t := neg_pos.mpr (Real.log_neg he he')
  let x := t / 2^m
  have hx : 0 < x := by unfold x; positivity
  have hxt : x ≤ t := div_le_self ht.le (one_le_pow₀ (by norm_num))
  have hg : ContinuousOn gapAt (Icc x t) := by
    unfold gapAt
    exact (Real.continuous_exp.sub continuous_const).continuousOn.div
      (Real.continuous_exp.add continuous_const).continuousOn (fun _ _ => by dsimp; positivity)
  have hcomp : ContinuousOn (E m ∘ gapAt) (Icc x t) :=
    (continuous_error m).comp hg (fun s hs => ⟨gapAt_pos (hx.trans_le hs.1),gapAt_lt_one s⟩)
  have hc : ContinuousOn (squeeze m) (Icc x t) :=
    (hcomp.log (fun s hs => (squeeze_E_pos m (hx.trans_le hs.1)).ne')).neg
  have hleft : squeeze m x ≤ t := by
    apply (squeeze_bounds m hx).2.trans
    unfold x
    rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)^m ≠ 0)]
  obtain ⟨s,hs,hval⟩ := intermediate_value_Icc hxt hc
    (show t ∈ Icc (squeeze m x) (squeeze m t) from ⟨hleft,(squeeze_bounds m ht).1⟩)
  have hs' := hx.trans_le hs.1
  refine ⟨gapAt s,⟨gapAt_pos hs',gapAt_lt_one s⟩,?_⟩
  have hlog : Real.log (E m (gapAt s)) = Real.log ε := neg_injective hval
  exact (Real.exp_log (squeeze_E_pos m hs')).symm.trans
    ((congrArg Real.exp hlog).trans (Real.exp_log he))

/-- In particular at a = 1 the error itself can follow any prescribed
trajectory in (0,1) for which log(-log ε_m) = o(m). -/
theorem realize_trajectory {e : ℕ → ℝ} (he : ∀ m, e m ∈ Ioo (0:ℝ) 1) (ha : 1 ≤ a)
    (h : Tendsto (fun m : ℕ => Real.log (-Real.log (e m)) / m) atTop
      (𝓝 ((1-a)*Real.log 2))) :
    ∃ D : ℕ → ℝ, (∀ m, D m ∈ Ioo (0:ℝ) 1) ∧ (∀ m, E m (D m) = e m) ∧
      Tendsto (fun m : ℕ => Real.log (D m) / m) atTop (𝓝 (-a * Real.log 2)) := by
  choose D hD hv using fun m => exists_gap_at_error m (he m).1 (he m).2
  refine ⟨D,hD,hv,(threshold_iff hD ha).mp ?_⟩
  simpa only [hv] using h

end SignBudget.Rate
