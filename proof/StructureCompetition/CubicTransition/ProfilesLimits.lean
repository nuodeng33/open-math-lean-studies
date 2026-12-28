module

public import StructureCompetition.CubicTransition.ProfilesInverse

/-!
# Endpoint limits of the reciprocal integral

The bounds are uniform in x, including the spectral endpoints.
For positive drift the integral has a finite right limit at zero.
For nonpositive drift it diverges there.
-/

@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set MeasureTheory Spacing

variable {t α c x v : ℝ}

lemma gaugeBranch_atTop (ht : 1 ≤ t) (α : ℝ) :
    Tendsto (gaugeBranch t α) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (tendsto_id (α := ℝ))
  filter_upwards [eventually_ge_atTop (-α)] with w hw
  change w ≤ gaugeBranch t α w
  rw [gaugeBranch, ite_eq_left hw]
  nlinarith [mul_nonneg (by linarith : 0 ≤ t) (show 0 ≤ w+α by linarith)]

lemma gauge_small_level (ht : 1 ≤ t) (α : ℝ) {B : ℝ} (hB : 0 < B) :
    Tendsto (fun c : ℝ => gaugeBranch t α (c ^ (1/(t+1)) * B))
      (𝓝[>] 0) (𝓝 (max (t*α) 0)) := by
  have hp : (0:ℝ) < 1/(t+1) := one_div_pos.mpr (by linarith)
  have hr : Tendsto (fun c : ℝ => c ^ (1/(t+1)) * B) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne', zero_mul] using
      (((Real.continuous_rpow_const hp.le).tendsto 0).mul_const B).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  rw [← gaugeBranch_zero ht]
  refine ((gaugeBranch_cont ht α) 0 le_rfl).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hr, ?_⟩)
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact (mul_pos (Real.rpow_pos_of_pos (show 0 < c from hc) _) hB).le

lemma gauge_large_level (ht : 1 ≤ t) (α : ℝ) :
    Tendsto (fun c : ℝ => gaugeBranch t α (c ^ (1/(t+1)))) atTop atTop :=
  (gaugeBranch_atTop ht α).comp (tendsto_rpow_atTop (one_div_pos.mpr (by linarith)))

theorem critical_total_bounds (ht : 1 ≤ t) (α : ℝ) (hc : 0 < c) :
    (gaugeBranch t α (c ^ (1/(t+1))*2))⁻¹ ≤ total (criticalG t α c) ∧
    total (criticalG t α c) ≤ (gaugeBranch t α (c ^ (1/(t+1))))⁻¹ := by
  obtain ⟨z, _, hz, he⟩ := (criticalG_positive ht α hc).mean unit_left unit_right zero_le_one
  rw [cumulative_zero, sub_zero, sub_zero] at he
  obtain ⟨hl, hu⟩ := criticalG_bounds ht α hc hz
  rw [total, eq_inv_of_mul_eq_one_left he]
  exact ⟨inv_anti₀ (criticalG_pos ht α hc hz) hu,
    inv_anti₀ (gaugeBranch_pos ht α (Real.rpow_pos_of_pos hc _)) hl⟩

theorem critical_total_small_positive (ht : 1 ≤ t) (hα : 0 < α) :
    Tendsto (fun c => total (criticalG t α c)) (𝓝[>] 0) (𝓝 (1/(t*α))) := by
  have hp : 0 < t*α := mul_pos (by linarith) hα
  have hl := gauge_small_level ht α (by norm_num : (0:ℝ) < 2)
  have hu := gauge_small_level ht α zero_lt_one
  simp only [max_eq_left hp.le, mul_one] at hl hu
  rw [one_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hl.inv₀ hp.ne') (hu.inv₀ hp.ne') ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact (critical_total_bounds ht α hc).1
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact (critical_total_bounds ht α hc).2

theorem critical_total_small_nonpos (ht : 1 ≤ t) (hα : α ≤ 0) :
    Tendsto (fun c => total (criticalG t α c)) (𝓝[>] 0) atTop := by
  have hl := gauge_small_level ht α (by norm_num : (0:ℝ) < 2)
  rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ t) hα)] at hl
  have hh : Tendsto (fun c : ℝ => gaugeBranch t α (c ^ (1/(t+1))*2))
      (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hl, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact gaugeBranch_pos ht α (mul_pos (Real.rpow_pos_of_pos (show 0 < c from hc) _) (by norm_num))
  apply tendsto_atTop_mono' _ _ (tendsto_inv_nhdsGT_zero.comp hh)
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact (critical_total_bounds ht α hc).1

theorem critical_total_large (ht : 1 ≤ t) (α : ℝ) :
    Tendsto (fun c => total (criticalG t α c)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp (gauge_large_level ht α)) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with c hc
    exact (criticalG_positive ht α hc).total_pos.le
  · filter_upwards [eventually_gt_atTop 0] with c hc
    exact (critical_total_bounds ht α hc).2

theorem critical_total_strictAnti (ht : 1 ≤ t) (α : ℝ) :
    StrictAntiOn (fun c => total (criticalG t α c)) (Ioi 0) := by
  intro c hc d hd hcd
  exact total_lt_of_strict (criticalG_positive ht α hd) (criticalG_positive ht α hc)
    (fun _ hx => criticalG_strict ht α hx hc hd hcd)

theorem critical_total_cont (ht : 1 ≤ t) (α : ℝ) :
    ContinuousOn (fun c => total (criticalG t α c)) (Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let f : Ioi (0:ℝ) → ℝ → ℝ := fun u y => (criticalG t α u.val (min 1 (max 0 y)))⁻¹
  have hm (y : ℝ) : min 1 (max 0 y) ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hf : Continuous (Function.uncurry f) := by
    have hh : Continuous (fun u : Ioi (0:ℝ) × ℝ => criticalG t α u.1.val (min 1 (max 0 u.2))) :=
      (criticalG_cont ht α).comp_continuous ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_const.min (continuous_const.max continuous_snd)))
        (fun u => ⟨u.1.property, hm _⟩)
    exact hh.inv₀ (fun u => (criticalG_pos ht α u.1.property (hm _)).ne')
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hf 0 1).congr fun _ => intervalIntegral.integral_congr ?_
  intro y hy
  rw [uIcc_of_le zero_le_one] at hy
  simp only [f, max_eq_right hy.1, min_eq_right hy.2]

end StructureCompetition.CubicTransition
