module

public import StructureCompetition.CubicTransition.ProfilesFixed
public import StructureCompetition.CubicTransition.Allocation
public import StructureCompetition.CubicTransition.IntegralsConvergence
public import StructureCompetition.CubicTransition.IntegralsOne

/-!
# The vanishing-fold check in §2

At zero fold the outer t-th power and the inner root cancel. The
allocation theorem at exponent one then gives the exact height, and
joint continuity gives the right limit of the integral.
-/

@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set MeasureTheory Spacing

variable {t ζ x h s : ℝ}

private lemma fixedObjective_zero (ht : 1 ≤ t) (hh : 0 ≤ h) (hs : s ∈ Ioo (0:ℝ) 1)
    (x : ℝ) :
    fixedObjective t 0 x h s =
      h * (x*s^(-(1/(1:ℝ))) + (1-x)*(1-s)^(-(1/(1:ℝ)))) := by
  have hp : 0 < t := by linarith
  unfold fixedObjective fixedTerm
  rw [zero_add, zero_add, one_div, one_div, Real.rpow_inv_rpow (div_nonneg hh hs.1.le) hp.ne',
    Real.rpow_inv_rpow (div_nonneg hh (sub_nonneg.mpr hs.2.le)) hp.ne',
    inv_one, Real.rpow_neg_one, Real.rpow_neg_one]
  ring

lemma fixedH_zero_value (ht : 1 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) :
    fixedH t 0 x = (criticalM 1 x ^ (1+1:ℝ))⁻¹ := by
  have hz : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_rfl,zero_lt_one⟩
  rcases hx.1.eq_or_lt with h0|h0
  · rw [← h0, (fixedH_endpoints ht hz).1, (criticalM_endpoints (t := 1) le_rfl).1]
    simp
  rcases hx.2.eq_or_lt with h1|h1
  · rw [h1, (fixedH_endpoints ht hz).2, (criticalM_endpoints (t := 1) le_rfl).2]
    simp
  have hm := criticalM_pos (t := 1) le_rfl hx
  have hp := Real.rpow_pos_of_pos hm (1+1)
  apply Eq.symm
  apply (fixedH_unique ht hz ⟨h0,h1⟩ (inv_pos.mpr hp).le).mp
  constructor
  · obtain ⟨hu,hv,he,hval⟩ := critical_weight_optimal (t := 1) le_rfl ⟨h0,h1⟩ zero_lt_one
    generalize (1:ℝ) * x ^ criticalR 1 / criticalM 1 x = u at hu he hval
    generalize (1:ℝ) * (1-x) ^ criticalR 1 / criticalM 1 x = v at hv he hval
    have hs : u ∈ Ioo (0:ℝ) 1 := ⟨hu,by linarith⟩
    refine ⟨u, hs, ?_⟩
    rw [fixedObjective_zero ht (inv_pos.mpr hp).le hs, show 1-u = v by linarith, hval,
      div_one, Real.one_rpow, mul_one, inv_mul_cancel₀ hp.ne']
  · rintro _ ⟨s,hs,rfl⟩
    rw [fixedObjective_zero ht (inv_pos.mpr hp).le hs, one_le_inv_mul₀ hp]
    have hl := critical_weight_lower (t := 1) le_rfl hx.1 (sub_nonneg.mpr hx.2) hs.1 (sub_pos.mpr hs.2)
    rw [add_sub_cancel, Real.one_rpow, mul_one, div_one] at hl
    rw [div_one]
    exact hl

theorem fixedH_zero (ht : 1 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) :
    fixedH t 0 x = ((√x + √(1-x)) ^ 2)⁻¹ := by
  rw [fixedH_zero_value ht hx, criticalM_one, one_add_one_eq_two, Real.rpow_two]

theorem fixedJ_zero (ht : 1 ≤ t) : fixedJ t 0 = Real.pi/2 - 1 := by
  rw [← criticalI_one]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  exact fixedH_zero_value ht hx

theorem fixedJ_continuous (ht : 1 ≤ t) : ContinuousOn (fixedJ t) (Ico (0:ℝ) 1) := by
  intro ζ hζ
  have hp : ∀ᶠ z in 𝓝[Ico (0:ℝ) 1] ζ, z ∈ Ico (0:ℝ) 1 := self_mem_nhdsWithin
  apply unit_integral_limit (F := fixedH t) (f := fixedH t ζ) 1
  · exact hp.mono fun _ h => (fixedH_positive ht h).cont
  · filter_upwards [hp] with z hz x hx
    rw [abs_of_pos (fixedH_pos ht hz hx)]
    exact (fixedH_bounds ht hz hx).2.trans (Real.rpow_le_one
      (sub_nonneg.mpr hz.2.le) (sub_le_self _ hz.1) (by linarith))
  · intro x hx
    exact tendsto_fixedH ht hζ hx (tendsto_id.mono_left nhdsWithin_le_nhds)
      tendsto_const_nhds hp (Eventually.of_forall fun _ => hx)

theorem fixedJ_limit_zero (ht : 1 ≤ t) :
    Tendsto (fixedJ t) (𝓝[>] (0:ℝ)) (𝓝 (Real.pi/2 - 1)) := by
  rw [← fixedJ_zero ht]
  apply (fixedJ_continuous ht 0 ⟨le_rfl,zero_lt_one⟩).tendsto.mono_left
  refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)]
    with z hz hz'
  exact ⟨le_of_lt hz,hz'⟩

end StructureCompetition.CubicTransition
