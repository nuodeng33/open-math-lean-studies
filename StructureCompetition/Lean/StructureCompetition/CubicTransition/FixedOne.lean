module

public import StructureCompetition.CubicTransition.FixedTangent
public import StructureCompetition.CubicTransition.IntegralsConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Fixed-fold integrals as the spectral fold tends to one

For a fixed pair of positive lengths the first derivative of the
weighted objective at ζ=1 gives strict feasibility near one. Only
this fixed pair is differentiated. The upper bound is uniform over
all pairs by the tangent inequality.
-/

@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set MeasureTheory Spacing

variable {t x h a b : ℝ}

private lemma affine_power_deriv (ht : 1 ≤ t) (a : ℝ) :
    HasDerivAt (fun ζ : ℝ => (ζ + (1-ζ)*a)^t) ((1-a)*t) 1 := by
  have h := ((hasDerivAt_id' (1:ℝ)).add
    (((hasDerivAt_id' (1:ℝ)).const_sub 1).mul_const a)).rpow_const (p := t) (.inr ht)
  simp only [Pi.add_apply,sub_self,zero_mul,add_zero,Real.one_rpow,mul_one,neg_mul,one_mul,
    ← sub_eq_add_neg] at h
  exact h

private lemma weighted_affine_first_order (ht : 1 ≤ t) (h : x*a+(1-x)*b < 1) :
    ∀ᶠ ζ : ℝ in 𝓝[<] 1, x*(ζ+(1-ζ)*a)^t + (1-x)*(ζ+(1-ζ)*b)^t < 1 := by
  let F := fun ζ : ℝ => x*(ζ+(1-ζ)*a)^t + (1-x)*(ζ+(1-ζ)*b)^t
  have hd : HasDerivAt F (t*(1-(x*a+(1-x)*b))) 1 := by
    rw [show t*(1-(x*a+(1-x)*b)) = x*((1-a)*t) + (1-x)*((1-b)*t) by ring]
    exact ((affine_power_deriv ht a).const_mul x).add ((affine_power_deriv ht b).const_mul (1-x))
  have hF : F 1 = 1 := by simp [F]
  have hp := mul_pos (by linarith : 0 < t) (sub_pos.mpr h)
  have hl := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsLT_le_nhdsNE 1)
  filter_upwards [hl.eventually_const_lt hp, self_mem_nhdsWithin] with ζ hz hζ
  rw [slope_def_field, hF] at hz
  rcases div_pos_iff.mp hz with ha|hb
  · exact ((sub_neg.mpr (show ζ < 1 from hζ)).not_gt ha.2).elim
  exact sub_neg.mp hb.1

private lemma eventually_fold_left :
    ∀ᶠ ζ in 𝓝[<] (1:ℝ), ζ ∈ Ico (0:ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)]
    with ζ hζ hp
  exact ⟨le_of_lt hp,hζ⟩

theorem fixedH_divided_strict (ht : 1 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (hh : 0 < h)
    (hlt : h < (criticalM t x ^ (t+1))⁻¹) :
    ∀ᶠ ζ in 𝓝[<] (1:ℝ), h < fixedH t ζ x / fixedCap t ζ := by
  have hp := Real.rpow_pos_of_pos hh (1/t)
  have hB := (fixed_weight_threshold ht hx hh.le).2.mpr hlt
  obtain ⟨u,v,hu,hv,he,hval⟩ := critical_weight_slack ht hx zero_lt_one
    (C := 1 / h^(1/t)) (by rw [Real.one_rpow,mul_one,lt_div_iff₀ hp]; exact hB)
  have hval' : x*(h^(1/t)*u^(-(1/t))) + (1-x)*(h^(1/t)*v^(-(1/t))) < 1 := by
    linarith only [(lt_div_iff₀ hp).mp hval]
  have hmem : u ∈ Ioo (0:ℝ) 1 := ⟨hu, by linarith⟩
  filter_upwards [eventually_fold_left, weighted_affine_first_order ht hval'] with ζ hζ hm
  have hcap := fixedCap_pos t hζ
  apply (lt_div_iff₀' hcap).mpr
  apply fixedH_gt_of_strict ht hζ hx (mul_pos hcap hh).le hmem
  rw [fixedObjective, show 1-u = v by linarith, fixed_term_divided ht hζ hh.le hu,
    fixed_term_divided ht hζ hh.le hv]
  exact hm

/-- Pointwise profile limit on the whole closed unit interval. -/
theorem fixedH_limit_one (ht : 1 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) :
    Tendsto (fun ζ => fixedH t ζ x / (1-ζ)^t) (𝓝[<] (1:ℝ))
      (𝓝 ((criticalM t x ^ (t+1))⁻¹)) := by
  have hp := inv_pos.mpr (Real.rpow_pos_of_pos (criticalM_pos ht hx) (t+1))
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨h,hh,hh'⟩ := exists_between (max_lt ha hp)
    obtain ⟨hl,hu⟩ := max_lt_iff.mp hh
    exact (fixedH_divided_strict ht hx hu hh').mono fun _ H => hl.trans H
  · intro a ha
    exact eventually_fold_left.mono fun _ hz => (fixedH_divided_upper ht hz hx).trans_lt ha

/-- The ratio J_t(ζ)/(1-ζ)^t tends to I_t. This is a limit of
constants after the fixed-height asymptotic theorem. -/
theorem fixedJ_limit_one (ht : 1 ≤ t) :
    Tendsto (fun ζ => fixedJ t ζ / (1-ζ)^t) (𝓝[<] (1:ℝ)) (𝓝 (criticalI t)) := by
  have hlim := unit_integral_limit (l := 𝓝[<] (1:ℝ))
    (F := fun ζ x => fixedH t ζ x / (1-ζ)^t) (f := fun x => (criticalM t x ^ (t+1))⁻¹)
    1 (eventually_fold_left.mono fun ζ hζ => (fixedH_positive ht hζ).cont.div_const _) (by
      filter_upwards [eventually_fold_left] with ζ hζ x hx
      have hp : 0 < (1-ζ)^t := fixedCap_pos t hζ
      rw [abs_of_pos (div_pos (fixedH_pos ht hζ hx) hp),div_le_one hp]
      exact (fixedH_bounds ht hζ hx).2) (fun _ hx => fixedH_limit_one ht hx)
  apply hlim.congr'
  exact Eventually.of_forall fun _ => intervalIntegral.integral_div _ _

theorem fixedJ_asymptotic_one (ht : 1 ≤ t) :
    Tendsto (fun ζ => fixedJ t ζ / ((1-ζ)^t * criticalI t)) (𝓝[<] (1:ℝ)) (𝓝 1) := by
  have h := (fixedJ_limit_one ht).div_const (criticalI t)
  rw [div_self (criticalI_pos ht).ne'] at h
  exact h.congr' (Eventually.of_forall fun _ => div_div _ _ _)

end StructureCompetition.CubicTransition
