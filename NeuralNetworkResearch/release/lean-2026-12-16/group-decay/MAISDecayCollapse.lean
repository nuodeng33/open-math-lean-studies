import MAISDecayCurve
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Global collapse for every complete Clarke trajectory of the original
energy. In particular no differentiability of the chosen trajectory across
chamber walls, no energy chain rule and no uniform Hessian bound are used. -/
namespace MAIS.Decay
noncomputable section
open Filter Topology Set

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
variable {rate : ℝ} {x v : ℝ → Weights ι G}

open private MAIS.Decay.continuous_networkSqNorm MAIS.Decay.constantWeights
  MAIS.Decay.weights_mem_box_of_sqNorm_le from MAISDecayObjective

omit [Group G] in
theorem sizeSq_nonneg (y : Weights ι G) : 0 ≤ sizeSq y := by
  unfold sizeSq networkSqNorm parameterSqNorm sqNorm
  exact Finset.sum_nonneg fun _ _ => add_nonneg
    (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [Group G] in
theorem sizeSq_continuous : Continuous (sizeSq (ι := ι) (G := G)) :=
  MAIS.Decay.continuous_networkSqNorm

private theorem radialPair_rate [Nonempty ι] (rate : ℝ) (y : Weights ι G) :
    2 * (rate - decayThreshold G) * sizeSq y ≤ radialPair rate y := by
  have h := decayObjective_lower_bound rate (decayThreshold G) y.1 y.2.1 y.2.2
    ((network_bound_iff _).2 ((decayThreshold_le_iff_single_bound _).1 le_rfl) _ _ _)
  apply le_trans _ (radialPair_energy_bound rate y)
  unfold energy sizeSq
  linarith only [h]

variable [Nonempty ι]

/-- Integrate the radial differential inequality with its exact exponential
factor. The norm in this statement is the counting-measure parameter ℓ² norm. -/
theorem IsClarkeFlow.exponential (h : IsClarkeFlow rate x v) {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (sizeSq (x t)) ≤
      Real.sqrt (sizeSq (x 0)) * Real.exp (-2 * (rate-decayThreshold G) * t) := by
  let c := 4 * (rate-decayThreshold G)
  have H : AntitoneOn (fun s => sizeSq (x s) * Real.exp (c*s)) (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s =>
      (-2*radialPair rate (x s))*Real.exp (c*s) + sizeSq (x s)*(Real.exp (c*s)*c))
      (convex_Ici _) ((sizeSq_continuous.comp_continuousOn h.cont).mul
        (show Continuous (fun s => Real.exp (c*s)) by fun_prop).continuousOn)
    · intro s hs
      rw [interior_Ici] at hs
      have he : HasDerivAt (fun z => Real.exp (c*z)) (Real.exp (c*s)*c) s := by
        simpa using ((hasDerivAt_id s).const_mul c).exp
      exact ((h.squared_deriv hs).mul he).hasDerivWithinAt
    · intro s _
      have he := mul_le_mul_of_nonneg_right (radialPair_rate rate (x s)) (Real.exp_pos (c*s)).le
      unfold c at *
      linarith only [he]
  have hbound := H (left_mem_Ici (a := (0:ℝ))) ht ht
  simp only [mul_zero, Real.exp_zero, mul_one] at hbound
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (sizeSq_nonneg _), mul_pow, Real.sq_sqrt (sizeSq_nonneg _),
    pow_two, ← Real.exp_add, show -2 * (rate-decayThreshold G)*t +
    -2 * (rate-decayThreshold G)*t = -(c*t) by unfold c; ring, Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr hbound

theorem IsClarkeFlow.antitone (h : IsClarkeFlow rate x v) (hc : decayThreshold G ≤ rate) :
    AntitoneOn (fun t => sizeSq (x t)) (Ici 0) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => -2 * radialPair rate (x t))
    (convex_Ici _) (sizeSq_continuous.comp_continuousOn h.cont)
  · intro t ht
    rw [interior_Ici] at ht
    exact (h.squared_deriv ht).hasDerivWithinAt
  · intro t _
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (le_trans (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hc)) (sizeSq_nonneg _))
        (radialPair_rate rate (x t)))

variable [Nontrivial G]

private theorem IsClarkeFlow.below (h : IsClarkeFlow rate x v) (hc : decayThreshold G ≤ rate)
    {ε : ℝ} (hε : 0 < ε) : ∃ t, 0 ≤ t ∧ sizeSq (x t) < ε := by
  by_contra! hn
  let K := {y : Weights ι G | ε ≤ sizeSq y ∧ sizeSq y ≤ sizeSq (x 0)}
  have hk : IsCompact K := by
    let R := sizeSq (x 0)
    have hbox : IsCompact (Icc (MAIS.Decay.constantWeights (ι := ι) (G := G) (-Real.sqrt R))
        (MAIS.Decay.constantWeights (Real.sqrt R))) := isCompact_Icc
    apply hbox.of_isClosed_subset
      ((isClosed_le continuous_const sizeSq_continuous).inter
        (isClosed_le sizeSq_continuous continuous_const))
    exact fun y hy => MAIS.Decay.weights_mem_box_of_sqNorm_le (sizeSq_nonneg _) y hy.2
  have hm (t : ℝ) (ht : 0 ≤ t) : x t ∈ K :=
    ⟨hn t ht, h.antitone hc (left_mem_Ici (a := (0:ℝ))) ht ht⟩
  obtain ⟨y, hy, hmin⟩ := hk.exists_isMinOn ⟨x 0, hm 0 le_rfl⟩
    (radialPair_continuous rate).continuousOn
  have hny : y ≠ 0 := by
    intro h0
    have hp := hε.trans_le hy.1
    simp [h0, sizeSq, networkSqNorm, parameterSqNorm, sqNorm] at hp
  have hp := radialPair_strict hc y hny
  have H : AntitoneOn (fun t => sizeSq (x t) + 2 * radialPair rate y * t) (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t =>
      -2 * radialPair rate (x t) + 2 * radialPair rate y) (convex_Ici _)
      ((sizeSq_continuous.comp_continuousOn h.cont).add (continuous_const.mul continuous_id).continuousOn)
    · intro t ht
      rw [interior_Ici] at ht
      have hd : HasDerivAt (fun s => 2 * radialPair rate y * s) (2 * radialPair rate y) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * radialPair rate y)
      exact ((h.squared_deriv ht).add hd).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have he : radialPair rate y ≤ radialPair rate (x t) := hmin (hm t (le_of_lt ht))
      linarith only [he]
  let T := (sizeSq (x 0)+1) / (2 * radialPair rate y)
  have h0 := sizeSq_nonneg (x 0)
  have ht : 0 ≤ T := by unfold T; positivity
  have he : 2 * radialPair rate y * T = sizeSq (x 0)+1 :=
    mul_div_cancel₀ _ (by positivity)
  have hh := H (left_mem_Ici (a := (0:ℝ))) ht ht
  linarith only [hh, he, sizeSq_nonneg (x T)]

/-- Every complete trajectory at or above the threshold collapses, including
the case where the exponential estimate alone would merely give boundedness. -/
theorem IsClarkeFlow.collapse (h : IsClarkeFlow rate x v) (hc : decayThreshold G ≤ rate) :
    Tendsto (fun t => Real.sqrt (sizeSq (x t))) atTop (𝓝 0) := by
  have H : Tendsto (fun t => sizeSq (x t)) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro ε he
      exact Eventually.of_forall fun _ => he.trans_le (sizeSq_nonneg _)
    · intro ε he
      obtain ⟨t, ht, hε⟩ := h.below hc he
      filter_upwards [eventually_ge_atTop t] with s hs
      exact (h.antitone hc ht (ht.trans hs) hs).trans_lt hε
  simpa using H.sqrt

#print axioms IsClarkeFlow.exponential
#print axioms IsClarkeFlow.antitone
#print axioms IsClarkeFlow.collapse
end
end MAIS.Decay
