module

public import MAISSelectionNormalizedFlow

@[expose] public section

/-! The loss quotient tends uniformly to the first variation on the Euclidean
unit sphere. In particular a collapsing trajectory has a limiting normalized
correct-label correlation, even when the direction itself has not converged. -/

open scoped BigOperators Topology
open Filter Set MeasureTheory MAIS.Decay MAIS.SelectionRadial MAIS.SelectionVariance
  MAIS.SelectionEnergy MAIS.SelectionNormalizedFlow

namespace MAIS.SelectionScaleGap

noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [Group G]

theorem continuous_tableVariance :
    Continuous (fun q : Params I G × ℝ => tableVariance q.1 q.2) := by
  have hZ (a b c : G) : Continuous (fun p : Params I G => rawLogits p a b c) := by
    unfold rawLogits networkLogits
    fun_prop
  have hExp (a b c : G) : Continuous (fun q : Params I G × ℝ =>
      Real.exp (q.2 * rawLogits q.1 a b c)) := by fun_prop
  have hExpPos (a b : G) (q : Params I G × ℝ) :
      0 < ∑ c, Real.exp (q.2 * rawLogits q.1 a b c) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hDen (a b : G) : Continuous (fun q : Params I G × ℝ =>
      ∑ c, Real.exp (q.2 * rawLogits q.1 a b c)) :=
    continuous_finsetSum _ (fun c _ => hExp a b c)
  have hMean (a b : G) : Continuous (fun q : Params I G × ℝ =>
      tiltedMean (rawLogits q.1 a b) q.2) := by
    unfold tiltedMean
    refine Continuous.div ?_ (hDen a b) (fun q => (hExpPos a b q).ne')
    exact continuous_finsetSum _ (fun c _ =>
      ((hZ a b c).comp continuous_fst).mul (hExp a b c))
  have hVar (a b : G) : Continuous (fun q : Params I G × ℝ =>
      tiltedVariance (rawLogits q.1 a b) q.2) := by
    unfold tiltedVariance expSum
    refine Continuous.div ?_ (hDen a b) (fun q => (hExpPos a b q).ne')
    exact continuous_finsetSum _ (fun c _ =>
      (hExp a b c).mul ((((hZ a b c).comp continuous_fst).sub (hMean a b)).pow 2))
  unfold tableVariance tableMean
  exact (continuous_finsetSum _ (fun a _ =>
      continuous_finsetSum _ (fun b _ => hVar a b))).div_const _

/-- Uniform error for the normalized loss quotient at small positive scale. -/
theorem exists_lossQuotient_error (rate : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (p : Params I G) (s : ℝ), ‖p‖ ≤ 1 → 0 < s → s ≤ 1 →
      |lossQuotient rate p s - (rate * normSq p - networkCorrelation p.1 p.2.1 p.2.2)| ≤ K * s := by
  let S : Set (Params I G × ℝ) := Metric.closedBall (0 : Params I G) 1 ×ˢ Icc 0 1
  have hc : IsCompact S := (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hc.bddAbove_image (continuous_tableVariance (I := I) (G := G)).continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro p s hp hs hs1
  let F := logitScaleObjective rate p.1 p.2.1 p.2.2
  let D := logitSlope rate p
  have hF (t : ℝ) : HasDerivAt F (D t) t := hasDerivAt_logitScale rate p t
  have hD (t : ℝ) : HasDerivAt D (tableVariance p t) t := hasDerivAt_logitSlope rate p t
  obtain ⟨u, hu, huEq⟩ := exists_deriv_eq_slope F hs
    (fun t _ => (hF t).continuousAt.continuousWithinAt)
    (fun t _ => (hF t).differentiableAt.differentiableWithinAt)
  obtain ⟨v, hv, hvEq⟩ := exists_deriv_eq_slope D hu.1
    (fun t _ => (hD t).continuousAt.continuousWithinAt)
    (fun t _ => (hD t).differentiableAt.differentiableWithinAt)
  rw [(hF u).deriv, sub_zero] at huEq
  rw [(hD v).deriv, sub_zero] at hvEq
  have hSlope : D 0 = rate * normSq p - networkCorrelation p.1 p.2.1 p.2.2 :=
    (hF 0).unique (hasDerivAt_logitScaleObjective rate p.1 p.2.1 p.2.2)
  have hNonneg : 0 ≤ tableVariance p v := by
    unfold tableVariance tableMean
    exact div_nonneg (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      tiltedVariance_nonneg _ _) (sq_nonneg _)
  have hUpper : tableVariance p v ≤ C :=
    hC ⟨(p,v), ⟨by simpa [Metric.mem_closedBall] using hp,
      ⟨hv.1.le, (hv.2.trans hu.2).le.trans hs1⟩⟩, rfl⟩
  change |(F s - F 0) / s - (rate * normSq p - _)| ≤ _
  rw [← huEq, ← hSlope, ← (eq_div_iff hu.1.ne').mp hvEq, abs_of_nonneg (mul_nonneg hNonneg hu.1.le)]
  exact mul_le_mul (hUpper.trans (le_max_left _ _)) hu.2.le hu.1.le (le_max_right _ _)

/-- On a positive-radius trajectory collapsing to zero, the correlation of its
normalized parameters has a limit, bounded above by the decay rate. -/
theorem correlation_tendsto_of_zero_limit (rate T : ℝ) (p v : ℝ → Params I G)
    (hp : ContinuousOn p (Ici T)) (hzero : Tendsto p atTop (𝓝 0))
    (hpos : ∀ t ∈ Ici T, 0 < normSq (p t))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hflow : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t))
    (hFTC : ∀ a b : ℝ, T ≤ a → a ≤ b → (∫ t in a..b, v t) = p b - p a) :
    ∃ c ≤ rate, Tendsto (fun t => networkCorrelation (direction (p t)).1
      (direction (p t)).2.1 (direction (p t)).2.2) atTop (𝓝 c) ∧
      Tendsto (fun t => energyGap rate (p t)) atTop (𝓝 (rate-c)) := by
  obtain ⟨hn, hanti⟩ := energyGap_antitone_of_zero_limit rate T p v hp hzero hpos hvel hflow hFTC
  let E (t : ℝ) := energyGap rate (p (max T t))
  have hEbound : BddBelow (range E) := by
    refine ⟨0, ?_⟩
    rintro y ⟨t, rfl⟩
    exact hn (max T t) (show T ≤ max T t from le_max_left T t)
  have hEanti : Antitone E := fun a b hab =>
    hanti (a := max T a) (b := max T b) (mem_Ici.mpr (le_max_left T a))
      (mem_Ici.mpr (le_max_left T b)) (max_le_max_left T hab)
  have hEt : Tendsto (fun t => energyGap rate (p t)) atTop (𝓝 (⨅ t, E t)) := by
    apply (tendsto_atTop_ciInf hEanti hEbound).congr'
    filter_upwards [eventually_ge_atTop T] with t ht
    simp [E, max_eq_right ht]
  have hInf : 0 ≤ ⨅ t, E t := le_ciInf fun t =>
    hn (max T t) (show T ≤ max T t from le_max_left T t)
  refine ⟨rate - (⨅ t, E t), sub_le_self _ hInf, ?_, ?_⟩
  swap
  · simpa only [sub_sub_cancel] using hEt
  have hs : Tendsto (fun t => normSq (p t)) atTop (𝓝 0) := by
    have hc : Continuous (normSq : Params I G → ℝ) := by
      unfold normSq networkSqNorm parameterSqNorm sqNorm
      fun_prop
    simpa [normSq, networkSqNorm, parameterSqNorm, sqNorm, Function.comp_def] using (hc.tendsto 0).comp hzero
  obtain ⟨K, hK, hErr⟩ := exists_lossQuotient_error (I := I) (G := G) rate
  let f (t : ℝ) := networkCorrelation (direction (p t)).1 (direction (p t)).2.1 (direction (p t)).2.2
  have hError : ∀ᶠ t in atTop, |f t - (rate - energyGap rate (p t))| ≤ K * normSq (p t) := by
    filter_upwards [eventually_ge_atTop T, hs.eventually (gt_mem_nhds zero_lt_one)] with t ht hsmall
    have hh := hpos t ht
    have hUnit := normSq_direction hh
    have hb : ‖direction (p t)‖ ≤ 1 := by
      have h := norm_sq_le_normSq (direction (p t))
      rw [hUnit] at h
      nlinarith [norm_nonneg (direction (p t))]
    have h := hErr (direction (p t)) (normSq (p t)) hb hh hsmall.le
    rw [lossQuotient_direction rate (p t) hh, hUnit, mul_one] at h
    rw [show f t - (rate - energyGap rate (p t)) = energyGap rate (p t) - (rate - f t) by ring]
    exact h
  have hClose : Tendsto (fun t => f t - (rate - energyGap rate (p t))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' hError
    simpa using hs.const_mul K
  have hTarget := tendsto_const_nhds (x := rate) |>.sub hEt
  convert hClose.add hTarget using 1
  · funext t; simp [f]
  · simp

/-- At positive scale the quotient derivative is half a variance at an
intermediate tilt. This is Cauchy's mean value theorem with denominator s². -/
theorem scaleDerivative_eq_half_variance (rate : ℝ) (p : Params I G) {s : ℝ} (hs : 0 < s) :
    ∃ u ∈ Ioo 0 s, deriv (lossQuotient rate p) s = tableVariance p u / 2 := by
  let F := logitScaleObjective rate p.1 p.2.1 p.2.2
  let D := logitSlope rate p
  let H (t : ℝ) := t * D t - (F t - F 0)
  have hF (t : ℝ) : HasDerivAt F (D t) t := hasDerivAt_logitScale rate p t
  have hH (t : ℝ) : HasDerivAt H (t * tableVariance p t) t := by
    have h1 : HasDerivAt D (tableVariance p t) t := hasDerivAt_logitSlope rate p t
    have h := ((hasDerivAt_id t).mul h1).sub ((hF t).sub_const (F 0))
    convert h using 1
    · funext u
      rfl
    · simp
  have hSq (t : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  obtain ⟨u, hu, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope H (fun t => t * tableVariance p t) hs
    (fun t _ => (hH t).continuousAt.continuousWithinAt) (fun t _ => hH t)
    (fun t : ℝ => t ^ 2) (fun t => 2 * t)
    (fun t _ => (hSq t).continuousAt.continuousWithinAt) (fun t _ => hSq t)
  have hcross : s ^ 2 * tableVariance p u = 2 * H s := by
    apply mul_left_cancel₀ hu.1.ne'
    calc
      _ = (s ^ 2 - (0 : ℝ) ^ 2) * (u * tableVariance p u) := by ring
      _ = (H s - H 0) * (2 * u) := heq
      _ = _ := by simp [H]; ring
  have hquo := ((hF s).sub_const (F 0)).div (hasDerivAt_id s) hs.ne'
  refine ⟨u, hu, ?_⟩
  change deriv ((fun t => F t - F 0) / id) s = _
  rw [hquo.deriv]
  simp only [id_eq, mul_one]
  rw [mul_comm (D s) s]
  change H s / s ^ 2 = tableVariance p u / 2
  field_simp [hs.ne']
  linarith

/-- Any nonzero centered entry gives strictly positive tilted table variance. -/
theorem tableVariance_pos_of_centered_ne_zero (p : Params I G) (t : ℝ)
    (hrow : ∃ a b c : G, center (rawLogits p a b) c ≠ 0) : 0 < tableVariance p t := by
  obtain ⟨a,b,d,hab⟩ := hrow
  let z := rawLogits p a b
  have hwit : ∃ c, z c ≠ tiltedMean z t := by
    by_contra! hconst
    apply hab
    have hZ : z = fun _ => tiltedMean z t := funext hconst
    change center z d = 0
    rw [hZ]
    have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [MAIS.Decay.center, MAIS.Decay.mean, Finset.sum_const, hG]
  obtain ⟨c,hc⟩ := hwit
  have hvar : 0 < tiltedVariance z t := by
    unfold tiltedVariance expSum
    apply div_pos _ (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)
    exact Finset.sum_pos' (fun d _ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
      ⟨c, Finset.mem_univ c, mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hc))⟩
  have hrowPos : 0 < ∑ b', tiltedVariance (rawLogits p a b') t :=
    Finset.sum_pos' (fun _ _ => tiltedVariance_nonneg _ _) ⟨b, Finset.mem_univ b, hvar⟩
  unfold tableVariance tableMean
  apply div_pos _ (sq_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos))
  exact Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => tiltedVariance_nonneg _ _)
    ⟨a, Finset.mem_univ a, hrowPos⟩

theorem tableVariance_pos_of_correlation_ne_zero (p : Params I G) (t : ℝ)
    (h : networkCorrelation p.1 p.2.1 p.2.2 ≠ 0) : 0 < tableVariance p t := by
  apply tableVariance_pos_of_centered_ne_zero
  by_contra! hZ
  apply h
  rw [network_correlation_eq_centered_logits]
  change (∑ a, ∑ b, center (rawLogits p a b) (a*b)) / (Fintype.card G : ℝ)^2 = 0
  simp [hZ]

set_option maxHeartbeats 900000 in
/-- Uniform reciprocal-clock coefficients on a bounded parameter set with a
positive correlation floor. -/
theorem scaleDerivative_bounds (rate k : ℝ) (hk : 0 < k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (p : Params I G) (s : ℝ), ‖p‖ ≤ 1 →
      k ≤ networkCorrelation p.1 p.2.1 p.2.2 → 0 < s → s ≤ 1 →
      c ≤ deriv (lossQuotient rate p) s ∧ deriv (lossQuotient rate p) s ≤ C := by
  let corr (p : Params I G) := networkCorrelation p.1 p.2.1 p.2.2
  have hCorr : Continuous corr := by
    have he (p : Params I G) : corr p = -logitSlope 0 p 0 := by
      have h := (hasDerivAt_logitScale 0 p 0).unique
        (hasDerivAt_logitScaleObjective 0 p.1 p.2.1 p.2.2)
      dsimp [corr]
      linarith
    have hf : corr = fun p => -logitSlope 0 p 0 := funext he
    rw [hf]
    exact (continuous_logitSlope 0 0).neg
  let S : Set (Params I G × ℝ) :=
    (Metric.closedBall (0 : Params I G) 1 ∩ {p | k ≤ corr p}) ×ˢ Icc 0 1
  have hS : IsCompact S := ((isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const hCorr)).prod isCompact_Icc
  by_cases hn : S.Nonempty
  · obtain ⟨lo, hlo, hmin⟩ := hS.exists_isMinOn hn continuous_tableVariance.continuousOn
    obtain ⟨hi, hhi, hmax⟩ := hS.exists_isMaxOn hn continuous_tableVariance.continuousOn
    have hl : 0 < tableVariance lo.1 lo.2 := tableVariance_pos_of_correlation_ne_zero _ _
      (hk.trans_le hlo.1.2).ne'
    have hh : 0 < tableVariance hi.1 hi.2 := tableVariance_pos_of_correlation_ne_zero _ _
      (hk.trans_le hhi.1.2).ne'
    refine ⟨tableVariance lo.1 lo.2 / 2, tableVariance hi.1 hi.2 / 2,
      half_pos hl, half_pos hh, ?_⟩
    intro p s hp hc hs hs1
    obtain ⟨u, hu, he⟩ := scaleDerivative_eq_half_variance rate p hs
    have hz : (p,u) ∈ S := ⟨⟨by simpa [Metric.mem_closedBall] using hp, hc⟩,
      ⟨hu.1.le, hu.2.le.trans hs1⟩⟩
    rw [he]
    have hlo' : tableVariance lo.1 lo.2 ≤ tableVariance p u := isMinOn_iff.mp hmin (p,u) hz
    have hhi' : tableVariance p u ≤ tableVariance hi.1 hi.2 := isMaxOn_iff.mp hmax (p,u) hz
    exact ⟨div_le_div_of_nonneg_right hlo' (by norm_num),
      div_le_div_of_nonneg_right hhi' (by norm_num)⟩
  · refine ⟨1,1,one_pos,one_pos, ?_⟩
    intro p s hp hc hs hs1
    exact (hn ⟨(p,s), ⟨⟨by simpa [Metric.mem_closedBall] using hp, hc⟩, ⟨hs.le, hs1⟩⟩⟩).elim

#print axioms exists_lossQuotient_error
#print axioms correlation_tendsto_of_zero_limit
#print axioms scaleDerivative_eq_half_variance
#print axioms scaleDerivative_bounds

end
end MAIS.SelectionScaleGap
