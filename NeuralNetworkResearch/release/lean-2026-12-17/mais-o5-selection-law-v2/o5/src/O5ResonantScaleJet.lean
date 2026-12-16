import Batteries.Tactic.OpenPrivate
import MAISSelectionScaleGap

/-! Exact second-order scalar expansion of the real cross-entropy
quotient and its tilt derivative, with one uniform bound on their
difference. This is Cauchy's mean value theorem on actual model rays. -/
open Filter MeasureTheory Set
open scoped Topology
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionVariance MAIS.SelectionScaleGap
open private MAIS.SelectionVariance.expSum_pos MAIS.SelectionVariance.variance_formula
  MAIS.SelectionVariance.hasDerivAt_expMul from MAISSelectionVariance

namespace MAIS.O5ResonantTaylor
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]

private def expThird (z : G → ℝ) (t : ℝ) :=
  ∑ c, z c^3 * Real.exp (t*z c)

private def varianceDerivative (z : G → ℝ) (t : ℝ) : ℝ :=
  ((expThird z t * expSum z t + expSecond z t * expFirst z t
      - (expSecond z t * expFirst z t + expFirst z t * expSecond z t)) *
      (expSum z t)^2 -
    (expSecond z t * expSum z t - expFirst z t * expFirst z t) *
      (2 * expSum z t * expFirst z t)) / ((expSum z t)^2)^2

private theorem hasDerivAt_tiltedVariance (z : G → ℝ) (t : ℝ) :
    HasDerivAt (tiltedVariance z) (varianceDerivative z t) t := by
  have hThird : HasDerivAt (expSecond z) (expThird z t) t := by
    unfold expSecond
    refine (HasDerivAt.fun_sum (u := Finset.univ) (fun c _ =>
        (MAIS.SelectionVariance.hasDerivAt_expMul (z c) t).const_mul (z c ^ 2))).congr_deriv ?_
    unfold expThird
    apply Finset.sum_congr rfl
    intro c _
    ring
  have hS := hasDerivAt_expSum z t
  have hF := hasDerivAt_expFirst z t
  have hN := (hThird.mul hS).sub (hF.mul hF)
  have hA := hN.div (hS.pow 2) (pow_ne_zero 2 (MAIS.SelectionVariance.expSum_pos z t).ne')
  refine (hA.congr_of_eventuallyEq (.of_forall fun u =>
    MAIS.SelectionVariance.variance_formula z u)).congr_deriv ?_
  unfold varianceDerivative
  simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply]
  ring

private theorem continuous_varianceDerivative :
    Continuous (fun q : (G → ℝ) × ℝ => varianceDerivative q.1 q.2) := by
  have hS : Continuous (fun q : (G → ℝ) × ℝ => expSum q.1 q.2) := by
    unfold expSum
    fun_prop
  have hF : Continuous (fun q : (G → ℝ) × ℝ => expFirst q.1 q.2) := by
    unfold expFirst
    fun_prop
  have hE : Continuous (fun q : (G → ℝ) × ℝ => expSecond q.1 q.2) := by
    unfold expSecond
    fun_prop
  have hT : Continuous (fun q : (G → ℝ) × ℝ => expThird q.1 q.2) := by
    unfold expThird
    fun_prop
  have h2 : Continuous (fun _ : (G → ℝ) × ℝ => (2 : ℝ)) := continuous_const
  have h₁ := ((hT.mul hS).add (hE.mul hF)).sub ((hE.mul hF).add (hF.mul hE))
  have h₂ := (hE.mul hS).sub (hF.mul hF)
  have hN := (h₁.mul (hS.pow 2)).sub (h₂.mul ((h2.mul hS).mul hF))
  have h := hN.div ((hS.pow 2).pow 2) (fun q =>
    pow_ne_zero 2 (pow_ne_zero 2 (MAIS.SelectionVariance.expSum_pos q.1 q.2).ne'))
  exact h

private def tableVarianceDerivative (p : Params I G) (t : ℝ) : ℝ :=
  tableMean fun a b => varianceDerivative (rawLogits p a b) t

private theorem hasDerivAt_tableVariance (p : Params I G) (t : ℝ) :
    HasDerivAt (tableVariance p) (tableVarianceDerivative p t) t := by
  have hRow (a : G) := HasDerivAt.fun_sum (u := Finset.univ)
    (fun b _ => hasDerivAt_tiltedVariance (rawLogits p a b) t)
  have h := (HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => hRow a)).div_const ((Fintype.card G : ℝ)^2)
  convert h using 1 <;> rfl

private theorem continuous_tableVarianceDerivative :
    Continuous (fun q : Params I G × ℝ => tableVarianceDerivative q.1 q.2) := by
  have hZ (a b c : G) : Continuous (fun q : Params I G × ℝ => rawLogits q.1 a b c) := by
    unfold rawLogits networkLogits
    fun_prop
  have h (a b : G) : Continuous (fun q : Params I G × ℝ => varianceDerivative (rawLogits q.1 a b) q.2) := by
    have hRow : Continuous (fun q : Params I G × ℝ => rawLogits q.1 a b) :=
      continuous_pi (hZ a b)
    let g := fun q : Params I G × ℝ => (rawLogits q.1 a b, q.2)
    have hg : Continuous g := hRow.prodMk continuous_snd
    change Continuous ((fun q : (G → ℝ) × ℝ => varianceDerivative q.1 q.2) ∘ g)
    exact (continuous_varianceDerivative (G := G)).comp hg
  unfold tableVarianceDerivative tableMean
  have hRow (a : G) : Continuous (fun q : Params I G × ℝ =>
      ∑ b : G, varianceDerivative (rawLogits q.1 a b) q.2) :=
    continuous_finsetSum (_ : Finset G) (fun b _ => h a b)
  have hTot : Continuous (fun q : Params I G × ℝ =>
      ∑ a : G, ∑ b : G, varianceDerivative (rawLogits q.1 a b) q.2) :=
    continuous_finsetSum (_ : Finset G) (fun a _ => hRow a)
  exact hTot.div_const _

/-- Uniform Lipschitz bound, only in the tilt direction; the original
ReLU weights never have to be differentiated across a gate. -/
theorem tableVariance_tilt_bound :
    ∃ K ≥ 0, ∀ (p : Params I G) a b, ‖p‖ ≤ 1 → 0 ≤ a → a ≤ b → b ≤ 1 →
      |tableVariance p b-tableVariance p a| ≤ K*(b-a) := by
  let S : Set (Params I G × ℝ) := Metric.closedBall 0 1 ×ˢ Icc 0 1
  have hc : IsCompact S := (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨K,hK⟩ := hc.bddAbove_image
    (continuous_tableVarianceDerivative (I := I) (G := G)).norm.continuousOn
  refine ⟨max K 0,le_max_right _ _,?_⟩
  intro p a b hp ha hab hb
  rcases eq_or_lt_of_le hab with rfl | hab'
  · simp
  obtain ⟨u,hu,hEq⟩ := exists_deriv_eq_slope (tableVariance p) hab'
    (fun t _ => (hasDerivAt_tableVariance p t).continuousAt.continuousWithinAt)
    (fun t _ => (hasDerivAt_tableVariance p t).differentiableAt.differentiableWithinAt)
  rw [(hasDerivAt_tableVariance p u).deriv] at hEq
  have huS : (p,u) ∈ S := ⟨by simpa [Metric.mem_closedBall] using hp,
    ⟨ha.trans hu.1.le, hu.2.le.trans hb⟩⟩
  have h : ‖tableVarianceDerivative p u‖ ≤ K := hK ⟨(p,u),huS,rfl⟩
  rw [Real.norm_eq_abs,hEq,abs_div,abs_of_pos (sub_pos.mpr hab')] at h
  exact (div_le_iff₀ (sub_pos.mpr hab')).mp (h.trans (le_max_left _ _))

theorem scaledQuotient_secondOrder_mean (rate : ℝ) (p : Params I G) {s : ℝ} (hs : 0 < s) :
    ∃ u ∈ Ioo 0 s,
      (lossQuotient rate p s-logitSlope rate p 0)/s = tableVariance p u/2 := by
  let F := logitScaleObjective rate p.1 p.2.1 p.2.2
  let D := logitSlope rate p
  let H t := F t-F 0-t*D 0
  have hH (t : ℝ) : HasDerivAt H (D t-D 0) t := by
    have h := ((hasDerivAt_logitScale rate p t).sub_const (F 0)).sub
      ((hasDerivAt_id t).mul_const (D 0))
    convert h using 1
    · funext u
      rfl
    · simp [D]
  have hSq (t : ℝ) : HasDerivAt (fun x : ℝ => x^2) (2*t) t := by
    simpa using hasDerivAt_pow 2 t
  obtain ⟨u,hu,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope H (fun t => D t-D 0) hs
    (fun t _ => (hH t).continuousAt.continuousWithinAt) (fun t _ => hH t)
    (fun t : ℝ => t^2) (fun t => 2*t)
    (fun t _ => (hSq t).continuousAt.continuousWithinAt) (fun t _ => hSq t)
  obtain ⟨v,hv,hvEq⟩ := exists_deriv_eq_slope D hu.1
    (fun t _ => (hasDerivAt_logitSlope rate p t).continuousAt.continuousWithinAt)
    (fun t _ => (hasDerivAt_logitSlope rate p t).differentiableAt.differentiableWithinAt)
  rw [(hasDerivAt_logitSlope rate p v).deriv,sub_zero] at hvEq
  have hV := (eq_div_iff hu.1.ne').mp hvEq
  have hH0 : H 0 = 0 := by simp [H]
  rw [hH0,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,←hV] at he
  have hF := mul_left_cancel₀ hu.1.ne' (show
    u*(s^2*tableVariance p v) = u*(2*H s) by
      calc
        _ = s^2*(tableVariance p v*u) := by ring
        _ = H s*(2*u) := he
        _ = _ := by ring)
  refine ⟨v,⟨hv.1,hv.2.trans hu.2⟩,?_⟩
  change (((F s-F 0)/s)-D 0)/s = _
  field_simp [hs.ne']
  simpa [H,mul_comm] using hF.symm

/-- At the original ray, both coefficients equal the same quartic
half-variance up to order s. In particular, their difference is O(s). -/
theorem uniform_scale_jet (rate : ℝ) :
    ∃ K ≥ 0, ∀ (p : Params I G) s, ‖p‖ ≤ 1 → 0 < s → s ≤ 1 →
      let a := (lossQuotient rate p s-logitSlope rate p 0)/s
      let b := deriv (lossQuotient rate p) s
      let B := tableVariance p 0/2
      |a-B| ≤ K*s ∧ |b-B| ≤ K*s ∧ |a-b| ≤ K*s := by
  obtain ⟨K,hK,hBound⟩ := tableVariance_tilt_bound (I := I) (G := G)
  refine ⟨K,hK,?_⟩
  intro p s hp hs hs1
  dsimp only
  obtain ⟨u,hu,huEq⟩ := scaledQuotient_secondOrder_mean rate p hs
  obtain ⟨v,hv,hvEq⟩ := scaleDerivative_eq_half_variance rate p hs
  rw [huEq,hvEq]
  have hPair (x y : ℝ) (hx : x ∈ Icc 0 s) (hy : y ∈ Icc 0 s) :
      |tableVariance p x/2-tableVariance p y/2| ≤ K*s := by
    have hDiff (a b : ℝ) (ha : a ∈ Icc 0 s) (hb : b ∈ Icc 0 s) (hab : a≤b) :
        |tableVariance p b/2-tableVariance p a/2| ≤ K*s := by
      have h := hBound p a b hp ha.1 hab (hb.2.trans hs1)
      rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      have h' := mul_le_mul_of_nonneg_left (show b-a≤s by linarith only [ha.1,hb.2]) hK
      linarith only [h,h',mul_nonneg hK hs.le]
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm]
      exact hDiff x y hx hy hxy
    · exact hDiff y x hy hx hyx
  have h0 : (0:ℝ) ∈ Icc 0 s := ⟨le_rfl,hs.le⟩
  exact ⟨hPair u 0 ⟨hu.1.le,hu.2.le⟩ h0,hPair v 0 ⟨hv.1.le,hv.2.le⟩ h0,
    hPair u v ⟨hu.1.le,hu.2.le⟩ ⟨hv.1.le,hv.2.le⟩⟩

#print axioms uniform_scale_jet
end
end MAIS.O5ResonantTaylor
