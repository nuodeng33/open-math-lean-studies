import Batteries.Tactic.OpenPrivate
import O5ExponentialArcLength

/-! The physical-time power argument retains the positive clock factor.
No transformed a.e. differential equation or inverse-clock regularity is
needed. The local power slope is an exposed hypothesis. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped Topology Interval NNReal
open MAIS.SelectionAngularLength MAIS.SelectionSlowTime
open MAIS.O5ExponentialAngular
open private MAIS.SelectionAngularLength.rpow_lipschitz_on_positive from MAISSelectionAngularLength

namespace MAIS.O5WeightedAngularLimit
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem weighted_power_dissipation {α K H Hd D s : ℝ}
    (hα : α < 1) (hK : 0 < K) (hH : 0 < H)
    (hD : 0 ≤ D) (hs : 0 < s)
    (hd : Hd ≤ -(s*(D^2+s))/2) (hS : H^α ≤ K*(D+Real.sqrt s)) :
    lengthConstant α (1/2) K * (s*D) ≤ - (Hd*(1-α)*H^(-α)) := by
  have hd' : (1/2)*(D^2+s) ≤ -(Hd/s) := by
    rw [← neg_div]
    exact (le_div_iff₀ hs).2 (by linarith only [hd,
      show (1/2)*(D^2+s)*s = (s*(D^2+s))/2 by ring])
  have hP := power_dissipation hα (by norm_num : (0:ℝ)<1/2) hK hH hD hs.le hd' hS
  have hC : 0 ≤ lengthConstant α (1/2) K := by
    unfold lengthConstant
    have hb := sub_pos.mpr hα
    positivity
  calc
    _ ≤ lengthConstant α (1/2) K * (s*(D+Real.sqrt s)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hs.le) hC
    _ = s*(lengthConstant α (1/2) K*(D+Real.sqrt s)) := by ring
    _ ≤ s*(-(Hd/s*(1-α)*H^(-α))) := mul_le_mul_of_nonneg_left hP hs.le
    _ = _ := by field_simp [hs.ne']

/-- Cost lost bounds displacement in the true time variable, even when the
clock is only absolutely continuous and its speed tends to zero. -/
theorem weighted_angle_displacement
    {γ w : ℝ → E} {H Hd D s : ℝ → ℝ} {T a b α K : ℝ} {L M : ℝ≥0}
    (ha : T ≤ a) (hab : a ≤ b) (hα : 0 ≤ α) (hα' : α < 1) (hK : 0 < K)
    (hH : ∀ t ≥ T, 0 < H t)
    (hHL : LipschitzOnWith L H (Icc a b)) (hγL : LipschitzOnWith M γ (Icc a b))
    (hFlow : ∀ᵐ t : ℝ, T < t →
      HasDerivAt H (Hd t) t ∧ 0 ≤ D t ∧ 0 < s t ∧
      Hd t ≤ -(s t*((D t)^2+s t))/2 ∧ (H t)^α ≤ K*(D t+Real.sqrt (s t)) ∧
      HasDerivAt γ (w t) t ∧ ‖w t‖ ≤ s t*D t) :
    lengthConstant α (1/2) K * dist (γ a) (γ b) ≤
      H a^(1-α)-H b^(1-α) := by
  let C := lengthConstant α (1/2) K
  have hC : 0 < C := by
    dsimp [C,lengthConstant]
    have hβ := sub_pos.mpr hα'
    positivity
  let u := MAIS.O5ExponentialAngular.unit (γ b-γ a)
  let l : E →L[ℝ] ℝ := innerSL ℝ u
  let g t := H t^(1-α) + C*l (γ t)
  let gd t := powerVelocity α H Hd t + C*l (w t)
  obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a,left_mem_Icc.mpr hab⟩ hHL.continuousOn
  obtain ⟨B,hB⟩ := MAIS.SelectionAngularLength.rpow_lipschitz_on_positive (hH z (ha.trans hz.1)) hα hα'
  have hLl := l.lipschitz.comp_lipschitzOnWith hγL
  have hLC : LipschitzOnWith (‖C‖₊*(‖l‖₊*M)) (fun t => C*l (γ t)) (Icc a b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simp only [Real.dist_eq,← mul_sub,abs_mul,NNReal.coe_mul,coe_nnnorm,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (by
      simpa only [Real.dist_eq, Function.comp_def] using hLl.dist_le_mul x hx y hy) (abs_nonneg C)).trans_eq (by simp only [NNReal.coe_mul,coe_nnnorm]; ring)
  have hLg : LipschitzOnWith (B*L+‖C‖₊*(‖l‖₊*M)) g (Icc a b) :=
    (hB.comp hHL (fun t ht => hmin ht)).add hLC
  have hPair (t : ℝ) : l (w t) ≤ ‖w t‖ := by
    have hu : ‖u‖ ≤ 1 := by
      by_cases h : γ b-γ a=0
      · simp [u,h,MAIS.O5ExponentialAngular.unit]
      · exact (norm_unit h).le
    exact (le_abs_self _).trans <| (abs_real_inner_le_norm u (w t)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hu (norm_nonneg _))
  have hae : ∀ᵐ t : ℝ, t ∈ Ioo a b → HasDerivAt g (gd t) t ∧ gd t ≤ 0 := by
    filter_upwards [hFlow] with t ht htI
    have htT := ha.trans_lt htI.1
    obtain ⟨hd,hD,hs,hdec,hS,hγ,hγw⟩ := ht htT
    have hpow : HasDerivAt (fun x => (H x)^(1-α)) (powerVelocity α H Hd t) t := by
      simpa only [powerVelocity,show 1-α-1=-α by ring] using
        hd.rpow_const (p := 1-α) (Or.inl (hH t htT.le).ne')
    refine ⟨hpow.add ((l.hasFDerivAt.comp_hasDerivAt t hγ).const_mul C),?_⟩
    have hu := weighted_power_dissipation hα' hK (hH t htT.le) hD hs hdec hS
    have hP := mul_le_mul_of_nonneg_left ((hPair t).trans hγw) hC.le
    dsimp only [gd,powerVelocity]
    linarith only [hu,hP]
  obtain ⟨_,hFTC⟩ := integral_eq_sub_of_lipschitzOn hab hLg (hae.mono fun _ h hi => (h hi).1)
  have hSign : 0 ≤ᵐ[volume.restrict (Icc a b)] (fun t => -gd t) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_of_ae hae,ae_restrict_mem measurableSet_Ioo] with t ht hi
    exact neg_nonneg.mpr (ht hi).2
  have hAnti : g b ≤ g a := by
    have hN := intervalIntegral.integral_nonneg_of_ae_restrict hab hSign
    rw [intervalIntegral.integral_neg,hFTC] at hN
    change 0 ≤ -(g b-g a) at hN
    linarith only [hN]
  have hDist : l (γ b)-l (γ a) = dist (γ a) (γ b) := by
    rw [← map_sub]
    by_cases hZ : γ b-γ a=0
    · rw [hZ,map_zero,dist_comm,dist_eq_norm,hZ,norm_zero]
    · change inner ℝ (MAIS.O5ExponentialAngular.unit (γ b-γ a)) (γ b-γ a) = _
      rw [MAIS.O5ExponentialAngular.unit,real_inner_smul_left,real_inner_self_eq_norm_sq,dist_comm,dist_eq_norm]
      field_simp [norm_ne_zero_iff.mpr hZ]
  change C*dist (γ a) (γ b) ≤ _
  rw [← hDist]
  dsimp only [g] at hAnti
  linarith only [hAnti]

/-- A positive corrected gap tending to zero gives the angular endpoint
under the local physical slope; no finite length or angular convergence
is assumed. -/
theorem weighted_angle_limit [CompleteSpace E]
    {γ w : ℝ → E} {H Hd D s : ℝ → ℝ} {T α K : ℝ}
    (hα : 0 ≤ α) (hα' : α < 1) (hK : 0 < K)
    (hH : ∀ t ≥ T, 0 < H t) (hZero : Tendsto H atTop (𝓝 0))
    (hLip : ∀ a b : ℝ, T ≤ a → a ≤ b → ∃ L M : ℝ≥0,
      LipschitzOnWith L H (Icc a b) ∧ LipschitzOnWith M γ (Icc a b))
    (hFlow : ∀ᵐ t : ℝ, T < t →
      HasDerivAt H (Hd t) t ∧ 0 ≤ D t ∧ 0 < s t ∧
      Hd t ≤ -(s t*((D t)^2+s t))/2 ∧ (H t)^α ≤ K*(D t+Real.sqrt (s t)) ∧
      HasDerivAt γ (w t) t ∧ ‖w t‖ ≤ s t*D t) :
    ∃ y, Tendsto γ atTop (𝓝 y) := by
  let C := lengthConstant α (1/2) K
  have hC : 0 < C := by
    dsimp [C,lengthConstant]
    have hβ := sub_pos.mpr hα'
    positivity
  have hDist (a b : ℝ) (ha : T ≤ a) (hab : a ≤ b) :
      dist (γ a) (γ b) ≤ H a^(1-α)/C := by
    obtain ⟨L,M,hL,hM⟩ := hLip a b ha hab
    have hd := weighted_angle_displacement ha hab hα hα' hK hH hL hM hFlow
    apply (le_div_iff₀ hC).2
    rw [mul_comm]
    have hn := Real.rpow_nonneg (hH b (ha.trans hab)).le (1-α)
    linarith only [hd,hn]
  have hz : Tendsto (fun t => H t^(1-α)/C) atTop (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 (1-α) (Or.inr (sub_nonneg.mpr hα'.le))).tendsto.comp
      hZero).div_const C
    simpa [Real.zero_rpow (sub_ne_zero.mpr hα'.ne')] using h
  apply cauchy_map_iff_exists_tendsto.mp
  apply Metric.cauchy_iff.mpr
  refine ⟨inferInstance, fun ε hε => ?_⟩
  obtain ⟨b,hb⟩ := eventually_atTop.mp ((eventually_ge_atTop T).and (hz.eventually_lt_const hε))
  refine ⟨γ '' Ici b,(eventually_ge_atTop b).mono (fun t ht => ⟨t,ht,rfl⟩),?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rcases le_total x y with hxy|hyx
  · exact (hDist x y (hb x hx).1 hxy).trans_lt (hb x hx).2
  · rw [dist_comm]
    exact (hDist y x (hb y hy).1 hyx).trans_lt (hb y hy).2

#print axioms weighted_angle_displacement
#print axioms weighted_angle_limit
end
end MAIS.O5WeightedAngularLimit
