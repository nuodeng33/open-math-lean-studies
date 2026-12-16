import Batteries.Tactic.OpenPrivate
import O5AnalyticLocalTrap

/-! A single local slope inequality near one returning point gives a
parameter limit for a dissipative integral trajectory. The analytic
slope is an exposed input to this implication, not an axiom. -/
open Filter MeasureTheory Set
open scoped Topology Interval NNReal
open MAIS.SelectionAngularLength MAIS.SelectionSlowTime
open private MAIS.SelectionAngularLength.rpow_lipschitz_on_positive from MAISSelectionAngularLength

namespace MAIS.O5AnalyticTrap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

theorem energy_power_controls_local_displacement {u v : ℝ → X} {H : ℝ → ℝ}
    {a b α C : ℝ} {L : ℝ≥0}
    (hab : a ≤ b) (hα : 0 ≤ α) (hα' : α < 1) (hC : 0 < C)
    (hLip : LipschitzOnWith L H (Icc a b)) (hH : ∀ t ∈ Icc a b, 0 < H t)
    (hFlow : ∀ᵐ t : ℝ, t ∈ Ioo a b →
      HasDerivAt H (-(‖v t‖)^2) t ∧ (H t)^α ≤ C*‖v t‖)
    (hInt : IntervalIntegrable v volume a b)
    (hFTC : (∫ t in a..b, v t) = u b-u a) :
    dist (u b) (u a) ≤
      (H a ^ (1-α)-H b ^ (1-α))/lengthConstant α 1 C := by
  let c := lengthConstant α 1 C
  have hc : 0 < c := div_pos (mul_pos (sub_pos.mpr hα') zero_lt_one) (mul_pos zero_lt_two hC)
  let d t := -(‖v t‖)^2
  let Hpow t := (H t)^(1-α)
  let dp := powerVelocity α H d
  obtain ⟨t₀,ht₀,hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨a,left_mem_Icc.mpr hab⟩ hLip.continuousOn
  obtain ⟨B,hB⟩ := MAIS.SelectionAngularLength.rpow_lipschitz_on_positive (hH t₀ ht₀) hα hα'
  have hPowLip : LipschitzOnWith (B*L) Hpow (Icc a b) := hB.comp hLip (fun t ht => hmin ht)
  have hPower : ∀ᵐ t : ℝ, t ∈ Ioo a b → HasDerivAt Hpow (dp t) t ∧ c*‖v t‖ ≤ -dp t := by
    filter_upwards [hFlow] with t ht htab
    obtain ⟨hD,hSlope⟩ := ht htab
    have hh := hH t (Ioo_subset_Icc_self htab)
    refine ⟨?_,?_⟩
    · simpa only [Hpow,dp,powerVelocity,d,show 1-α-1 = -α by ring] using
        (hD.rpow_const (p := 1-α) (Or.inl hh.ne'))
    · simpa only [Real.sqrt_zero,add_zero,c,dp,d,powerVelocity] using
        (power_dissipation (s := 0) (H := H t) (D := ‖v t‖) (Hd := d t)
          hα' (zero_lt_one : (0:ℝ)<1) hC hh (norm_nonneg _) le_rfl
          (by simp [d]) (by simpa only [Real.sqrt_zero,add_zero] using hSlope))
  obtain ⟨hDp,hEq⟩ := integral_eq_sub_of_lipschitzOn hab hPowLip
    (hPower.mono (fun _ h ht => (h ht).1))
  have hAe : ∀ᵐ t ∂volume.restrict (Icc a b), ‖v t‖ ≤ -dp t/c := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_of_ae hPower,ae_restrict_mem measurableSet_Ioo] with t ht hi
    exact (le_div_iff₀ hc).mpr (by simpa [mul_comm] using (ht hi).2)
  have hCmp := intervalIntegral.integral_mono_ae_restrict hab hInt.norm (hDp.neg.div_const c) hAe
  calc
    dist (u b) (u a) = ‖u b-u a‖ := dist_eq_norm _ _
    _ = ‖∫ t in a..b, v t‖ := by rw [hFTC]
    _ ≤ ∫ t in a..b, ‖v t‖ := intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ t in a..b, -dp t/c := hCmp
    _ = _ := by
      rw [intervalIntegral.integral_div,intervalIntegral.integral_neg,hEq,neg_sub]

/-- Trapping at one returning cluster point; includes the case where
the energy reaches its limit at a finite physical time. -/
theorem parameter_convergence_from_local_slope {u v : ℝ → X} {H : ℝ → ℝ} {z : X}
    {T R α C : ℝ} (hR : 0 < R) (hα : 0 ≤ α) (hα' : α < 1) (hC : 0 < C)
    (hu : ContinuousOn u (Ici T)) (hMon : AntitoneOn H (Ici T)) (hH : ∀ t ≥ T, 0 ≤ H t)
    (hLim : Tendsto H atTop (𝓝 0)) (hVisit : ∀ r > 0, ∃ᶠ t in atTop, dist (u t) z < r)
    (hLip : ∀ a b, T ≤ a → a ≤ b → ∃ L : ℝ≥0, LipschitzOnWith L H (Icc a b))
    (hDer : ∀ᵐ t : ℝ, T < t → HasDerivAt H (-(‖v t‖)^2) t)
    (hSlope : ∀ᵐ t : ℝ, T < t → dist (u t) z ≤ R → (H t)^α ≤ C*‖v t‖)
    (hInt : ∀ a b, T ≤ a → a ≤ b → IntervalIntegrable v volume a b)
    (hFTC : ∀ a b, T ≤ a → a ≤ b → (∫ t in a..b, v t) = u b-u a) :
    ∃ q : X, Tendsto u atTop (𝓝 q) := by
  by_cases hz : ∃ A ≥ T, H A = 0
  · obtain ⟨A,hA,hAz⟩ := hz
    have hZero (t : ℝ) (ht : A ≤ t) : H t = 0 := by
      apply le_antisymm _ (hH t (hA.trans ht))
      rw [← hAz]
      exact hMon hA (hA.trans ht) ht
    have hVzero : ∀ᵐ t : ℝ, A < t → v t = 0 := by
      filter_upwards [hDer] with t ht hAt
      have hEv : ∀ᶠ u in 𝓝 t, H u = 0 :=
        (show ∀ᶠ u in 𝓝 t, A < u from Ioi_mem_nhds hAt).mono fun u hu => hZero u hu.le
      have hd := ht (hA.trans_lt hAt)
      have hc : HasDerivAt H 0 t := (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hEv
      exact norm_eq_zero.mp (by nlinarith only [hd.unique hc])
    refine ⟨u A,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop A] with b hAb
    have hV : ∀ᵐ t ∂volume.restrict (Ioc A b), v t = 0 := by
      filter_upwards [ae_restrict_of_ae hVzero,ae_restrict_mem measurableSet_Ioc] with t ht hmem
      exact ht hmem.1
    have hI : (∫ t in A..b, v t) = 0 := by
      rw [intervalIntegral.integral_of_le hAb,integral_congr_ae hV,integral_zero]
    rw [hFTC A b hA hAb] at hI
    exact (sub_eq_zero.mp hI).symm
  · have hPos (t : ℝ) (ht : T ≤ t) : 0 < H t :=
      (hH t ht).lt_of_ne (fun he => hz ⟨t,ht,he.symm⟩)
    let aPow (t : ℝ) := (H t)^(1-α)
    let K := (lengthConstant α 1 C)⁻¹
    have hC' : 0 < lengthConstant α 1 C :=
      div_pos (mul_pos (sub_pos.mpr hα') zero_lt_one) (mul_pos zero_lt_two hC)
    have hK : 0 ≤ K := inv_nonneg.mpr hC'.le
    have hPow : Tendsto aPow atTop (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 (1-α)
        (Or.inr (sub_nonneg.mpr hα'.le))).tendsto.comp hLim
      simpa [aPow,Real.zero_rpow (sub_ne_zero.mpr hα'.ne'),Function.comp_def] using h
    refine ⟨z,tendsto_of_local_cost hR hK hu
      (E := aPow) (fun t ht => Real.rpow_nonneg (hH t ht) _) hPow hVisit ?_⟩
    intro a b ha hab hStay
    obtain ⟨L,hL⟩ := hLip a b ha hab
    have hLocal : ∀ᵐ t : ℝ, t ∈ Ioo a b →
        HasDerivAt H (-(‖v t‖)^2) t ∧ (H t)^α ≤ C*‖v t‖ := by
      filter_upwards [hDer,hSlope] with t ht hs ht'
      exact ⟨ht (ha.trans_lt ht'.1),hs (ha.trans_lt ht'.1) (hStay t (Ioo_subset_Icc_self ht'))⟩
    simpa only [K,aPow,div_eq_inv_mul] using
      energy_power_controls_local_displacement hab hα hα' hC hL (fun t ht => hPos t (ha.trans ht.1))
        hLocal (hInt a b ha hab) (hFTC a b ha hab)

#print axioms parameter_convergence_from_local_slope
end MAIS.O5AnalyticTrap
