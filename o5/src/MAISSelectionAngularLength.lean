module

public import MAISSelectionSlowTime
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
# O5: finite angular length from a power gradient inequality

The dissipation and gradient inequalities are inputs. Taking the power of a
positive gap, integrating its derivative, and passing to an angular limit are
proved here.
-/

open Filter MeasureTheory Set
open scoped ENNReal Interval NNReal Topology

namespace MAIS.SelectionAngularLength

noncomputable section

def totalSpeed (D s : ℝ → ℝ) (t : ℝ) : ℝ := D t + Real.sqrt (s t)

def lengthConstant (α c K : ℝ) : ℝ := (1 - α) * c / (2 * K)

def powerVelocity (α : ℝ) (H Hdot : ℝ → ℝ) (t : ℝ) : ℝ :=
  Hdot t * (1 - α) * (H t) ^ (-α)

private theorem lengthConstant_pos {α c K : ℝ} (hα : α < 1) (hc : 0 < c) (hK : 0 < K) :
    0 < lengthConstant α c K := by
  unfold lengthConstant
  have := sub_pos.mpr hα
  positivity

/-- The exact scalar estimate underlying the power-chain-rule argument. -/
theorem power_dissipation {α c K H Hd D s : ℝ} (hα : α < 1) (hc : 0 < c) (hK : 0 < K)
    (hH : 0 < H) (hD : 0 ≤ D) (hs : 0 ≤ s) (hdiss : c * (D ^ 2 + s) ≤ -Hd)
    (hgrad : H ^ α ≤ K * (D + Real.sqrt s)) :
    lengthConstant α c K * (D + Real.sqrt s) ≤ -(Hd * (1 - α) * H ^ (-α)) := by
  have hβ : 0 < 1 - α := sub_pos.mpr hα
  have hv : 0 ≤ D + Real.sqrt s := add_nonneg hD (Real.sqrt_nonneg _)
  have hsq : (D + Real.sqrt s) ^ 2 ≤ 2 * (D ^ 2 + s) := by
    nlinarith only [sq_nonneg (D - Real.sqrt s), Real.sq_sqrt hs]
  have hHpow : 0 < H ^ α := Real.rpow_pos_of_pos hH _
  have hm : H ^ α * (D + Real.sqrt s) ≤ 2 * K * (D ^ 2 + s) := by
    calc
      _ ≤ (K * (D + Real.sqrt s)) * (D + Real.sqrt s) := mul_le_mul_of_nonneg_right hgrad hv
      _ = K * (D + Real.sqrt s) ^ 2 := by ring
      _ ≤ K * (2 * (D ^ 2 + s)) := mul_le_mul_of_nonneg_left hsq hK.le
      _ = _ := by ring
  have hdiv : H ^ α * (D + Real.sqrt s) / (2 * K) ≤ D ^ 2 + s := (div_le_iff₀ (by positivity)).2
    (by nlinarith only [hm])
  have hmultip : lengthConstant α c K * (D + Real.sqrt s) * H ^ α ≤ -Hd * (1 - α) := by
    calc
      _ = (1 - α) * c * (H ^ α * (D + Real.sqrt s) / (2 * K)) := by unfold lengthConstant; ring
      _ ≤ (1 - α) * c * (D ^ 2 + s) := mul_le_mul_of_nonneg_left hdiv (mul_nonneg hβ.le hc.le)
      _ = c * (D ^ 2 + s) * (1 - α) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hdiss hβ.le
  convert (le_div_iff₀ hHpow).2 hmultip using 1
  rw [Real.rpow_neg hH.le]
  ring

/-- The power chain rule and dissipation hold almost everywhere on the positive tail. -/
theorem ae_power_chain_dissipation {H Hdot D s : ℝ → ℝ} {a α c K : ℝ}
    (hα : α < 1) (hc : 0 < c) (hK : 0 < K) (hH : ∀ t, a ≤ t → 0 < H t)
    (hflow : ∀ᵐ t : ℝ, a < t → HasDerivAt H (Hdot t) t ∧ 0 ≤ D t ∧ 0 ≤ s t ∧
      c * ((D t) ^ 2 + s t) ≤ -Hdot t ∧ (H t) ^ α ≤ K * totalSpeed D s t) :
    ∀ᵐ t : ℝ, a < t → HasDerivAt (fun x => (H x) ^ (1 - α)) (powerVelocity α H Hdot t) t ∧
      0 ≤ D t ∧ lengthConstant α c K * totalSpeed D s t ≤ -powerVelocity α H Hdot t := by
  filter_upwards [hflow] with t ht hat
  obtain ⟨hder, hD, hs, hdis, hgrad⟩ := ht hat
  have hp := hH t hat.le
  refine ⟨?_, hD, power_dissipation hα hc hK hp hD hs hdis hgrad⟩
  have h := hder.rpow_const (p := 1 - α) (Or.inl hp.ne')
  simpa only [powerVelocity, show 1 - α - 1 = -α by ring] using h

theorem rpow_lipschitz_on_positive {m α : ℝ} (hm : 0 < m) (hα : 0 ≤ α) (hα' : α < 1) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun x : ℝ => x ^ (1 - α)) (Ici m) := by
  have hβ := sub_pos.mpr hα'
  let L : ℝ≥0 := ⟨(1 - α) * m ^ (-α), mul_nonneg hβ.le (Real.rpow_nonneg hm.le _)⟩
  have hDer (x : ℝ) (hx : x ∈ Ici m) :
      HasDerivAt (fun y : ℝ => y ^ (1 - α)) ((1 - α) * x ^ (-α)) x := by
    simpa only [show 1 - α - 1 = -α by ring] using
      Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl (hm.trans_le hx).ne')
  refine ⟨L, (convex_Ici m).lipschitzOnWith_of_nnnorm_deriv_le
    (fun x hx => (hDer x hx).differentiableAt) ?_⟩
  intro x hx
  change ‖deriv (fun y : ℝ => y ^ (1 - α)) x‖ ≤ (1 - α) * m ^ (-α)
  rw [(hDer x hx).deriv, Real.norm_of_nonneg (mul_nonneg hβ.le (Real.rpow_nonneg (hm.trans_le hx).le _))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hm hx (neg_nonpos.mpr hα)) hβ.le

/-- The compact-interval Lipschitz FTC bounds the length by the lost power of the gap. -/
theorem integral_speed_bound {H Hdot D s : ℝ → ℝ} {a x y α c K : ℝ} {L : ℝ≥0}
    (hα : 0 ≤ α) (hα' : α < 1) (hc : 0 < c) (hK : 0 < K)
    (hax : a ≤ x) (hxy : x ≤ y) (hH : ∀ t, a ≤ t → 0 < H t)
    (hL : LipschitzOnWith L H (Icc x y)) (hDmeas : Measurable D) (hsmeas : Measurable s)
    (hflow : ∀ᵐ t : ℝ, a < t → HasDerivAt H (Hdot t) t ∧ 0 ≤ D t ∧ 0 ≤ s t ∧
      c * ((D t) ^ 2 + s t) ≤ -Hdot t ∧ (H t) ^ α ≤ K * totalSpeed D s t) :
    IntervalIntegrable (totalSpeed D s) volume x y ∧
      (∫ t in x..y, totalSpeed D s t) ≤ (H x ^ (1 - α) - H y ^ (1 - α)) / lengthConstant α c K := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x, left_mem_Icc.mpr hxy⟩ hL.continuousOn
  obtain ⟨Lpow, hLpow⟩ := rpow_lipschitz_on_positive (hH t₀ (hax.trans ht₀.1)) hα hα'
  have hcomp := hLpow.comp hL (fun t ht => hmin ht)
  have hae := ae_power_chain_dissipation hα' hc hK hH hflow
  have hInterior : ∀ᵐ t : ℝ, t ∈ Ioo x y →
      HasDerivAt (fun t => H t ^ (1 - α)) (powerVelocity α H Hdot t) t :=
    hae.mono fun _ ht ht' => (ht (hax.trans_lt ht'.1)).1
  obtain ⟨hint, heq⟩ := SelectionSlowTime.integral_eq_sub_of_lipschitzOn hxy hcomp hInterior
  let C := lengthConstant α c K
  have hC : 0 < C := lengthConstant_pos hα' hc hK
  have hbound : ∀ᵐ t ∂volume.restrict (Ioc x y), 0 ≤ totalSpeed D s t ∧
      totalSpeed D s t ≤ -powerVelocity α H Hdot t / C := by
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioc] with t ht hmem
    obtain ⟨_, hD, hcomp⟩ := ht (hax.trans_lt hmem.1)
    exact ⟨add_nonneg hD (Real.sqrt_nonneg _),
      (le_div_iff₀ hC).2 (by simpa only [mul_comm] using hcomp)⟩
  have hintBound : IntegrableOn (fun t => -powerVelocity α H Hdot t / C) (Ioc x y) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).1 (hint.neg.div_const C)
  have hmeas : Measurable (totalSpeed D s) := hDmeas.add (Real.continuous_sqrt.measurable.comp hsmeas)
  have hintSpeed : IntegrableOn (totalSpeed D s) (Ioc x y) volume :=
    hintBound.mono' hmeas.aestronglyMeasurable
      (hbound.mono fun _ ht => by simpa only [Real.norm_of_nonneg ht.1] using ht.2)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).2 hintSpeed, ?_⟩
  have hintCmp := integral_mono_ae hintSpeed hintBound (hbound.mono fun _ ht => ht.2)
  calc
    _ ≤ ∫ t in x..y, -powerVelocity α H Hdot t / C := by
      simpa only [intervalIntegral.integral_of_le hxy] using hintCmp
    _ = _ := by simp_rw [div_eq_mul_inv, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_neg, heq, Function.comp_apply, neg_sub, C]

theorem integrableOn_Ioi_of_bounded_norm {f : ℝ → ℝ} {a M : ℝ} (hf : Measurable f)
    (hbound : ∀ b, a ≤ b → IntervalIntegrable f volume a b ∧ (∫ t in a..b, ‖f t‖) ≤ M) :
    IntegrableOn f (Ioi a) volume := by
  let window (n : ℕ) := Ioc a (a + (n : ℝ))
  have hcover : ⋃ n, window n = Ioi a := by
    ext t
    rw [mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact hn.1
    · intro ht
      obtain ⟨n, hn⟩ := exists_nat_ge (t - a)
      exact ⟨n, ht, by linarith⟩
  have hdir : Directed (· ⊆ ·) window := by
    intro n m
    refine ⟨max n m, Ioc_subset_Ioc_right ?_, Ioc_subset_Ioc_right ?_⟩
    · exact add_le_add_right (by exact_mod_cast le_max_left n m) a
    · exact add_le_add_right (by exact_mod_cast le_max_right n m) a
  refine ⟨hf.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  rw [← hcover, setLIntegral_iUnion_of_directed _ hdir]
  refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top : ENNReal.ofReal M < ∞)
  have han : a ≤ a + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
  obtain ⟨hint, hle⟩ := hbound (a + (n : ℝ)) han
  exact (ofReal_integral_norm_eq_lintegral_enorm hint.1).symm.le.trans
    (ENNReal.ofReal_le_ofReal (by simpa only [intervalIntegral.integral_of_le han] using hle))

/-- A vanishing positive gap controls the speed on the whole tail and yields a
Cauchy path in any metric space satisfying the path-length bound. -/
theorem integrable_speed_and_cauchy {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    {H Hdot D s : ℝ → ℝ} {a α c K : ℝ}
    (hα : 0 < α) (hα' : α < 1) (hc : 0 < c) (hK : 0 < K)
    (hH : ∀ t, a ≤ t → 0 < H t) (hzero : Tendsto H atTop (𝓝 0))
    (hL : ∀ x y, a ≤ x → x ≤ y → ∃ L : ℝ≥0, LipschitzOnWith L H (Icc x y))
    (hDmeas : Measurable D) (hsmeas : Measurable s)
    (hflow : ∀ᵐ t : ℝ, a < t → HasDerivAt H (Hdot t) t ∧ 0 ≤ D t ∧ 0 ≤ s t ∧
      c * ((D t) ^ 2 + s t) ≤ -Hdot t ∧ (H t) ^ α ≤ K * totalSpeed D s t)
    (hpath : ∀ x y, a ≤ x → x ≤ y → dist (γ x) (γ y) ≤ ∫ t in x..y, D t) :
    IntegrableOn (totalSpeed D s) (Ioi a) volume ∧ IntegrableOn D (Ioi a) volume ∧ CauchySeq γ := by
  let C := lengthConstant α c K
  have hC : 0 < C := lengthConstant_pos hα' hc hK
  have hlocal (x y : ℝ) (hax : a ≤ x) (hxy : x ≤ y) :=
    integral_speed_bound hα.le hα' hc hK hax hxy hH (hL x y hax hxy).choose_spec hDmeas hsmeas hflow
  have hnonneg : ∀ᵐ t ∂volume, a < t → 0 ≤ D t ∧ D t ≤ totalSpeed D s t :=
    hflow.mono fun t ht hat => ⟨(ht hat).2.1, le_add_of_nonneg_right (Real.sqrt_nonneg _)⟩
  have htotal : IntegrableOn (totalSpeed D s) (Ioi a) volume := by
    refine integrableOn_Ioi_of_bounded_norm (M := H a ^ (1 - α) / C)
      (hDmeas.add (Real.continuous_sqrt.measurable.comp hsmeas)) fun b hb => ?_
    refine ⟨(hlocal a b le_rfl hb).1, ?_⟩
    have hAbs : (∫ t in a..b, ‖totalSpeed D s t‖) = ∫ t in a..b, totalSpeed D s t := by
      simp only [intervalIntegral.integral_of_le hb]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hnonneg, ae_restrict_mem measurableSet_Ioc] with t ht hmem
      exact Real.norm_of_nonneg ((ht hmem.1).1.trans (ht hmem.1).2)
    rw [hAbs]
    exact (hlocal a b le_rfl hb).2.trans (div_le_div_of_nonneg_right
      (sub_le_self _ (Real.rpow_nonneg (hH b hb).le _)) hC.le)
  have hn : ∀ᵐ t ∂volume.restrict (Ioi a), 0 ≤ D t ∧ D t ≤ totalSpeed D s t := by
    filter_upwards [ae_restrict_of_ae hnonneg, ae_restrict_mem measurableSet_Ioi] with t ht hmem
    exact ht hmem
  have hD : IntegrableOn D (Ioi a) volume := htotal.mono' hDmeas.aestronglyMeasurable
    (hn.mono fun _ ht => by simpa only [Real.norm_of_nonneg ht.1] using ht.2)
  refine ⟨htotal, hD, ?_⟩
  have hdist (x y : ℝ) (hax : a ≤ x) (hxy : x ≤ y) :
      dist (γ x) (γ y) ≤ H x ^ (1 - α) / C := by
    have hsub : Ioc x y ⊆ Ioi a := fun _ ht => hax.trans_lt ht.1
    have hI_D := hD.mono_set hsub
    have hI_all := (hlocal x y hax hxy).1.1
    have hmono : (∫ t in x..y, D t) ≤ ∫ t in x..y, totalSpeed D s t := by
      simp only [intervalIntegral.integral_of_le hxy]
      exact integral_mono hI_D hI_all fun t => le_add_of_nonneg_right (Real.sqrt_nonneg _)
    exact (hpath x y hax hxy).trans (hmono.trans ((hlocal x y hax hxy).2.trans
      (div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (hH y (hax.trans hxy)).le _)) hC.le)))
  have hpow := (Real.continuousAt_rpow_const 0 (1 - α) (Or.inr (sub_nonneg.mpr hα'.le))).tendsto.comp hzero
  have hsmall : Tendsto (fun t => H t ^ (1 - α) / C) atTop (𝓝 0) := by
    simpa [Real.zero_rpow (sub_ne_zero.mpr hα'.ne')] using hpow.div_const C
  apply Metric.cauchy_iff.mpr
  refine ⟨inferInstance, fun ε hε => ?_⟩
  obtain ⟨b, hb⟩ := eventually_atTop.mp ((eventually_ge_atTop a).and (hsmall.eventually_lt_const hε))
  refine ⟨γ '' Ici b, ?_, ?_⟩
  · exact (eventually_ge_atTop b).mono fun t ht => ⟨t, ht, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rcases le_total x y with hxy | hyx
    · exact (hdist x y (hb x hx).1 hxy).trans_lt (hb x hx).2
    · rw [dist_comm]
      exact (hdist y x (hb y hy).1 hyx).trans_lt (hb y hy).2

/-- Finite angular length gives an angular limit in a complete metric space. -/
theorem angular_limit {X : Type*} [PseudoMetricSpace X] [CompleteSpace X] {γ : ℝ → X}
    {H Hdot D s : ℝ → ℝ} {a α c K : ℝ}
    (hα : 0 < α) (hα' : α < 1) (hc : 0 < c) (hK : 0 < K)
    (hH : ∀ t, a ≤ t → 0 < H t) (hzero : Tendsto H atTop (𝓝 0))
    (hL : ∀ x y, a ≤ x → x ≤ y → ∃ L : ℝ≥0, LipschitzOnWith L H (Icc x y))
    (hDmeas : Measurable D) (hsmeas : Measurable s)
    (hflow : ∀ᵐ t : ℝ, a < t → HasDerivAt H (Hdot t) t ∧ 0 ≤ D t ∧ 0 ≤ s t ∧
      c * ((D t) ^ 2 + s t) ≤ -Hdot t ∧ (H t) ^ α ≤ K * totalSpeed D s t)
    (hpath : ∀ x y, a ≤ x → x ≤ y → dist (γ x) (γ y) ≤ ∫ t in x..y, D t) :
    ∃ x, Tendsto γ atTop (𝓝 x) :=
  cauchy_map_iff_exists_tendsto.mp
    (integrable_speed_and_cauchy hα hα' hc hK hH hzero hL hDmeas hsmeas hflow hpath).2.2

#print axioms power_dissipation
#print axioms ae_power_chain_dissipation
#print axioms integral_speed_bound
#print axioms integrable_speed_and_cauchy
#print axioms angular_limit

end

end MAIS.SelectionAngularLength
