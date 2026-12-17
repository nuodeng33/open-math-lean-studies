module

public import O5ReluResonantSlope
public import O5ReluNonresonantOutput
public import MAISSelectionRatioTrap

@[expose] public section

/-! The rate trap and reciprocal clock on the genuine O5 resonant collapse
branch. Positivity of the scale derivative is derived from actual
variance, not imposed on an auxiliary model. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped Topology Interval NNReal
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFaceOperator MAIS.SelectionEnergy
open MAIS.SelectionNormalizedFlow MAIS.SelectionExponentialEnvelope MAIS.SelectionScaleGap
open MAIS.SelectionRatioTrap MAIS.SelectionSlowTime

namespace MAIS.O5ExponentialAngular
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]

theorem squaredRadius_compact_lip (rate T : ℝ) (p v : ℝ → Params I G)
    (hp : ContinuousOn p (Ici T))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t))
    (hFTC : ∀ a b : ℝ, T ≤ a → a ≤ b → (∫ t in a..b, v t) = p b-p a)
    (a b : ℝ) (ha : T ≤ a) (hab : a ≤ b) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun t => normSq (p t)) (Icc a b) := by
  obtain ⟨K,hK⟩ := trajectory_lipschitz_of_integral_velocity rate T p v hp hvel hcl ha hab
    (fun x y hx _ hxy => hFTC x y (ha.trans hx.1) hxy)
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hK.continuousOn
  have hMap : MapsTo p (Icc a b) (Metric.closedBall 0 R) := fun t ht => by
    simpa [Metric.mem_closedBall] using hR t ht
  obtain ⟨C0,hC0⟩ := lipschitzOnWith_objective_closedBall (I := I) (G := G) 0 R
  obtain ⟨C1,hC1⟩ := lipschitzOnWith_objective_closedBall (I := I) (G := G) 1 R
  refine ⟨C1*K+C0*K,?_⟩
  convert (hC1.comp hK hMap).sub (hC0.comp hK hMap) using 1
  funext x
  simp [objective,MAIS.Decay.decayObjective,normSq]

theorem resonantQuotient_local_lip (rate T : ℝ) (p v : ℝ → Params I G)
    (hp : ContinuousOn p (Ici T)) (hpos : ∀ t ≥ T, 0 < normSq (p t))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t))
    (hFTC : ∀ a b : ℝ, T ≤ a → a ≤ b → (∫ t in a..b, v t) = p b-p a) :
    LocallyLipschitzOn (Ici T) (fun t => energyGap rate (p t) / normSq (p t)) := by
  intro t ht
  let b := t+1
  have hTb : T ≤ b := ht.trans (lt_add_one t).le
  have hV : Icc T b ∈ 𝓝[Ici T] t :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one t)))
  obtain ⟨K,hK⟩ := trajectory_lipschitz_of_integral_velocity rate T p v hp hvel hcl le_rfl hTb
    (fun x y hx _ hxy => hFTC x y hx.1 hxy)
  obtain ⟨M,hM⟩ := lipschitzOnWith_energyGap_of_trajectory rate p hTb hK (fun x hx => hpos x hx.1)
  obtain ⟨N,hN⟩ := squaredRadius_compact_lip rate T p v hp hvel hcl hFTC T b le_rfl hTb
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hM.continuousOn
  obtain ⟨t₀,ht₀,hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨T,left_mem_Icc.mpr hTb⟩ hN.continuousOn
  let m : ℝ≥0 := ⟨normSq (p t₀),normSq_nonneg _⟩
  let B₀ : ℝ≥0 := ⟨max B 0,le_max_right _ _⟩
  refine ⟨M/m + B₀*N/m^2,Icc T b,hV,
    lipschitz_quotient hM hN ?_ (hpos t₀ ht₀.1) (fun t ht => hmin ht)⟩
  intro x hx
  exact (by simpa only [Real.norm_eq_abs] using hB x hx : _ ≤ B).trans (le_max_left _ _)

/-- Exact positive coefficients on a tail of the actual resonant branch:
the normalized energy is nonnegative, its ratio to the radius squared
is bounded, and the genuine scale derivative is bounded away from zero. -/
theorem resonant_ratio_bounded (rate T : ℝ) (p v : ℝ → Params I G)
    (hRate : 0 < rate) (hp : ContinuousOn p (Ici T))
    (hpos : ∀ t ≥ T, 0 < normSq (p t))
    (hzero : Tendsto p atTop (𝓝 0))
    (hq : Tendsto (fun t => normalizedCorrelation (p t)) atTop (𝓝 rate))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t))
    (hFTC : ∀ a b : ℝ, T ≤ a → a ≤ b → (∫ t in a..b, v t) = p b-p a) :
    ∃ R ≥ T, ∃ M > 0, ∃ c > 0, ∃ C > 0, ∀ t ≥ R,
      0 ≤ energyGap rate (p t) / normSq (p t) ∧
      energyGap rate (p t) / normSq (p t) ≤ M ∧
      c ≤ scaleDerivative rate (p t) ∧ scaleDerivative rate (p t) ≤ C := by
  let s t := normSq (p t)
  let d t := energyGap rate (p t)
  let j t := scaleDerivative rate (p t)
  let q t := normalizedCorrelation (p t)
  let sd t := -4*s t*(d t+s t*j t)
  let dd t := -normSq (physicalAngularVelocity (p t) (v t)) + j t*sd t
  have hS : Tendsto s atTop (𝓝 0) := by
    have h : Continuous (normSq : Params I G → ℝ) := by
      unfold normSq networkSqNorm parameterSqNorm sqNorm
      fun_prop
    simpa [s,normSq,networkSqNorm,parameterSqNorm,sqNorm,Function.comp_def] using (h.tendsto 0).comp hzero
  obtain ⟨q₀,_,hQ₀,hD₀⟩ := correlation_tendsto_of_zero_limit rate T p v hp hzero hpos hvel hcl hFTC
  have hq₀ : q₀ = rate := tendsto_nhds_unique hQ₀ hq
  have hD : Tendsto d atTop (𝓝 0) := by simpa [d,hq₀] using hD₀
  have hn := (energyGap_antitone_of_zero_limit rate T p v hp hzero hpos hvel hcl hFTC).1
  obtain ⟨c,C,hc,hC,hVar⟩ := scaleDerivative_bounds (I := I) (G := G) rate (rate/2) (half_pos hRate)
  obtain ⟨K,hK,hExp⟩ := exists_lossQuotient_error (I := I) (G := G) rate
  have hBounds : ∀ᶠ t in atTop, 0 < s t ∧ s t ≤ 1 ∧ 0 ≤ d t ∧ c ≤ j t ∧ j t ≤ C ∧
      |d t-(rate-q t)| ≤ K*s t := by
    filter_upwards [eventually_ge_atTop T,hS.eventually_lt_const zero_lt_one,
      hq.eventually_const_lt (show rate/2 < rate by linarith)] with t ht hst hqt
    have hst' := hpos t ht
    have hvar := hVar (direction (p t)) (s t) (direction_norm_le_one hst') hqt.le hst' hst.le
    have he := hExp (direction (p t)) (s t) (direction_norm_le_one hst') hst' hst.le
    rw [lossQuotient_direction rate (p t) hst',normSq_direction hst',mul_one] at he
    exact ⟨hst',hst.le,hn t ht,hvar.1,hvar.2,he⟩
  obtain ⟨R,hRT,L,hL,hRay⟩ := ae_resonant_physical_rayleigh_bound rate T p v hpos hzero hq hvel hcl
  obtain ⟨U,hU⟩ := eventually_atTop.mp hBounds
  let R₀ := max R U
  have hR₀ : T ≤ R₀ := hRT.trans (le_max_left _ _)
  let M := 2*(K+L)+1
  have hM : 0 < M := by dsimp [M]; linarith only [hK,hL]
  let κ := 1/(2*L)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hLog : ∀ᶠ t in atTop, M ≤ d t / s t → -(κ/2) ≤ sd t / s t := by
    filter_upwards [hBounds,hD.eventually_lt_const (show 0<κ/16 by positivity),
      hS.eventually_lt_const (show 0<κ/(16*(C+1)) by positivity)] with t hb hd hs _
    obtain ⟨hsp,_,_,_,hj⟩ := hb
    have hjUpper := hj.1
    have hs' := (lt_div_iff₀ (show 0<16*(C+1) by positivity)).mp hs
    have hprod := mul_le_mul_of_nonneg_left hjUpper hsp.le
    have heq : sd t / s t = -4*(d t+s t*j t) := by dsimp only [sd]; field_simp
    rw [heq]
    nlinarith only [hd,hs',hprod,hsp]
  have hDer : ∀ᵐ t : ℝ, R₀ < t → HasDerivAt d (dd t) t ∧ HasDerivAt s (sd t) t ∧
      (M ≤ d t / s t → dd t ≤ -κ*d t) := by
    filter_upwards [hRay,ae_resonant_physical_radial_equations rate T p v hp hpos hvel hcl]
      with t hr hd ht
    have htr : R < t := (le_max_left _ _).trans_lt ht
    obtain ⟨hsD,hdD⟩ := hd (hRT.trans_lt htr)
    refine ⟨hdD,hsD,?_⟩
    intro hHigh
    obtain ⟨hs,hs1,hd0,hj0,_,he⟩ := hU t ((le_max_right _ _).trans ht.le : U ≤ t)
    have hjs : 0 ≤ j t := hc.le.trans hj0
    have hsd : sd t ≤ 0 := by
      dsimp only [sd]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (add_nonneg hd0 (mul_nonneg hs.le hjs))
    have hsSq : s t^2 ≤ s t := by nlinarith only [mul_le_mul_of_nonneg_left hs1 hs.le]
    have hAbs : d t ≤ K*s t + |q t-rate| := by
      have h := (abs_le.mp he).2
      linarith only [h,neg_le_abs (q t-rate)]
    have hSpec : |q t-rate| ≤ L*(normSq (physicalAngularVelocity (p t) (v t)) + s t^2) := hr htr
    have hDLe : d t ≤ L*normSq (physicalAngularVelocity (p t) (v t)) + (K+L)*s t := by
      nlinarith only [hAbs,hSpec,mul_le_mul_of_nonneg_left hsSq hL.le]
    have hH := (le_div_iff₀ hs).mp hHigh
    have hSize : 2*((K+L)*s t) ≤ d t := by
      dsimp [M] at hH
      nlinarith only [hH,hs]
    have hSpeed : κ*d t ≤ normSq (physicalAngularVelocity (p t) (v t)) := by
      rw [show κ*d t = d t/(2*L) by simp [κ,div_eq_inv_mul] ]
      apply (div_le_iff₀ (show 0<2*L by positivity)).mpr
      nlinarith only [hDLe,hSize]
    dsimp only [dd]
    linarith only [hSpeed,mul_nonpos_of_nonneg_of_nonpos hjs hsd]
  have hTrapped := ratio_eventually_trapped_of_logDeriv_lower hκ hM
    (fun t ht => hpos t (hR₀.trans ht))
    ((resonantQuotient_local_lip rate T p v hp hpos hvel hcl hFTC).mono
      (fun _ ht => hR₀.trans ht)) hLog hDer
  obtain ⟨a,ha⟩ := eventually_atTop.mp (hBounds.and hTrapped)
  refine ⟨max R₀ a,hR₀.trans (le_max_left _ _),M,hM,c,hc,C,hC,?_⟩
  intro t ht
  obtain ⟨⟨hs,_,hd,hj0,hj1,_⟩,htrap⟩ := ha t ((le_max_right _ _).trans ht : a ≤ t)
  exact ⟨div_nonneg hd hs.le,htrap,hj0,hj1⟩

#print axioms resonant_ratio_bounded
end
end MAIS.O5ExponentialAngular
