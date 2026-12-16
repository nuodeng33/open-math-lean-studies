import Batteries.Tactic.OpenPrivate
import O5ReluResonantMultiFaceSlope
import O5ReluResonantClosureData

/-! Original ReLU resonant direction and logit termination conditional on
the ordinary local real-analytic gradient inequality, with the exact
model, ties and analytic quartic of the manuscript. -/
open Filter Set MeasureTheory InnerProductSpace
open scoped Topology Interval NNReal
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFaceOperator MAIS.SelectionEnergy
open MAIS.SelectionNormalizedFlow MAIS.SelectionNonzeroLimit
open MAIS.O5ExponentialAngular MAIS.O5AnalyticSlope MAIS.O5ResonantData MAIS.O5ResonantMultiFace
open MAIS.O5WeightedAngularLimit MAIS.O5Regular
open private MAIS.O5ExponentialAngular.parameterUnpack_norm from O5ReluPhysicalPackedFlow
open private MAIS.Decay.continuous_networkCorrelation MAIS.Decay.center_scale from MAISDecayObjective

namespace MAIS.O5ResonantEndpoint
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]

theorem actual_resonant_packed_angle_limit (rate T : ℝ) (p v : ℝ → Params I G)
    (hKL : SmallFiniteDimensionalAnalyticSlope)
    (hRate : 0 < rate) (hp : ContinuousOn p (Ici T))
    (hpos : ∀ t ≥ T, 0 < normSq (p t))
    (hzero : Tendsto p atTop (𝓝 0))
    (hq : Tendsto (fun t => normalizedCorrelation (p t)) atTop (𝓝 rate))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t))
    (hFTC : ∀ a b : ℝ, T ≤ a → a ≤ b → (∫ t in a..b, v t) = p b-p a) :
    ∃ x : ParameterSpace I G,
      Tendsto (fun t => unit (parameterUnpack (p t))) atTop (𝓝 x) := by
  obtain ⟨R,hR,B,hB,l,w,hLim,hPos,hDer⟩ :=
    resonant_physical_gap_data rate T p v hRate hp hpos hzero hq hvel hcl hFTC
  let s t := normSq (p t)
  let D t := Real.sqrt (normSq (physicalAngularVelocity (p t) (v t))) / s t
  let H₀ t := energyGap rate (p t)/s t+B*s t
  let H t := H₀ t-l
  let γ := fun t => unit (parameterUnpack (p t))
  let u t := parameterUnpack (physicalAngularVelocity (p t) (v t))
  have hC : Tendsto H₀ atTop (𝓝 l) := by
    have h := hLim.add_const l
    simpa only [H,H₀,s,zero_add,sub_add_cancel] using h
  obtain ⟨A,hA,α,K,hα,hα',hK,hV⟩ := ae_resonant_actual_weighted_power_slope rate R B l p v hKL hB.le
    (fun t ht => hpos t (hR.trans ht)) hzero hq
    (hvel.mono fun _ ht hr => ht (hR.trans_lt hr))
    (hcl.mono fun _ ht hr => ht (hR.trans_lt hr)) hC
    (fun t ht => sub_nonneg.mp (hPos t ht).le)
  have hFlow : ∀ᵐ t : ℝ, A < t →
      HasDerivAt H (w t) t ∧ 0 ≤ D t ∧ 0 < s t ∧ w t ≤ -(s t*((D t)^2+s t))/2 ∧
      (H t)^α ≤ K*(D t+Real.sqrt (s t)) ∧ HasDerivAt γ (u t) t ∧ ‖u t‖ ≤ s t*D t := by
    filter_upwards [hvel,hDer,hV] with t ht hd hh htA
    have htR := hA.trans_lt htA
    have htT := hR.trans_lt htR
    have hs := hpos t htT.le
    have hNorm : ‖u t‖ = s t*D t := by
      have hu : ‖u t‖ = √(normSq (physicalAngularVelocity (p t) (v t))) :=
        MAIS.O5ExponentialAngular.parameterUnpack_norm _
      rw [hu]
      dsimp only [D]
      rw [mul_div_cancel₀ _ hs.ne']
    have hγ := (parameterUnpack.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_direction (ht htT) hs)).congr_of_eventuallyEq
      (.of_forall fun t => (direction_pack (p t)).symm)
    exact ⟨(hd htR).1,div_nonneg (Real.sqrt_nonneg _) hs.le,hs,(hd htR).2,hh htA,hγ,hNorm.le⟩
  exact weighted_angle_limit ((by norm_num : (0:ℝ) ≤ 1/2).trans hα) hα' hK
    (fun t ht => hPos t (hA.trans ht)) hLim
    (fun a b ha hb => physical_compact_lipschitz_quotient_angle rate T B l p v
      hp hpos hvel hcl hFTC a b (hR.trans (hA.trans ha)) hb) hFlow

private theorem centeredLogits_nonnegative_scale (p : Params I G) {r : ℝ} (hr : 0 ≤ r) :
    centeredLogits (r • p) = (r^2) • centeredLogits p := by
  funext a b c
  have hh : rawLogits (r • p) a b = (r^2) • rawLogits p a b := by
    funext d
    change networkLogits (fun i x => r * p.1 i x) (fun i x => r * p.2.1 i x)
      (fun i x => r * p.2.2 i x) a b d = r^2 * networkLogits p.1 p.2.1 p.2.2 a b d
    exact networkLogits_scale p.1 p.2.1 p.2.2 hr a b d
  simp only [centeredLogits,hh,Pi.smul_apply,smul_eq_mul]
  exact MAIS.Decay.center_scale (rawLogits p a b) (r^2) c

theorem terminal_of_packed_resonant_angle (rate T : ℝ) (p : ℝ → Params I G)
    (hRate : 0 < rate) (hpos : ∀ t ≥ T, 0 < normSq (p t))
    (hq : Tendsto (fun t => normalizedCorrelation (p t)) atTop (𝓝 rate))
    (hAngle : ∃ x : ParameterSpace I G, Tendsto (fun t => unit (parameterUnpack (p t))) atTop (𝓝 x)) :
    HasTerminalLogits p := by
  obtain ⟨x,hx⟩ := hAngle
  let z := parameterEquiv x
  have hz : Tendsto (fun t => direction (p t)) atTop (𝓝 z) := by
    refine (parameterEquiv.continuous.continuousAt.tendsto.comp hx).congr' ?_
    filter_upwards [] with t
    change parameterEquiv (unit (parameterUnpack (p t))) = direction (p t)
    rw [← direction_pack]
    exact ContinuousLinearEquiv.apply_symm_apply parameterEquiv (direction (p t))
  have hCorr : networkCorrelation z.1 z.2.1 z.2.2 = rate :=
    tendsto_nhds_unique ((MAIS.Decay.continuous_networkCorrelation.continuousAt.tendsto).comp hz) hq
  have hNonzero : centeredLogits z ≠ 0 := by
    intro he
    have heq := network_correlation_eq_centered_logits z.1 z.2.1 z.2.2
    change networkCorrelation z.1 z.2.1 z.2.2 =
      tableMean (fun a b => centeredLogits z a b (a*b)) at heq
    rw [he] at heq
    have h0 : tableMean (G := G) (fun _ _ => 0) = 0 := by simp [tableMean]
    exact hRate.ne' (hCorr.symm.trans (heq.trans h0))
  refine Or.inr ⟨(fun t => (normSq (p t))⁻¹),centeredLogits z,?_ ,hNonzero,?_⟩
  · exact (eventually_ge_atTop T).mono fun t ht => inv_pos.mpr (hpos t ht)
  · refine ((continuous_centeredLogits.tendsto z).comp hz).congr' ?_
    filter_upwards [eventually_ge_atTop T] with t ht
    change centeredLogits (direction (p t)) = _
    rw [direction,centeredLogits_nonnegative_scale _ (inv_nonneg.mpr (radius_pos (hpos t ht)).le),
      inv_pow,radius_sq]

theorem terminalLogits_on_resonant_zero_collapse (rate T : ℝ) (p v : ℝ → Params I G)
    (hKL : SmallFiniteDimensionalAnalyticSlope)
    (hRate : 0 < rate) (hp : ContinuousOn p (Ici T))
    (hpos : ∀ t ≥ T, 0 < normSq (p t))
    (hzero : Tendsto p atTop (𝓝 0))
    (hq : Tendsto (fun t => normalizedCorrelation (p t)) atTop (𝓝 rate))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t))
    (hFTC : ∀ a b : ℝ, T ≤ a → a ≤ b → (∫ t in a..b, v t) = p b-p a) :
    HasTerminalLogits p :=
  terminal_of_packed_resonant_angle rate T p hRate hpos hq
    (actual_resonant_packed_angle_limit rate T p v hKL hRate hp hpos hzero hq hvel hcl hFTC)

#print axioms terminal_of_packed_resonant_angle
#print axioms terminalLogits_on_resonant_zero_collapse
end
end MAIS.O5ResonantEndpoint
