import Batteries.Tactic.OpenPrivate
import O5ReluActualResonantEndpoint
import O5ReluAnalyticFaceSlope
import O5EndpointReduction
import MAISSelectionScaleGap

/-! Connect both original zero-collapse branches and the nonzero endpoint
to the actual real-time ReLU selection law. The only additional analytic
input is the stated finite-dimensional local gradient inequality. -/
open Filter Set MeasureTheory
open scoped Topology Interval NNReal ENNReal
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionEnergy MAIS.SelectionFaceOperator
open MAIS.SelectionNormalizedFlow MAIS.SelectionScaleGap MAIS.SelectionCriticalLimit
open MAIS.SelectionNonzeroLimit MAIS.SelectionPositiveBarrier MAIS.SelectionNonDirac
open private MAIS.SelectionUniformFace.centeredLogits_zero from MAISSelectionUniformFace
open MAIS.O5ExponentialAngular MAIS.O5Regular MAIS.O5ReluAnalyticSlope
open MAIS.O5ResonantEndpoint MAIS.O5AnalyticSlope

namespace MAIS.O5ReluSelection
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]

private theorem zero_limit_and_hit_zero_eq_zero_tail (rate : ℝ) (p v : ℝ → Params I G)
    (htraj : Traj rate p v) (hzero : Tendsto p atTop (𝓝 0))
    {a : ℝ} (ha : 0 ≤ a) (hA : p a = 0) :
    ∀ t ≥ a, p t = 0 := by
  let E := fun t => objective rate (p t)
  let B := objective rate (0 : Params I G)
  have hT : Tendsto E atTop (𝓝 B) := ((continuous_objective rate).tendsto _).comp hzero
  have hMono : AntitoneOn E (Ici 0) :=
    objective_antitone_of_integral_velocity rate 0 p v htraj.1 htraj.2.1 htraj.2.2.1 htraj.2.2.2
  have hE (t : ℝ) (ht : a ≤ t) : E t = B := by
    have hUpper := hMono ha (ha.trans ht) ht
    change E t ≤ objective rate (p a) at hUpper
    rw [hA] at hUpper
    exact le_antisymm hUpper (le_of_tendsto hT ((eventually_ge_atTop t).mono fun u hu => hMono (ha.trans ht) (ha.trans (ht.trans hu)) hu))
  have hAE : ∀ᵐ t : ℝ, a < t → v t = 0 := by
    filter_upwards [ae_hasDerivAt_energy_on_tail rate 0 p v htraj.1 htraj.2.1 htraj.2.2.1] with t ht htA
    have hN : ∀ᶠ u in 𝓝 t, a < u := Ioi_mem_nhds htA
    have hDer : HasDerivAt E 0 t := (hasDerivAt_const t B).congr_of_eventuallyEq
      (hN.mono fun u hu => hE u hu.le)
    have hNorm : normSq (v t) = 0 := by
      linarith only [(ht (ha.trans_lt htA)).unique hDer]
    have hle := norm_sq_le_normSq (v t)
    rw [hNorm] at hle
    have hn : ‖v t‖ = 0 := by nlinarith only [hle,norm_nonneg (v t)]
    exact norm_eq_zero.mp hn
  intro t ht
  have hEq := htraj.2.2.2 a t ha ht
  have hInt : (∫ z in a..t, v z) = 0 := by
    simp only [intervalIntegral.integral_of_le ht]
    have hAE0 : v =ᵐ[volume.restrict (Ioc a t)] (fun _ => (0 : Params I G)) := by
      filter_upwards [ae_restrict_of_ae hAE,ae_restrict_mem measurableSet_Ioc] with z hz hz'
      exact hz hz'.1
    exact (integral_congr_ae hAE0).trans (integral_zero _ _)
  rw [hInt,hA,sub_zero] at hEq
  exact hEq.symm

theorem terminal_relu_of_analytic_slope (rate : ℝ) (p v : ℝ → Params I G)
    (hRate : 0 < rate) (hKL : SmallFiniteDimensionalAnalyticSlope) (htraj : Traj rate p v) :
    HasTerminalLogits p := by
  obtain ⟨q,hq⟩ := relu_parameter_limit_of_analytic_slope rate 0 hRate hKL
    p v htraj.1 htraj.2.1 htraj.2.2.1 htraj.2.2.2
  by_cases hqn : q = 0
  · have hzero := hqn ▸ hq
    by_cases hh : ∃ a ≥ 0, p a = 0
    · obtain ⟨a,ha,hA⟩ := hh
      exact Or.inl ((eventually_ge_atTop a).mono fun t ht => by
        change centeredLogits (p t) = 0
        rw [zero_limit_and_hit_zero_eq_zero_tail rate p v htraj hzero ha hA t ht]
        exact MAIS.SelectionUniformFace.centeredLogits_zero)
    · have hs (t : ℝ) (ht : 0 ≤ t) : 0 < normSq (p t) := by
        apply lt_of_le_of_ne (normSq_nonneg _)
        intro he
        have hn := norm_sq_le_normSq (p t)
        rw [← he] at hn
        have hz : ‖p t‖ = 0 := by nlinarith only [hn,norm_nonneg (p t)]
        exact hh ⟨t,ht,norm_eq_zero.mp hz⟩
      obtain ⟨c,hc,hCorr,hGap⟩ := correlation_tendsto_of_zero_limit rate 0 p v
        htraj.1 hzero hs htraj.2.1 htraj.2.2.1 htraj.2.2.2
      by_cases hc' : c = rate
      · exact terminalLogits_on_resonant_zero_collapse rate 0 p v hKL hRate htraj.1
          hs hzero (hc' ▸ hCorr) htraj.2.1 htraj.2.2.1 htraj.2.2.2
      · exact terminalLogits_on_nonresonant_zero_collapse rate 0 (rate-c) p v
          (sub_pos.mpr (lt_of_le_of_ne hc hc')) hs htraj.1 hzero hGap
          htraj.2.1 htraj.2.2.1 htraj.2.2.2
  · have hc := critical_of_tendsto_of_integral_velocity rate 0 p v
      htraj.1 htraj.2.1 htraj.2.2.1 htraj.2.2.2 hRate.le hq
    exact terminal_nonzero_parameter hRate hqn hc hq

variable [DecidableEq G] [Nontrivial G] [Nonempty I]

theorem gaussian_relu_real_time_law_of_analytic_slope {τ : ℝ≥0} (hτ : 0 < τ)
    {rate : ℝ} (hr : 0 < rate) (hKL : SmallFiniteDimensionalAnalyticSlope)
    (p v : MAIS.SelectionAllOff.Seed I G → ℝ → Params I G)
    (hm : ∀ t, Measurable (fun s => p s t))
    (htraj : ∀ s, p s 0 = MAIS.SelectionAllOff.init s ∧ Traj rate (p s) (v s)) :
    ∃ (limit : MAIS.SelectionAllOff.Seed I G → Key G → ℝ) (exceptions : Set ℝ),
      exceptions.Countable ∧
      (∀ ε ∉ exceptions, IsProbabilityMeasure (MAIS.SelectionLaw.law
        (MAIS.SelectionAllOff.law τ) ε limit) ∧
        ∀ event, Tendsto (fun t : ℝ => MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε
          (fun x => weight G (p x t)) event) atTop
          (𝓝 (MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε limit event))) ∧
      ∀ ε ∉ exceptions, 0 < ε →
        ε * (∑ j : Species G, (dim G j.val : ℝ)) < min rate (κ G / 2) →
        0 < MAIS.SelectionGaussianQuantitative.p1 I G τ ∧
        ((2:ℝ≥0∞)⁻¹)^(2 * Fintype.card I * Fintype.card G) ≤
          MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε limit {∅} ∧
        MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε limit {∅} ≤
          1 - ENNReal.ofReal (MAIS.SelectionGaussianQuantitative.p1 I G τ) ∧
        ∀ S : Set (Key G), MAIS.SelectionLaw.law (MAIS.SelectionAllOff.law τ) ε limit ≠
          Measure.dirac S :=
  gaussian_real_time_law_quantitative hτ hr p v hm htraj
    (fun s => terminal_relu_of_analytic_slope rate (p s) (v s) hr hKL (htraj s).2)

#print axioms terminal_relu_of_analytic_slope
#print axioms gaussian_relu_real_time_law_of_analytic_slope
end
end MAIS.O5ReluSelection
