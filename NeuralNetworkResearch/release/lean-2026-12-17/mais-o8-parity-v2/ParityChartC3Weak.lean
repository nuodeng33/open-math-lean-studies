import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
/-! # Appendix C.5: weak comparison and measurable densities. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal NNReal BoundedContinuousFunction

def WeakTests (μs : ℕ → Measure ℝ) (μ : Measure ℝ) : Prop :=
  ∀ f : ℝ →ᵇ ℝ≥0, Tendsto (fun n : ℕ => ∫⁻ s, f s ∂μs n) atTop (𝓝 (∫⁻ s, f s ∂μ))

theorem measure_le_of_tests {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : ℝ →ᵇ ℝ≥0, (∫⁻ x, f x ∂μ) ≤ ∫⁻ x, f x ∂ν) : μ ≤ ν := by
  apply le_iff.mpr
  intro S hS
  rw [hS.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top _ _)]
  apply iSup_le
  intro K
  apply iSup_le
  intro hkS
  apply iSup_le
  intro hK
  refine (le_of_tendsto_of_tendsto' (HasOuterApproxClosed.tendsto_lintegral_apprSeq hK μ)
      (HasOuterApproxClosed.tendsto_lintegral_apprSeq hK ν) (fun n => h (hK.apprSeq n))).trans (measure_mono hkS)

theorem weak_le_limit {μs νs : ℕ → Measure ℝ} {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : WeakTests μs μ) (hν : WeakTests νs ν)
    (h : ∀ᶠ n in atTop, μs n ≤ νs n) : μ ≤ ν := by
  apply measure_le_of_tests
  intro f
  exact le_of_tendsto_of_tendsto (hμ f) (hν f) (h.mono fun _ h => lintegral_mono' h le_rfl)

theorem weak_add_const {μs : ℕ → Measure ℝ} {μ : Measure ℝ} (hμ : WeakTests μs μ)
    (δ : Measure ℝ) : WeakTests (fun n => μs n + δ) (μ+δ) := by
  intro f
  simp only [lintegral_add_measure]
  exact (hμ f).add tendsto_const_nhds

theorem weak_smul_const {μs : ℕ → Measure ℝ} {μ : Measure ℝ} (hμ : WeakTests μs μ)
    (C : ℝ≥0∞) (hC : C ≠ ∞) : WeakTests (fun n => C • μs n) (C • μ) := by
  intro f
  simp only [lintegral_smul_measure,smul_eq_mul]
  exact ENNReal.Tendsto.const_mul (hμ f) (Or.inr hC)

theorem density_ae_le {α : Type*} [MeasurableSpace α] {ν : Measure α} {f g : α → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hfi : ν.withDensity f ≤ ν.withDensity g)
    (hfin : (ν.withDensity g) univ ≠ ∞) : f ≤ᵐ[ν] g := by
  let U := {x | g x < f x}
  have hU : MeasurableSet U := measurableSet_lt hg hf
  have hcal : (∫⁻ x in U, f x ∂ν) ≤ ∫⁻ x in U, g x ∂ν := by
    rw [←withDensity_apply _ hU,←withDensity_apply _ hU]
    exact hfi U
  have hgin : (∫⁻ x in U, g x ∂ν) ≠ ∞ := by
    rw [←withDensity_apply _ hU]
    exact ne_top_of_le_ne_top hfin (measure_mono (subset_univ U))
  have he : g =ᵐ[ν.restrict U] f := ae_eq_of_ae_le_of_lintegral_le
    (by filter_upwards [ae_restrict_mem hU] with x hx; exact hx.le)
    hgin hf.aemeasurable hcal
  filter_upwards [(ae_restrict_iff' hU).mp he] with x hx
  exact le_of_not_gt (fun ht => (ne_of_lt ht) (hx ht))

#print axioms weak_le_limit
#print axioms density_ae_le

theorem weak_tests_survival {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {S : ℕ → Set X} (hS : ∀ n, MeasurableSet (S n)) (hf : Antitone S)
    {x : ℕ → X → ℝ} {y : X → ℝ} (hx : ∀ n, Measurable (x n)) (hy : Measurable y)
    (hlim : ∀ z ∈ ⋂ n, S n, Tendsto (fun n => x n z) atTop (𝓝 (y z))) :
    WeakTests (fun n => Measure.map (x n) (μ.restrict (S n)))
      (Measure.map y (μ.restrict (⋂ n, S n))) := by
  intro f
  have hfm : Measurable (fun s : ℝ => (f s : ℝ≥0∞)) :=
    ENNReal.continuous_coe.measurable.comp f.continuous.measurable
  have hF : MeasurableSet (⋂ n, S n) := MeasurableSet.iInter hS
  simp_rw [lintegral_map hfm (hx _),←lintegral_indicator (hS _)]
  rw [lintegral_map hfm hy,←lintegral_indicator hF]
  let bound : ℝ≥0∞ := (nndist f 0 : ℝ≥0)
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => bound)
    (Eventually.of_forall fun n => (hfm.comp (hx n)).indicator (hS n)) ?_ ?_ ?_
  · apply Eventually.of_forall
    intro n
    exact Eventually.of_forall fun z => by
      by_cases hz : z ∈ S n
      · rw [Set.indicator_of_mem hz]
        exact ENNReal.coe_le_coe.mpr (BoundedContinuousFunction.NNReal.upper_bound f (x n z))
      · rw [Set.indicator_of_notMem hz]
        exact zero_le _
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  · apply Eventually.of_forall
    intro z
    by_cases hz : z ∈ ⋂ n, S n
    · simp only [Set.indicator_of_mem ((Set.mem_iInter.mp hz) _),Set.indicator_of_mem hz]
      exact ((ENNReal.continuous_coe.comp f.continuous).tendsto (y z)).comp (hlim z hz)
    · have he : ∃ n, z ∉ S n := by simpa only [mem_iInter,not_forall] using hz
      obtain ⟨N,hN⟩ := he
      rw [Set.indicator_of_notMem hz]
      exact tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n h =>
        (Set.indicator_of_notMem (fun hS => hN (hf h hS)) (fun z' => (f (x n z') : ℝ≥0∞))).symm)

#print axioms weak_tests_survival

end MAIS.CoinLine.ParityChart
