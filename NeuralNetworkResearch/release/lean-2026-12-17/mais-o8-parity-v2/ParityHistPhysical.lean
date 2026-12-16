import ParityHistMeasurable
import ParityChartC3TrueGuards
import ParityChartC1Analytic
/-! Borel and deterministic guard data for the original two transitions,
including the total measurable extension at a zero readout rate. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History
attribute [local irreducible] pattern live
set_option maxRecDepth 4096
variable {ι : Type} {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
  {mask : ι → Choice} {D : Dynamics ι}

theorem plane_gate_formula (b : OrthonormalBasis (Fin 3) ℝ E3) (i : Site) (x : Plane) :
    g (planeH b x) i = guardA b i*x.1+guardB b i*x.2 := by
  rw [←gate_as_inner,planeH,MeasurableEquiv.apply_symm_apply]
  unfold planeE guardA guardB
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  ring

theorem plane_gate_cont (b : OrthonormalBasis (Fin 3) ℝ E3) (i : Site) :
    Continuous (fun x : Plane => g (planeH b x) i) := by
  simp only [plane_gate_formula]
  fun_prop

theorem guardNumerator_cont (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : Choice) (σ : ℝ) : Continuous (guardNumerator η b m σ) := by
  have hp : Continuous (planeError η b m σ) :=
    continuous_iff_continuousAt.mpr fun z => (planeError_analytic η b m σ z).continuousAt
  exact (continuous_snd.snd.add continuous_const).add (continuous_fst.smul hp)

theorem orthoStep_m (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) (σ : ℝ) :
    Measurable (orthoStep η b m σ) := by
  have hp : Continuous (longError η b m σ) :=
    continuous_iff_continuousAt.mpr fun z => (longError_analytic η b m σ z).continuousAt
  have hq : Continuous (rate η b m σ) :=
    continuous_iff_continuousAt.mpr fun z => (chartRate_analytic η b m σ z).continuousAt
  exact (measurable_fst.mul hq.measurable).prodMk
    ((measurable_snd.fst.add ((measurable_fst.pow_const 2).mul hp.measurable)).prodMk
      (hq.measurable.inv.smul (guardNumerator_cont η b m σ).measurable))

theorem orthoPair_m (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) :
    Measurable (orthoPair η b m) :=
  (orthoStep_m _ _ _ _).comp (orthoStep_m _ _ _ _)

theorem physicalGuards_m (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (mask : ι → Choice) (a : ι) :
    MeasurableSet {z | physicalGuards η b mask a z} := by
  unfold physicalGuards
  rw [Set.setOf_and]
  apply MeasurableSet.inter
  · simp only [Set.setOf_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
    have hq : MeasurableSet {z : Box | 0 < g (planeH b z.2.2) i} :=
      measurableSet_lt measurable_const ((plane_gate_cont b i).comp continuous_snd.snd).measurable
    by_cases h : i ∈ pattern (mask a)
    · simpa [h] using hq
    · simpa [h,Set.compl_setOf] using hq.compl
  · simp only [Set.setOf_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_lt measurable_const
      ((plane_gate_cont b i).comp (guardNumerator_cont η b (mask a) 1)).measurable

theorem physical_borel (hs : IsCompact (slab D))
    (h : ∀ a, History.image D a = orthoPair η b (mask a)) :
    BorelData D (physicalGuards η b mask) :=
  ⟨fun a => h a ▸ orthoPair_m η b (mask a),hs.measurableSet,physicalGuards_m η b mask⟩

theorem physical_unique (hm : ∀ a a', (∀ i : Site, H i = 0 →
      (i ∈ pattern (mask a) ↔ i ∈ pattern (mask a'))) → a = a') :
    UniqueGuards (physicalGuards η b mask) :=
  fun a a' _ ha ha' => hm a a' (fun i hi => (ha.1 i hi).trans (ha'.1 i hi).symm)

end MAIS.CoinLine.ParityChart

