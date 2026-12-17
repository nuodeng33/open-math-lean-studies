module

public import MAISSelectionEndpoint
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

/-!
# The probability step for finite MAIS O5 key sets

For a fixed measurable family of weight trajectories, pointwise convergence of
the weights implies convergence of the key-set law away from the countable
union of atoms of the limiting weights.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MAIS.SelectionLaw

variable {Ω ι T : Type*} [MeasurableSpace Ω]

def keySet (ε : ℝ) (weight : Ω → ι → ℝ) (x : Ω) : Set ι :=
  {i | ε ≤ weight x i}

theorem measurable_keySet (ε : ℝ) {weight : Ω → ι → ℝ}
    (hw : ∀ i, Measurable (fun x => weight x i)) : Measurable (keySet ε weight) :=
  measurable_set_iff.mpr fun i => measurableSet_setOf.mp (measurableSet_le measurable_const (hw i))

noncomputable def law (μ : Measure Ω) (ε : ℝ) (weight : Ω → ι → ℝ) : Measure (Set ι) :=
  μ.map (keySet ε weight)

/-- A threshold is exceptional when it has positive probability under some
limiting coordinate distribution. -/
def exceptionalThresholds (μ : Measure Ω) (limit : Ω → ι → ℝ) : Set ℝ :=
  ⋃ i, {ε | 0 < μ {x | limit x i = ε}}

theorem countable_exceptionalThresholds [Countable ι] (μ : Measure Ω) [SFinite μ]
    {limit : Ω → ι → ℝ} (hlimit : ∀ i, Measurable (fun x => limit x i)) :
    (exceptionalThresholds μ limit).Countable :=
  countable_iUnion fun i => Measure.countable_meas_level_set_pos (μ := μ) (hlimit i)

private theorem ae_ne_threshold [Countable ι] {μ : Measure Ω} {limit : Ω → ι → ℝ}
    {ε : ℝ} (hε : ε ∉ exceptionalThresholds μ limit) :
    ∀ᵐ x ∂μ, ∀ i, limit x i ≠ ε := by
  refine ae_all_iff.mpr fun i => ?_
  rw [ae_iff]
  have hzero : μ {x | limit x i = ε} = 0 := by
    apply nonpos_iff_eq_zero.mp
    exact not_lt.mp fun hpos => hε (mem_iUnion.mpr ⟨i, hpos⟩)
  simpa only [not_not] using hzero

/-- The coordinate limit is measurable when the weights converge pointwise
along the countably generated time filter. -/
theorem measurable_limit {l : Filter T} [l.NeBot] [l.IsCountablyGenerated]
    {weight : T → Ω → ι → ℝ} {limit : Ω → ι → ℝ}
    (hw : ∀ t i, Measurable (fun x => weight t x i))
    (ht : ∀ x i, Tendsto (fun t => weight t x i) l (𝓝 (limit x i))) (i : ι) :
    Measurable (fun x => limit x i) :=
  measurable_of_tendsto_metrizable' l (fun t => hw t i) (tendsto_pi_nhds.mpr fun x => ht x i)

/-- The probability of every event in the finite key-set space converges to
its probability under the law of the thresholded limiting weights. -/
theorem tendsto_law_apply [Finite ι] {l : Filter T} [l.IsCountablyGenerated]
    (μ : Measure Ω) [IsFiniteMeasure μ] {weight : T → Ω → ι → ℝ} {limit : Ω → ι → ℝ}
    (hw : ∀ t i, Measurable (fun x => weight t x i))
    (hlimit : ∀ i, Measurable (fun x => limit x i))
    (ht : ∀ x i, Tendsto (fun t => weight t x i) l (𝓝 (limit x i)))
    {ε : ℝ} (hε : ε ∉ exceptionalThresholds μ limit) (event : Set (Set ι)) :
    Tendsto (fun t => law μ ε (weight t) event) l (𝓝 (law μ ε limit event)) := by
  classical
  have hevent : MeasurableSet event := event.to_countable.measurableSet
  simp only [law, Measure.map_apply (measurable_keySet ε (hw _)) hevent,
    Measure.map_apply (measurable_keySet ε hlimit) hevent]
  have hAs (t : T) : MeasurableSet (keySet ε (weight t) ⁻¹' event) :=
    measurable_keySet ε (hw t) hevent
  have hA : MeasurableSet (keySet ε limit ⁻¹' event) := measurable_keySet ε hlimit hevent
  simp_rw [← lintegral_indicator_one (hAs _), ← lintegral_indicator_one hA]
  refine tendsto_lintegral_filter_of_dominated_convergence (1 : Ω → ℝ≥0∞) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun t => measurable_const.indicator (hAs t)
  · exact Eventually.of_forall fun t => ae_of_all μ (indicator_le_self _ _)
  · simpa only [Pi.one_apply, lintegral_one] using measure_ne_top μ univ
  · filter_upwards [ae_ne_threshold hε] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [SelectionEndpoint.eventually_keySet_eq (fun t => weight t x) (limit x) ε
      (ht x) hx] with t h
    change keySet ε (weight t) x = keySet ε limit x at h
    simp only [indicator_apply, mem_preimage, h]

/-- The final probability step for one measurable selection of weight trajectories.
The countable set of excluded thresholds is relative to that family. -/
theorem exists_countable_threshold_exception [Finite ι] {l : Filter T} [l.NeBot]
    [l.IsCountablyGenerated] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {weight : T → Ω → ι → ℝ} {limit : Ω → ι → ℝ}
    (hw : ∀ t i, Measurable (fun x => weight t x i))
    (ht : ∀ x i, Tendsto (fun t => weight t x i) l (𝓝 (limit x i))) :
    ∃ excluded : Set ℝ, excluded.Countable ∧
      ∀ ε ∉ excluded, IsProbabilityMeasure (law μ ε limit) ∧
        ∀ event, Tendsto (fun t => law μ ε (weight t) event) l (𝓝 (law μ ε limit event)) := by
  have hlimit := measurable_limit hw ht
  refine ⟨exceptionalThresholds μ limit, countable_exceptionalThresholds μ hlimit, ?_⟩
  intro ε hε
  exact ⟨(Measure.isProbabilityMeasure_map_iff (measurable_keySet ε hlimit).aemeasurable).2 inferInstance,
    tendsto_law_apply μ hw hlimit ht hε⟩

#print axioms measurable_keySet
#print axioms countable_exceptionalThresholds
#print axioms measurable_limit
#print axioms tendsto_law_apply
#print axioms exists_countable_threshold_exception

end MAIS.SelectionLaw
