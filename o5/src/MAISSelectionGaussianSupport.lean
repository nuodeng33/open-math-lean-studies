module

public import MAISSelectionLaw
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

/-!
# Positive-mass events for the O5 selection law

Uniformly present empty and nonempty key-set events give separate lower bounds
on the two limiting probabilities. The initialization results use finite
products of full-support scalar measures.
-/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace MAIS.SelectionGaussianSupport

section FullSupport

variable {I : Type*} [Fintype I]

theorem product_box_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (box : I → Set ℝ) (hopen : ∀ i, IsOpen (box i)) (hne : ∀ i, (box i).Nonempty) :
    0 < (Measure.pi (fun _ : I => μ)) (Set.pi univ box) := by
  rw [Measure.pi_pi]
  exact bot_lt_iff_ne_bot.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
    (hopen i).measure_ne_zero μ (hne i))

theorem product_ball_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (x : I → ℝ) {r : ℝ} (hr : 0 < r) : 0 < (Measure.pi (fun _ : I => μ)) (Metric.ball x r) := by
  rw [ball_pi _ hr]
  exact product_box_pos μ _ (fun _ => Metric.isOpen_ball) (fun i => ⟨x i, Metric.mem_ball_self hr⟩)

theorem product_isOpenPosMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] :
    (Measure.pi (fun _ : I => μ)).IsOpenPosMeasure := by
  constructor
  intro U hU hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  exact ((product_ball_pos μ x hr).trans_le (measure_mono hsub)).ne'

/-- The input weights in the selected coordinates are all strictly negative. -/
def negativeOrthant (inputs : Finset I) : Set (I → ℝ) :=
  {x | ∀ i ∈ inputs, x i < 0}

theorem product_negativeOrthant_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (inputs : Finset I) : 0 < (Measure.pi (fun _ : I => μ)) (negativeOrthant inputs) := by
  classical
  let box (i : I) : Set ℝ := if i ∈ inputs then Iio 0 else univ
  have heq : negativeOrthant inputs = Set.pi univ box := by
    ext x
    simp only [negativeOrthant, mem_setOf_eq, mem_univ_pi]
    constructor
    · intro hx i
      by_cases hi : i ∈ inputs <;> simp [box, hi, hx]
    · intro hx i hi
      simpa [box, hi] using hx i
  rw [heq]
  apply product_box_pos μ box
  · intro i
    by_cases hi : i ∈ inputs <;> simp [box, hi, isOpen_Iio, isOpen_univ]
  · intro i
    refine ⟨-1, ?_⟩
    by_cases hi : i ∈ inputs <;> simp [box, hi]

end FullSupport

section Gaussian

open ProbabilityTheory

variable {I : Type*} [Fintype I]

/-- Independent real normal coordinates with mean zero and standard deviation `τ`. -/
noncomputable def iidGaussian (I : Type*) [Fintype I] (τ : ℝ≥0) : Measure (I → ℝ) :=
  Measure.pi (fun _ : I => gaussianReal 0 (τ ^ 2))

instance iidGaussian_isProbabilityMeasure (τ : ℝ≥0) : IsProbabilityMeasure (iidGaussian I τ) := by
  unfold iidGaussian
  infer_instance

theorem gaussianReal_isOpenPosMeasure (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal m v).IsOpenPosMeasure :=
  (gaussianReal_absolutelyContinuous' m hv).isOpenPosMeasure

theorem iidGaussian_isOpenPosMeasure {τ : ℝ≥0} (hτ : 0 < τ) : (iidGaussian I τ).IsOpenPosMeasure := by
  letI := gaussianReal_isOpenPosMeasure 0 (pow_ne_zero 2 hτ.ne')
  exact product_isOpenPosMeasure (gaussianReal 0 (τ ^ 2))

theorem iidGaussian_open_pos {τ : ℝ≥0} (hτ : 0 < τ) {U : Set (I → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) : 0 < iidGaussian I τ U := by
  letI : (iidGaussian I τ).IsOpenPosMeasure := iidGaussian_isOpenPosMeasure hτ
  exact hU.measure_pos _ hne

theorem iidGaussian_ball_pos {τ : ℝ≥0} (hτ : 0 < τ) (x : I → ℝ) {r : ℝ} (hr : 0 < r) :
    0 < iidGaussian I τ (Metric.ball x r) :=
  iidGaussian_open_pos hτ Metric.isOpen_ball ⟨x, Metric.mem_ball_self hr⟩

theorem iidGaussian_negativeOrthant_pos {τ : ℝ≥0} (hτ : 0 < τ) (inputs : Finset I) :
    0 < iidGaussian I τ (negativeOrthant inputs) := by
  letI := gaussianReal_isOpenPosMeasure 0 (pow_ne_zero 2 hτ.ne')
  exact product_negativeOrthant_pos (gaussianReal 0 (τ ^ 2)) inputs

end Gaussian

section LimitingLaw

open MAIS.SelectionLaw

variable {Ω ι T : Type*} [MeasurableSpace Ω] [Finite ι] {l : Filter T} [l.NeBot]
  [l.IsCountablyGenerated]

/-- Initialization events with uniform-in-time empty and nonempty key sets
give quantitative bounds on the limiting empty-set mass, and preclude any
Dirac law. The pointwise inclusions encode the separation of the events. -/
theorem limit_law_bounds_of_empty_nonempty (μ : Measure Ω) [IsProbabilityMeasure μ]
    {weight : T → Ω → ι → ℝ} {limit : Ω → ι → ℝ}
    (hw : ∀ t i, Measurable (fun x => weight t x i))
    (ht : ∀ x i, Tendsto (fun t => weight t x i) l (𝓝 (limit x i)))
    {ε : ℝ} (hε : ε ∉ exceptionalThresholds μ limit) {A B : Set Ω}
    (hA : 0 < μ A) (hB : 0 < μ B)
    (hEmpty : ∀ t, ∀ x ∈ A, keySet ε (weight t) x = ∅)
    (hNonempty : ∀ t, ∀ x ∈ B, (keySet ε (weight t) x).Nonempty) :
    μ A ≤ law μ ε limit {∅} ∧ law μ ε limit {∅} ≤ 1 - μ B ∧
      ∀ S : Set ι, law μ ε limit ≠ Measure.dirac S := by
  let E : Set (Set ι) := {∅}
  let ν := law μ ε limit
  have hE : MeasurableSet E := measurableSet_singleton _
  have hlimit := measurable_limit hw ht
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_keySet ε hlimit).aemeasurable).2 inferInstance
  have hAt (t : T) : μ A ≤ law μ ε (weight t) E := by
    rw [law, Measure.map_apply (measurable_keySet ε (hw t)) hE]
    exact measure_mono fun x hx => mem_singleton_iff.mpr (hEmpty t x hx)
  have hBt (t : T) : μ B ≤ law μ ε (weight t) Eᶜ := by
    rw [law, Measure.map_apply (measurable_keySet ε (hw t)) hE.compl]
    exact measure_mono fun x hx h => (hNonempty t x hx).ne_empty (mem_singleton_iff.mp h)
  have hA' : μ A ≤ ν E := ge_of_tendsto' (x := l) (tendsto_law_apply μ hw hlimit ht hε E) hAt
  have hB' : μ B ≤ ν Eᶜ := ge_of_tendsto' (x := l) (tendsto_law_apply μ hw hlimit ht hε Eᶜ) hBt
  change μ A ≤ ν E ∧ ν E ≤ 1 - μ B ∧ ∀ S : Set ι, ν ≠ Measure.dirac S
  refine ⟨hA', ?_, ?_⟩
  · apply ENNReal.le_sub_of_add_le_right (measure_ne_top μ B)
    calc
      ν E + μ B ≤ ν E + ν Eᶜ := add_le_add_right hB' _
      _ = 1 := (measure_add_measure_compl hE).trans measure_univ
  · intro S hdirac
    by_cases hSE : S ∈ E
    · have hn : S ∉ Eᶜ := by simpa using hSE
      have hz : ν Eᶜ = 0 := by rw [hdirac, Measure.dirac_apply, indicator_of_notMem hn]
      exact (hB.trans_le hB').ne' hz
    · have hz : ν E = 0 := by rw [hdirac, Measure.dirac_apply, indicator_of_notMem hSE]
      exact (hA.trans_le hA').ne' hz

/-- Outside a countable exceptional set, every threshold with the two
positive-mass witnesses has a non-Dirac limit law. -/
theorem exists_countable_exception_nonDirac (μ : Measure Ω) [IsProbabilityMeasure μ]
    {weight : T → Ω → ι → ℝ} {limit : Ω → ι → ℝ}
    (hw : ∀ t i, Measurable (fun x => weight t x i))
    (ht : ∀ x i, Tendsto (fun t => weight t x i) l (𝓝 (limit x i))) (thresholds : Set ℝ)
    (hwitness : ∀ ε ∈ thresholds, ∃ A B : Set Ω, 0 < μ A ∧ 0 < μ B ∧
      (∀ t, ∀ x ∈ A, keySet ε (weight t) x = ∅) ∧
      (∀ t, ∀ x ∈ B, (keySet ε (weight t) x).Nonempty)) :
    ∃ excluded : Set ℝ, excluded.Countable ∧
      ∀ ε ∈ thresholds \ excluded, ∀ S : Set ι, law μ ε limit ≠ Measure.dirac S := by
  refine ⟨exceptionalThresholds μ limit, countable_exceptionalThresholds μ (measurable_limit hw ht), ?_⟩
  intro ε hε
  obtain ⟨A, B, hA, hB, hEmpty, hNonempty⟩ := hwitness ε hε.1
  exact (limit_law_bounds_of_empty_nonempty (l := l) μ hw ht hε.2 hA hB hEmpty hNonempty).2.2

end LimitingLaw

/-- An inactive orthant and a nonempty-detection ball give quantitative
non-Dirac bounds for the actual iid Gaussian initialization. -/
theorem iidGaussian_limit_law_bounds_of_orthant_ball {I ι T : Type*} [Fintype I] [Finite ι]
    {l : Filter T} [l.NeBot] [l.IsCountablyGenerated] {τ : ℝ≥0} (hτ : 0 < τ)
    {weight : T → (I → ℝ) → ι → ℝ} {limit : (I → ℝ) → ι → ℝ}
    (hw : ∀ t i, Measurable (fun x => weight t x i))
    (ht : ∀ x i, Tendsto (fun t => weight t x i) l (𝓝 (limit x i)))
    {ε : ℝ} (hε : ε ∉ SelectionLaw.exceptionalThresholds (iidGaussian I τ) limit)
    (inputs : Finset I) (center : I → ℝ) {r : ℝ} (hr : 0 < r)
    (hEmpty : ∀ t, ∀ x ∈ negativeOrthant inputs, SelectionLaw.keySet ε (weight t) x = ∅)
    (hNonempty : ∀ t, ∀ x ∈ Metric.ball center r, (SelectionLaw.keySet ε (weight t) x).Nonempty) :
    iidGaussian I τ (negativeOrthant inputs) ≤ SelectionLaw.law (iidGaussian I τ) ε limit {∅} ∧
      SelectionLaw.law (iidGaussian I τ) ε limit {∅} ≤ 1 - iidGaussian I τ (Metric.ball center r) ∧
      ∀ S : Set ι, SelectionLaw.law (iidGaussian I τ) ε limit ≠ Measure.dirac S :=
  limit_law_bounds_of_empty_nonempty (l := l) (iidGaussian I τ) hw ht hε
    (iidGaussian_negativeOrthant_pos hτ inputs) (iidGaussian_ball_pos hτ center hr) hEmpty hNonempty

#print axioms product_box_pos
#print axioms product_ball_pos
#print axioms product_isOpenPosMeasure
#print axioms product_negativeOrthant_pos
#print axioms iidGaussian_isProbabilityMeasure
#print axioms gaussianReal_isOpenPosMeasure
#print axioms iidGaussian_isOpenPosMeasure
#print axioms iidGaussian_open_pos
#print axioms iidGaussian_ball_pos
#print axioms iidGaussian_negativeOrthant_pos
#print axioms limit_law_bounds_of_empty_nonempty
#print axioms exists_countable_exception_nonDirac
#print axioms iidGaussian_limit_law_bounds_of_orthant_ball

end MAIS.SelectionGaussianSupport
