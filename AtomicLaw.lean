module

public import DiscreteKKT

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Dictionary.Table
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {w : ι → ℝ}

def law (w : ι → ℝ) : Measure ι :=
  ∑ i, ENNReal.ofReal (w i) • Measure.dirac i

theorem law_prob (h : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) : IsProbabilityMeasure (law w) := by
  constructor
  rw [law,Measure.finsetSum_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => h i),h1,ENNReal.ofReal_one]

theorem real_law (h : ∀ i, 0 ≤ w i) (S : Set ι) :
    (law w).real S = ∑ i, if i ∈ S then w i else 0 := by
  unfold Measure.real law
  rw [Measure.finsetSum_apply,ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [Measure.smul_apply,Measure.dirac_apply_of_mem hi,hi,ENNReal.toReal_ofReal (h i)]
    simp [Measure.smul_apply,Measure.dirac_apply,hi]
  intro i _
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

theorem real_point (h : ∀ i, 0 ≤ w i) (i : ι) : (law w).real {i} = w i := by
  simp [real_law h]

theorem real_map {α : Type*} [MeasurableSpace α] (h : ∀ i, 0 ≤ w i)
    (f : ι → α) (S : Set α) (hs : MeasurableSet S) :
    ((law w).map f).real S = ∑ i, if f i ∈ S then w i else 0 := by
  rw [Measure.real_def,Measure.map_apply (measurable_of_countable f) hs]
  exact real_law h (f ⁻¹' S)

end Dictionary.Table
