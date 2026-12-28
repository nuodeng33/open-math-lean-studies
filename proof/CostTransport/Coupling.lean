module

public import CostTransport.Uniform

@[expose] public section
namespace MultiplicationBudget.CostTransport
open ReverseBounds StableProfiles CostFlatness Finset MeasureTheory Filter
noncomputable section

/-- The empirical law counts equal costs with their multiplicities. -/
def empirical (P : Sample) (K : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/P.N) • ∑ i ∈ P.s, Measure.dirac (P.c i/K)

def uniform : Measure ℝ := ENNReal.ofReal (1/2) • volume.restrict segment

def plan (P : Sample) (K : ℝ) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (1/P.N) • ∑ i ∈ P.s, column P K i

variable (P : Sample) (K : ℝ)

lemma mapped (f : ℝ × ℝ → ℝ) (hf : Measurable f) :
    (plan P K).map f = ENNReal.ofReal (1/P.N) • ∑ i ∈ P.s, (column P K i).map f := by
  apply Measure.ext
  intro A hA
  rw [plan,Measure.map_apply hf hA]
  simp only [smul_apply,sum_apply,Measure.map_apply hf hA]

theorem first : (plan P K).map Prod.fst = empirical P K := by
  rw [mapped P K _ measurable_fst,empirical]
  exact congrArg (fun μ : Measure ℝ => ENNReal.ofReal (1/P.N) • μ)
    (sum_congr rfl fun _ hi => column_fst P hi K)

theorem second (hn : 0 < P.N) : (plan P K).map Prod.snd = uniform := by
  apply Measure.ext
  intro A hA
  rw [mapped P K _ measurable_snd,uniform]
  simp only [smul_apply,sum_apply,column_snd,
    Measure.map_apply measurable_snd hA,Measure.restrict_apply hA,smul_eq_mul]
  rw [sheet_second P A hA,←mul_assoc,←ENNReal.ofReal_mul (by positivity : 0 ≤ 1/P.N),
    show 1/P.N*(P.N/2) = 1/2 by field_simp]

lemma uniform_probability : IsProbabilityMeasure uniform := by
  refine ⟨?_⟩
  rw [uniform,smul_apply,Measure.restrict_apply_univ,smul_eq_mul,segment,
    Real.volume_Ioc,←ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
  norm_num

lemma plan_probability (hn : 0 < P.N) : IsProbabilityMeasure (plan P K) := by
  refine ⟨?_⟩
  have h := uniform_probability.measure_univ
  rwa [←second P K hn,Measure.map_apply measurable_snd MeasurableSet.univ,
    Set.preimage_univ] at h

lemma empirical_probability (hn : 0 < P.N) : IsProbabilityMeasure (empirical P K) := by
  refine ⟨?_⟩
  rw [←first,Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ]
  exact (plan_probability P K hn).measure_univ

lemma plan_integrable : Integrable gap (plan P K) := by
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  exact integrable_finsetSum_measure.mpr fun _ hi => column_int P hi K

lemma plan_cost : (∫ p, gap p ∂plan P K) =
    1/P.N * ∑ i ∈ P.s, ∫ p, bill P K i p ∂plane := by
  rw [plan,integral_smul_measure,ENNReal.toReal_ofReal (div_nonneg zero_le_one (n_nonneg _)),
    smul_eq_mul,integral_finsetSum_measure (fun i hi => column_int P hi K)]
  simp_rw [column_cost]

end
end MultiplicationBudget.CostTransport
