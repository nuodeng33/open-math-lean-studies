module

public import StructureCompetition.MomentComparison.Expectation

/-! Explicit atomic probability laws, including zero weights. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {u : ι → X}

def law (w : ι → ℝ) (u : ι → X) : Measure X :=
  ∑ i, ENNReal.ofReal (w i) • Measure.dirac (u i)

omit [MeasurableSingletonClass X] in
lemma probability_law (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (u : ι → X) :
    IsProbabilityMeasure (law w u) := by
  constructor
  rw [law,sum_apply]
  simp only [smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i),hs,ENNReal.ofReal_one]

lemma law_supported {S : Set X} (w : ι → ℝ) (hu : ∀ i, u i ∈ S) :
    ∀ᵐ x ∂law w u, x ∈ S := by
  apply ae_finsetSum_measure_iff.mpr
  intro i _
  have ha : ENNReal.ofReal (w i) • Measure.dirac (u i) ≪ Measure.dirac (u i) := by
    intro s hs
    rw [smul_apply,hs,smul_zero]
  apply Eventually.filter_mono ha.ae_le
  rw [ae_dirac_eq]
  exact hu i

variable {V : Type*} [NormedAddCommGroup V]

lemma law_integrable (w : ι → ℝ) (u : ι → X) (f : X → V) : Integrable f (law w u) := by
  apply integrable_finsetSum_measure.mpr
  intro i _
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma law_integral [NormedSpace ℝ V] [CompleteSpace V] (hw : ∀ i, 0 ≤ w i)
    (u : ι → X) (f : X → V) : ∫ x, f x ∂law w u = ∑ i, w i • f (u i) := by
  rw [law,integral_finsetSum_measure (integrable_finsetSum_measure.mp (law_integrable w u f))]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hw i)]

end

end StructureCompetition.MomentComparison
