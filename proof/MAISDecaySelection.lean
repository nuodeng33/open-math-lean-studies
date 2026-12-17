module

public import MAISDecayAligned
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

/-! The complete two-event theorem (Theorem 4). The coordinate Gaussian
support argument is adapted from the independent audit TestEmpty.lean at
8fff73ad0b91b8daf3c4072b30c8f20969cbf73f, now for general finite width types. -/
namespace MAIS.Decay
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

def iidGaussian (ι G : Type*) [Fintype ι] [Fintype G] (τ : ℝ) : Measure (Weights ι G) :=
  let P := Measure.pi fun _ : ι => Measure.pi fun _ : G => gaussianReal 0 ⟨τ^2,sq_nonneg _⟩
  P.prod (P.prod P)

theorem iidGaussian_full (ι G : Type*) [Fintype ι] [Fintype G] {τ : ℝ} (hτ : 0 < τ) :
    (iidGaussian ι G τ).IsOpenPosMeasure := by
  have hv : (⟨τ^2,sq_nonneg _⟩ : ℝ≥0) ≠ 0 :=
    (show (0:ℝ≥0) < ⟨τ^2,sq_nonneg _⟩ from show (0:ℝ) < τ^2 by positivity).ne'
  let D := gaussianReal 0 (⟨τ^2,sq_nonneg _⟩ : ℝ≥0)
  let R := Measure.pi fun _ : G => D
  let W := Measure.pi fun _ : ι => R
  letI : IsProbabilityMeasure D := ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 (⟨τ^2,sq_nonneg _⟩ : ℝ≥0)
  letI : IsProbabilityMeasure R := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : G => D)))
  letI : IsProbabilityMeasure W := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : ι => R)))
  letI : IsProbabilityMeasure (W.prod W) := inferInstance
  haveI : D.IsOpenPosMeasure := (gaussianReal_absolutelyContinuous' 0 hv).isOpenPosMeasure
  haveI : R.IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : G => D)
  haveI : W.IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : ι => R)
  haveI : (W.prod W).IsOpenPosMeasure := Measure.prod.instIsOpenPosMeasure
  exact Measure.prod.instIsOpenPosMeasure (μ:=W) (ν:=W.prod W)

/-- The open sets are uniform over all decay rates at or above threshold.
No group character list, sign vector, chamber permanence or support estimate
is an extra hypothesis. The conclusion quantifies over all complete flows. -/
theorem group_decay_selection (G : Type) [Group G] [Fintype G] [Nontrivial G]
    (ι : Type*) [Fintype ι] [Nonempty ι]
    (h : ∃! H : Subgroup G, H.index = 2)
    {ε : ℝ} (hε : 0 < ε) (he : ε < Real.sqrt 2 * decayThreshold G) :
    ∃ (χ : G → ℝ) (U V : Set (Weights ι G)),
      IsSign χ ∧ (∀ φ, IsSign φ → φ = χ) ∧ {signC χ} ∈ characterClasses G ∧
      IsOpen U ∧ U.Nonempty ∧ IsOpen V ∧ V.Nonempty ∧ Disjoint U V ∧
      (∀ μ : Measure (Weights ι G), μ.IsOpenPosMeasure → 0 < μ U ∧ 0 < μ V) ∧
      (∀ τ : ℝ, 0 < τ → 0 < iidGaussian ι G τ U ∧ 0 < iidGaussian ι G τ V) ∧
      (∀ z ∈ U, keySet (characterClasses G) ε z = {{signC χ}}) ∧
      (∀ z ∈ V, keySet (characterClasses G) ε z = ∅) ∧
      ∀ r ≥ decayThreshold G, ∀ x v, IsClarkeFlow r x v →
        (x 0 ∈ U → ∀ t : ℝ, 0 ≤ t → keySet (characterClasses G) ε (x t) = {{signC χ}}) ∧
        (x 0 ∈ V → ∀ t : ℝ, 0 ≤ t → keySet (characterClasses G) ε (x t) = ∅) ∧
        ∀ a b c, Tendsto (fun t => predictor (x t) a b c) atTop (𝓝 (Fintype.card G : ℝ)⁻¹) := by
  obtain ⟨χ,hχ,hm,hn⟩ := (decayThreshold_eq_universal_iff_sign (G:=G)).mp
    (decayThreshold_eq_universal_iff_index_two.mpr h.exists)
  have s : IsSign χ := ⟨hχ,hm,hn⟩
  obtain ⟨U,hu,hu',hd,hi,hf⟩ := s.sign_chamber (ι:=ι) h hε he
  have hμ (μ : Measure (Weights ι G)) (_ : μ.IsOpenPosMeasure) :
      0 < μ U ∧ 0 < μ (inactive ι G) :=
    ⟨hu.measure_pos μ hu',inactive_positive μ⟩
  refine ⟨χ,U,inactive ι G,s,fun _ q => s.eq_of_unique_kernel q h,s.sign_class,hu,hu',
    inactive_open,inactive_nonempty,hd,hμ,fun _ ht => hμ _ (iidGaussian_full _ _ ht),hi,
    fun z hz => inactive_keySet hz _ hε,fun r hr x v hφ =>
    ⟨hf r hr x v hφ,fun h0 t ht => ?_,hφ.uniform_prediction hr⟩⟩
  rw [hφ.inactive_rigidity h0 t ht]
  exact inactive_keySet (inactive_scale h0 (Real.exp_pos _)) _ hε

#print axioms iidGaussian_full
#print axioms group_decay_selection
end
end MAIS.Decay
