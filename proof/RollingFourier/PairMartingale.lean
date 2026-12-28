module
public import RollingFourier.PairConditional

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
noncomputable section
variable {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A bounded adapted pair-count increment centered by its actual
conditional expectation has an Azuma-Hoeffding bound. No assumption of
sub-Gaussian increments is made. The predictable conditional mean
bounds obtained from stopped_pair_conditional_mean can be substituted
into the final inequality. -/
theorem stopped_count_tail (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ) (B : ℝ≥0)
    (hX : ∀ i, StronglyMeasurable[ℱ (i+1)] (X i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0:ℝ) (B:ℝ))
    (N : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    μ.real {ω | δ ≤ ∑ i ∈ range N, (X i ω-(μ[X i | ℱ i]) ω)} ≤
      Real.exp (-δ^2/(2*(N:ℝ)*(B:ℝ)^2)) := by
  let Y : ℕ → Ω → ℝ := fun j => match j with
    | 0 => 0
    | i+1 => fun ω => X i ω-(μ[X i | ℱ i]) ω
  let C : ℕ → ℝ≥0 := fun j => match j with | 0 => 0 | _+1 => B^2
  have hY : StronglyAdapted ℱ Y := by
    intro i
    cases i with
    | zero => exact stronglyMeasurable_zero
    | succ i => exact (hX i).sub (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ i)))
  have hG (i : ℕ) :
      HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (Y (i+1)) (C (i+1)) μ :=
    conditional_centered_subgaussian (ℱ i) (ℱ.le i) (X i) B
      ((hX i).mono (ℱ.le (i+1))).measurable (hb i)
  have H := measure_sum_ge_le_of_hasCondSubgaussianMGF hY
    (show HasSubgaussianMGF (Y 0) (C 0) μ from HasSubgaussianMGF.zero)
    (N+1) (fun i _ => hG i) hδ
  have hYsum (ω : Ω) : (∑ i ∈ range (N+1), Y i ω) = ∑ i ∈ range N, (X i ω-(μ[X i | ℱ i]) ω) := by
    rw [Finset.sum_range_succ']
    simp [Y]
  simp_rw [hYsum] at H
  have hsum : (∑ i ∈ range (N+1), C i) = N • B^2 := by
    rw [Finset.sum_range_succ']
    simp [C]
  rw [hsum,nsmul_eq_mul,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_pow] at H
  simpa [mul_assoc] using H

/-- Substitute the predictable conditional mean bound before bounding
the upper tail. This turns the actual stopped pair martingale into the
paper's uncentered pair-count upper estimate. -/
theorem stopped_count_upper_tail (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ) (B : ℝ≥0)
    (hX : ∀ i, StronglyMeasurable[ℱ (i+1)] (X i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0:ℝ) (B:ℝ))
    (cap : ℝ) (N : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hmean : ∀ i < N, μ[X i | ℱ i] ≤ᵐ[μ] fun _ => (i:ℝ)*cap) :
    μ.real {ω | (∑ i ∈ range N, (i:ℝ)*cap)+δ ≤ ∑ i ∈ range N, X i ω} ≤
      Real.exp (-δ^2/(2*(N:ℝ)*(B:ℝ)^2)) := by
  have hterms : ∀ᵐ ω ∂μ, ∀ i ∈ range N, (μ[X i | ℱ i]) ω ≤ (i:ℝ)*cap := by
    rw [ae_all_iff]
    intro i
    by_cases hi : i ∈ range N
    · exact (hmean i (mem_range.1 hi)).mono (fun _ H _ => H)
    · exact ae_of_all _ fun _ h => (hi h).elim
  have hsub : ∀ᵐ ω ∂μ, ((∑ i ∈ range N, (i:ℝ)*cap)+δ ≤ ∑ i ∈ range N, X i ω) →
      δ ≤ ∑ i ∈ range N, (X i ω-(μ[X i | ℱ i]) ω) := by
    filter_upwards [hterms] with ω hω h
    rw [sum_sub_distrib]
    linarith [sum_le_sum hω]
  calc
    _ ≤ μ.real {ω | δ ≤ ∑ i ∈ range N, (X i ω-(μ[X i | ℱ i]) ω)} :=
      by
        apply ENNReal.toReal_mono (measure_ne_top μ _)
        apply measure_mono_ae
        filter_upwards [hsub] with ω hω
        exact hω
    _ ≤ _ := stopped_count_tail ℱ X B hX hb N δ hδ

end
end MultiplicationBudget.RollingFourier
