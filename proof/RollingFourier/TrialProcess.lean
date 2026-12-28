module
public import RollingFourier.ProposalProcess

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
noncomputable section

/-- A fresh Bernoulli trial coin with actual probability α. -/
def trialWeight (α : ℝ) (b : Bool) : ℝ := if b then α else 1-α

lemma trialWeight_nonneg (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (b : Bool) :
    0 ≤ trialWeight α b := by cases b <;> simp [trialWeight,hα0,sub_nonneg.mpr hα1]

lemma trialWeight_total (α : ℝ) : ∑ b : Bool, trialWeight α b = 1 := by
  simp [trialWeight]

def trialPMF (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : PMF Bool :=
  lawPMF (trialWeight α) (trialWeight_nonneg α hα0 hα1) (trialWeight_total α)

def coinValue (b : Bool) : ℝ := if b then 1 else 0

lemma coinValue_bounds (b : Bool) : coinValue b ∈ Set.Icc (0:ℝ) 1 := by
  cases b <;> norm_num [coinValue]

lemma trial_coin_mean (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (i : ℕ) :
    (∫ ω : ℕ → Bool, coinValue (ω i) ∂Measure.infinitePi (fun _ : ℕ =>
      (trialPMF α hα0 hα1).toMeasure)) = α := by
  let ν := Measure.infinitePi (fun _ : ℕ => (trialPMF α hα0 hα1).toMeasure)
  have H := Measure.infinitePi_map_eval (fun _ : ℕ => (trialPMF α hα0 hα1).toMeasure) i
  rw [← integral_map (measurable_pi_apply i).aemeasurable (measurable_of_finite coinValue).aestronglyMeasurable,H]
  unfold trialPMF
  rw [law_integral]
  simp [trialWeight,coinValue]

/-- Actual weighted trial process. The weight at position i is fixed
by the strict-past coin filtration (with any originally supplied
proposal list considered as fixed parameters). In particular it can
be the unused amount times the before-quota indicator. The trial
probability and independence are derived from the genuine product law,
not assumed as the desired weighted deviation bound. -/
theorem actual_trial_weight_tail (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (B : ℝ≥0) (w : ℕ → (ℕ → Bool) → ℝ)
    (hw : ∀ i, StronglyMeasurable[(prefixFiltration : Filtration ℕ
      (inferInstance : MeasurableSpace (ℕ → Bool))) i] (w i))
    (hw01 : ∀ i ω, w i ω ∈ Set.Icc (0:ℝ) (B:ℝ))
    (N : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    (Measure.infinitePi (fun _ : ℕ => (trialPMF α hα0 hα1).toMeasure)).real
      {ω | δ ≤ ∑ i ∈ range N, w i ω*(coinValue (ω i)-α)} ≤
      Real.exp (-δ^2/(2*(N:ℝ)*(B:ℝ)^2)) := by
  exact weighted_trial_tail prefixFiltration (fun i ω => coinValue (ω i)) w α B
    (fun i => MeasurableSpace.comap (fun ω : ℕ → Bool => ω i) inferInstance)
    coord_in_next (fun i => ((measurable_of_finite coinValue).comp (comap_measurable _)).stronglyMeasurable)
    hw (fresh_coord_independent (trialPMF α hα0 hα1))
    (trial_coin_mean α hα0 hα1) (fun _ ω => coinValue_bounds _) hα0 hα1 hw01 N δ hδ

end
end MultiplicationBudget.RollingFourier
