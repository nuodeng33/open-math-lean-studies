module
public import RollingFourier.PairConditional

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory ProbabilityTheory Finset
noncomputable section
variable {Ω A : Type} [mΩ : MeasurableSpace Ω] 
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Conditional expectation of an observable selected predictably from a
finite set of possible histories. Each candidate observable depends on
a fresh draw independent of the past, and integrals are with respect to
the actual fresh law. This lemma models a history-dependent filter
(LOCAL-FLAG first and conditional second exclusion lists), without
assuming an independent choice of the filtered/rejected events. -/
theorem finite_history_conditional_mean (m c : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (hc : c ≤ mΩ) (hind : Indep c m μ)
    (H : Ω → A) (hH : Measurable[m] H)
    (g : A → Ω → ℝ) (hg : ∀ a, StronglyMeasurable[c] (g a))
    (hgi : ∀ a, Integrable (g a) μ) :
    μ[(fun ω => g (H ω) ω) | m] =ᵐ[μ] fun ω => ∫ a, g (H ω) a ∂μ := by
  classical
  let E := fun a : A => {ω | H ω = a}
  let f := fun a : A => (E a).indicator (g a)
  have hE (a : A) : MeasurableSet[m] (E a) := hH (MeasurableSet.singleton a)
  have hfi (a : A) : Integrable (f a) μ :=
    (integrable_indicator_iff (hm _ (hE a))).2 (hgi a).integrableOn
  have Hfun : (fun ω => g (H ω) ω) = ∑ a : A, f a := by
    funext ω
    rw [Finset.sum_apply, sum_eq_single (H ω)]
    · exact (Set.indicator_of_mem (show ω ∈ E (H ω) from rfl) _).symm
    · intro a _ ha
      exact Set.indicator_of_notMem (by simpa [E,eq_comm] using ha) _
    · intro h
      exact (h (mem_univ _)).elim
  rw [Hfun]
  have Hsum := condExp_finsetSum (s := univ) (fun a _ => hfi a) m
  have Hterm (a : A) : μ[f a | m] =ᵐ[μ] (E a).indicator (fun _ => ∫ ω, g a ω ∂μ) := by
    have H₁ := condExp_indicator (hgi a) (hE a)
    have H₂ := condExp_indep_eq hc hm (hg a) hind
    filter_upwards [H₁,H₂] with ω h₁ h₂
    rw [h₁]
    by_cases h : ω ∈ E a <;> simp [Set.indicator,h,h₂]
  have Hterms : ∀ᵐ ω ∂μ, ∀ a, (μ[f a | m]) ω =
      (E a).indicator (fun _ => ∫ u, g a u ∂μ) ω := by
    rw [ae_all_iff]
    exact Hterm
  filter_upwards [Hsum,Hterms] with ω hω hω'
  rw [hω,Finset.sum_apply]
  simp_rw [hω']
  rw [sum_eq_single (H ω)]
  · exact Set.indicator_of_mem (show ω ∈ E (H ω) from rfl) _
  · intro a _ ha
    exact Set.indicator_of_notMem (by simpa [E,eq_comm] using ha) _
  · intro h
    exact (h (mem_univ _)).elim

/-- The resulting conditional mean obeys the actual history-specific
rejection-probability bound if each fixed history's rejection event
has the mass bound (derived from forbidden_pair_mass). -/
theorem finite_history_conditional_bound (m c : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (hc : c ≤ mΩ) (hind : Indep c m μ)
    (H : Ω → A) (hH : Measurable[m] H)
    (g : A → Ω → ℝ) (hg : ∀ a, StronglyMeasurable[c] (g a))
    (hgi : ∀ a, Integrable (g a) μ)
    (bound : A → ℝ) (hbound : ∀ a, (∫ ω, g a ω ∂μ) ≤ bound a) :
    μ[(fun ω => g (H ω) ω) | m] ≤ᵐ[μ] fun ω => bound (H ω) := by
  filter_upwards [finite_history_conditional_mean (mΩ := mΩ) m c hm hc hind H hH g hg hgi] with ω hω
  rw [hω]
  exact hbound _

end
end MultiplicationBudget.RollingFourier
