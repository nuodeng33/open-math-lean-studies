module
public import RollingFourier.Empirical

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory Finset
noncomputable section

variable {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- Finite Fubini for the actual frequency exceptional set E(ω).
This identity is valid for the finite iid product sampling measure.
It avoids any problematic conditioning on later acceptance checks. -/
theorem finite_frequency_fubini (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Ω → Set ℝ) (hE : ∀ ω, MeasurableSet (E ω)) :
    (∑ ω, μ.real {ω} * (volume.restrict (Set.Icc (0:ℝ) 1)).real (E ω)) =
      ∫ t in Set.Icc (0:ℝ) 1, μ.real {ω | t ∈ E ω} := by
  classical
  let ν := volume.restrict (Set.Icc (0:ℝ) 1)
  have hpt (t : ℝ) :
      μ.real {ω | t ∈ E ω} =
        ∑ ω, (E ω).indicator (fun _ : ℝ => μ.real {ω}) t := by
    rw [show {ω | t ∈ E ω} = ↑(univ.filter (fun ω => t ∈ E ω)) by ext ω; simp]
    rw [← sum_measureReal_singleton]
    rw [sum_filter]
    apply sum_congr rfl
    intro ω _
    by_cases h : t ∈ E ω <;> simp [h]
  simp_rw [hpt]
  rw [integral_finsetSum univ (fun ω _ => (integrable_indicator_iff (hE ω)).2
    (show IntegrableOn (fun _ : ℝ => μ.real {ω}) (E ω) ν from
      (show Integrable (fun _ : ℝ => μ.real {ω}) ν from continuous_const.integrableOn_Icc).integrableOn))]
  apply sum_congr rfl
  intro ω _
  rw [integral_indicator_const _ (hE ω),smul_eq_mul,mul_comm]

/-- The measure of bad-frequency sets can be controlled by the
pointwise-frequency failure probability. This is the precise finite Fubini
and Markov step of ROLLING-POOLS §4 (5). -/
theorem frequency_markov (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Ω → Set ℝ) (hE : ∀ ω, MeasurableSet (E ω)) (ρ η : ℝ)
    (hη : 0 < η) (hpoint : ∀ t ∈ Set.Icc (0:ℝ) 1, μ.real {ω | t ∈ E ω} ≤ ρ) :
    μ.real {ω | η ≤ (volume.restrict (Set.Icc (0:ℝ) 1)).real (E ω)} ≤ ρ/η := by
  classical
  let ν := volume.restrict (Set.Icc (0:ℝ) 1)
  have hpt (t : ℝ) :
      μ.real {ω | t ∈ E ω} =
        ∑ ω, (E ω).indicator (fun _ : ℝ => μ.real {ω}) t := by
    rw [show {ω | t ∈ E ω} = ↑(univ.filter (fun ω => t ∈ E ω)) by ext ω; simp]
    rw [← sum_measureReal_singleton,sum_filter]
    apply sum_congr rfl
    intro ω _
    by_cases h : t ∈ E ω <;> simp [h]
  have hi : Integrable (fun t => μ.real {ω | t ∈ E ω}) ν := by
    simp_rw [hpt]
    exact integrable_finsetSum univ (fun ω _ => (integrable_indicator_iff (hE ω)).2
      ((show Integrable (fun _ : ℝ => μ.real {ω}) ν from continuous_const.integrableOn_Icc).integrableOn))
  have hbound : ∑ ω, μ.real {ω}*ν.real (E ω) ≤ ρ := by
    rw [finite_frequency_fubini μ E hE]
    have H := integral_mono_ae hi
      (show Integrable (fun _ : ℝ => ρ) ν from continuous_const.integrableOn_Icc)
      ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hpoint))
    simpa [ν,integral_const] using H
  apply (le_div_iff₀ hη).2
  rw [show {ω | η ≤ ν.real (E ω)} = ↑(univ.filter (fun ω => η ≤ ν.real (E ω))) by ext ω; simp]
  rw [← sum_measureReal_singleton,sum_mul]
  calc
    _ ≤ ∑ ω ∈ univ.filter (fun ω => η ≤ ν.real (E ω)), μ.real {ω}*ν.real (E ω) :=
      sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (mem_filter.1 hω).2 measureReal_nonneg
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => mul_nonneg measureReal_nonneg measureReal_nonneg)).trans hbound

end
end MultiplicationBudget.RollingFourier
