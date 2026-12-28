module
public import RollingFourier.HistoryProbability
public import RollingFourier.ConditionalTail

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
noncomputable section

variable {Ω B : Type} [mΩ : MeasurableSpace Ω] [Countable B]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

omit mΩ [Countable B] in
/-- A function measurable with respect to the sigma-algebra generated
by the full history value is constant on each history fiber. -/
lemma comap_fiber_constant (H : Ω → B) (X : Ω → ℝ)
    (hX : Measurable[MeasurableSpace.comap H ⊤] X) (ω ω' : Ω)
    (h : H ω = H ω') : X ω = X ω' := by
  have hset := hX (MeasurableSet.singleton (X ω))
  obtain ⟨S,_,hS⟩ := hset
  have hmem : ω ∈ H ⁻¹' S := by rw [hS]; exact rfl
  have hmem' : ω' ∈ H ⁻¹' S := by
    change H ω' ∈ S
    rw [← h]
    exact hmem
  rw [hS] at hmem'
  exact hmem'.symm

/-- Per-history integral bounds imply the actual a.e. conditional
expectation bound on the history-generated sigma-algebra. Zero-mass
histories cause no issue because the set of histories is countable.
This proves the step from the exact revealed-history cylinder
factorization to the weighted trial and rejection martingales. -/
theorem history_conditional_bound (H : Ω → B) (hm : MeasurableSpace.comap H ⊤ ≤ mΩ)
    (X : Ω → ℝ) (hint : Integrable X μ) (b : B → ℝ)
    (hbound : ∀ h : B,
      (∫ ω in {ω | H ω = h}, X ω ∂μ) ≤ b h * μ.real {ω | H ω = h}) :
    μ[X | MeasurableSpace.comap H ⊤] ≤ᵐ[μ] fun ω => b (H ω) := by
  let m := MeasurableSpace.comap H (⊤ : MeasurableSpace B)
  let Y := μ[X | m]
  have hY : Measurable[m] Y := stronglyMeasurable_condExp.measurable
  have hpos : ∀ᵐ ω ∂μ, ∀ h : B, μ {u | H u = h} = 0 → H ω ≠ h := by
    rw [ae_all_iff]
    intro h
    by_cases hh : μ {u | H u = h} = 0
    · filter_upwards [(measure_eq_zero_iff_ae_notMem.1 hh)] with ω hω _
      exact hω
    · exact ae_of_all _ fun _ h => (hh h).elim
  filter_upwards [hpos] with ω hω
  let E := {u | H u = H ω}
  have hE : MeasurableSet[m] E := ⟨{H ω},MeasurableSpace.measurableSet_top,rfl⟩
  have he0 : μ E ≠ 0 := fun he => hω (H ω) he rfl
  have her : 0 < μ.real E := ENNReal.toReal_pos he0 (measure_ne_top μ _)
  have hconst : ∀ u ∈ E, Y u = Y ω := fun u hu => comap_fiber_constant H Y hY u ω hu
  have H₁ : (∫ u in E, Y u ∂μ) = μ.real E * Y ω := by
    rw [setIntegral_congr_fun (hm _ hE) hconst,setIntegral_const,smul_eq_mul]
  have H₂ := setIntegral_condExp hm hint hE
  change (∫ u in E, Y u ∂μ) = _ at H₂
  rw [H₁] at H₂
  have H₃ := hbound (H ω)
  change (∫ u in E, X u ∂μ) ≤ _ at H₃
  rw [← H₂] at H₃
  change Y ω ≤ b (H ω)
  exact le_of_mul_le_mul_right (by rwa [mul_comm (μ.real E)] at H₃) her

end
end MultiplicationBudget.RollingFourier
