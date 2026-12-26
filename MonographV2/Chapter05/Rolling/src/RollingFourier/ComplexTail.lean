module
public import RollingFourier.Empirical

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory ProbabilityTheory Finset
noncomputable section
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Two-sided real concentration from the actual iid measure, using
the two signed versions of the same observable. -/
theorem iid_abs_tail (p : PMF A) (f : A → ℝ) (T : ℕ)
    (hf : ∀ a, f a ∈ Set.Icc (-1:ℝ) 1) (ε : ℝ) (hε : 0 ≤ ε) :
    (Measure.pi (fun _ : Fin T => p.toMeasure)).real
      {ω | ε ≤ |∑ i, (f (ω i) - ∫ a, f a ∂p.toMeasure)|} ≤
      2*Real.exp (-ε^2/(2*(T:ℝ))) := by
  let μ := Measure.pi (fun _ : Fin T => p.toMeasure)
  let g := fun ω : Fin T → A => ∑ i, (f (ω i) - ∫ a, f a ∂p.toMeasure)
  have h₁ := iid_centered_tail p f T hf ε hε
  have h₂ := iid_centered_tail p (fun a => -f a) T
    (fun a => ⟨by linarith [(hf a).2],by linarith [(hf a).1]⟩) ε hε
  have hneg : ∀ ω : Fin T → A,
      (∑ i, (-f (ω i) - ∫ a, -f a ∂p.toMeasure)) = -g ω := by
    intro ω
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [integral_neg]
    ring
  simp_rw [hneg] at h₂
  have hsub : {ω | ε ≤ |g ω|} ⊆ {ω | ε ≤ g ω} ∪ {ω | ε ≤ -g ω} := by
    intro ω hω
    change ε ≤ |g ω| at hω
    by_cases hg : 0 ≤ g ω
    · exact Or.inl (by rwa [abs_of_nonneg hg] at hω)
    · exact Or.inr (by rwa [abs_of_nonpos (le_of_not_ge hg)] at hω)
  change μ.real {ω | ε ≤ |g ω|} ≤ _
  calc
    _ ≤ μ.real ({ω | ε ≤ g ω} ∪ {ω | ε ≤ -g ω}) := measureReal_mono hsub
    _ ≤ μ.real {ω | ε ≤ g ω} + μ.real {ω | ε ≤ -g ω} := measureReal_union_le _ _
    _ ≤ _ := by linarith [show μ.real {ω | ε ≤ g ω} ≤ _ from h₁,
                            show μ.real {ω | ε ≤ -g ω} ≤ _ from h₂]

/-- Four one-sided Hoeffding events control the complex empirical sum.
The center c is the exact complex expectation of f. -/
theorem iid_complex_tail (p : PMF A) (f : A → ℂ) (T : ℕ)
    (hf : ∀ a, ‖f a‖ ≤ 1) (c : ℂ)
    (hcre : c.re = ∫ a, (f a).re ∂p.toMeasure)
    (hcim : c.im = ∫ a, (f a).im ∂p.toMeasure)
    (ε : ℝ) (hε : 0 ≤ ε) :
    (Measure.pi (fun _ : Fin T => p.toMeasure)).real
      {ω | ε ≤ ‖∑ i, (f (ω i) - c)‖} ≤
      4*Real.exp (-(ε/2)^2/(2*(T:ℝ))) := by
  let μ := Measure.pi (fun _ : Fin T => p.toMeasure)
  let g := fun ω : Fin T → A => ∑ i, (f (ω i) - c)
  have hr := iid_abs_tail p (fun a => (f a).re) T
    (fun a => abs_le.1 ((Complex.abs_re_le_norm _).trans (hf a))) (ε/2) (by positivity)
  have hi := iid_abs_tail p (fun a => (f a).im) T
    (fun a => abs_le.1 ((Complex.abs_im_le_norm _).trans (hf a))) (ε/2) (by positivity)
  have hre (ω : Fin T → A) : (g ω).re = ∑ i, ((f (ω i)).re - ∫ a, (f a).re ∂p.toMeasure) := by
    simp [g,Complex.re_sum,hcre]
  have him (ω : Fin T → A) : (g ω).im = ∑ i, ((f (ω i)).im - ∫ a, (f a).im ∂p.toMeasure) := by
    simp [g,Complex.im_sum,hcim]
  have hsub : {ω | ε ≤ ‖g ω‖} ⊆ {ω | ε/2 ≤ |(g ω).re|} ∪ {ω | ε/2 ≤ |(g ω).im|} := by
    intro ω hω
    change ε ≤ ‖g ω‖ at hω
    by_contra hn
    simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_le] at hn
    linarith [Complex.norm_le_abs_re_add_abs_im (g ω)]
  change μ.real {ω | ε ≤ ‖g ω‖} ≤ _
  calc
    _ ≤ μ.real ({ω | ε/2 ≤ |(g ω).re|} ∪ {ω | ε/2 ≤ |(g ω).im|}) := measureReal_mono hsub
    _ ≤ μ.real {ω | ε/2 ≤ |(g ω).re|} + μ.real {ω | ε/2 ≤ |(g ω).im|} := measureReal_union_le _ _
    _ ≤ _ := by simp_rw [hre,him]; linarith [hr,hi]

end
end MultiplicationBudget.RollingFourier
