module
public import RollingFourier.PairMartingale

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
noncomputable section
variable {Ω A : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- The predictable event that no previously observed integer value
occurs more than B times. Only values in the finite source support
need to be checked. -/
def noExcess (Y : ℕ → Ω → A) (v : A → ℤ) (i : ℕ) (B : ℝ) : Set Ω :=
  {ω | ∀ a : A, (∑ j ∈ range i, if v (Y j ω)=v a then (1:ℝ) else 0) ≤ B}

omit [StandardBorelSpace Ω] in
lemma noExcess_measurable (ℱ : Filtration ℕ mΩ)
    (Y : ℕ → Ω → A) (v : A → ℤ) (i : ℕ) (B : ℝ)
    (hY : ∀ j < i, Measurable[ℱ i] (Y j)) : MeasurableSet[ℱ i] (noExcess Y v i B) := by
  classical
  rw [show noExcess Y v i B = ⋂ a : A, {ω |
    (∑ j ∈ range i, if v (Y j ω)=v a then (1:ℝ) else 0) ≤ B} by ext ω; simp [noExcess]]
  apply MeasurableSet.iInter
  intro a
  apply measurableSet_le _ measurable_const
  apply Finset.measurable_fun_sum
  intro j hj
  exact Measurable.ite
    (((measurable_of_finite v).comp (hY j (mem_range.1 hj))) (MeasurableSet.singleton _))
    measurable_const measurable_const

omit mΩ [StandardBorelSpace Ω] [MeasurableSpace A] [MeasurableSingletonClass A] in
lemma noExcess_all_values (Y : ℕ → Ω → A) (v : A → ℤ) (i : ℕ) (B : ℝ)
    (hB : 0 ≤ B) (ω : Ω) (hω : ω ∈ noExcess Y v i B) (a : ℤ) :
    (∑ j ∈ range i, if v (Y j ω)=a then (1:ℝ) else 0) ≤ B := by
  classical
  by_cases h : ∃ j : A, v j = a
  · obtain ⟨j,rfl⟩ := h
    exact hω j
  · have H (j : ℕ) : v (Y j ω) ≠ a := fun he => h ⟨Y j ω,he⟩
    simp [H,hB]

/-- The actual stopped unordered-pair counting process for fixed sum z.
It ignores any new pair count after an earlier excessive multiplicity.
For independent fresh observations, each bounded new increment has
conditional mean at most i cap and centered Azuma-Hoeffding tail.
The only distributional premise is the atom cap of the proposal law. -/
theorem stopped_pair_process_tail (ℱ : Filtration ℕ mΩ)
    (Y : ℕ → Ω → A) (v : A → ℤ) (c : ℕ → MeasurableSpace Ω)
    (hc : ∀ i, c i ≤ ℱ (i+1))
    (hY : ∀ i, Measurable[c i] (Y i))
    (hInd : ∀ i, Indep (c i) (ℱ i) μ)
    (cap : ℝ) (hcap0 : 0 ≤ cap)
    (hcap : ∀ i a, μ.real {ω | v (Y i ω)=a} ≤ cap)
    (z : ℤ) (B : ℝ≥0) (N : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    μ.real {ω | (∑ i ∈ range N, (i:ℝ)*cap)+δ ≤
      ∑ i ∈ range N, (noExcess Y v i B).indicator
        (fun ω => ∑ j ∈ range i, if v (Y j ω)+v (Y i ω)=z then (1:ℝ) else 0) ω} ≤
      Real.exp (-δ^2/(2*(N:ℝ)*(B:ℝ)^2)) := by
  classical
  let E := fun i => noExcess Y v i B
  let X := fun i => (E i).indicator
        (fun ω => ∑ j ∈ range i, if v (Y j ω)+v (Y i ω)=z then (1:ℝ) else 0)
  have hprev (i j : ℕ) (hj : j < i) : Measurable[ℱ i] (Y j) :=
    (hY j).mono ((hc j).trans (ℱ.mono hj)) le_rfl
  have hE (i : ℕ) : MeasurableSet[ℱ i] (E i) :=
    noExcess_measurable ℱ Y v i B (hprev i)
  have hXi (i : ℕ) : StronglyMeasurable[ℱ (i+1)] (X i) := by
    apply Measurable.stronglyMeasurable
    apply Measurable.indicator _ ((ℱ.mono (Nat.le_succ i)) _ (hE i))
    apply Finset.measurable_fun_sum
    intro j hj
    have h₁ := (measurable_of_finite v).comp
      ((hprev i j (mem_range.1 hj)).mono (ℱ.mono (Nat.le_succ i)) le_rfl)
    have h₂ := (measurable_of_finite v).comp ((hY i).mono (hc i) le_rfl)
    exact Measurable.ite ((h₁.add h₂) (MeasurableSet.singleton z))
      measurable_const measurable_const
  have hbounded (i : ℕ) : ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0:ℝ) (B:ℝ) :=
    ae_of_all _ (stopped_pair_increment_bound Y v (fun ω => v (Y i ω)) i z B B.coe_nonneg
      (E i) (fun ω hω a => noExcess_all_values Y v i B B.coe_nonneg ω hω a))
  have hmean (i : ℕ) (_ : i < N) : μ[X i | ℱ i] ≤ᵐ[μ] fun _ => (i:ℝ)*cap :=
    stopped_pair_conditional_mean (ℱ i) (c i) (ℱ.le i) ((hc i).trans (ℱ.le (i+1)))
      (hInd i) Y v (fun ω => v (Y i ω)) z cap hcap0 i (hprev i)
      ((measurable_of_finite v).comp (hY i)) (hcap i) (E i) (hE i)
  exact stopped_count_upper_tail ℱ X B hXi hbounded cap N δ hδ hmean

end
end MultiplicationBudget.RollingFourier
