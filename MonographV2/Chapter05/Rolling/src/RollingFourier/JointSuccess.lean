module
public import RollingFourier.SupportCount

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory Finset
noncomputable section
variable {Ω I : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- All conditional-on-history checks for the current fixed level can
be imposed simultaneously whenever the sum of their true failure
probabilities is <1. No independence of bad events is required, so
this is compatible with joint occupancy, multiplicity, pair,
frequency, quota and weighted-trial tests on one proposal list. -/
theorem exists_joint_success (S : Finset I) (bad : I → Set Ω) (r : I → ℝ)
    (hbound : ∀ i ∈ S, μ.real (bad i) ≤ r i)
    (htotal : ∑ i ∈ S, r i < 1) :
    ∃ ω, ∀ i ∈ S, ω ∉ bad i := by
  have H : μ.real (⋃ i ∈ S, bad i) < 1 :=
    ((measureReal_biUnion_finset_le S bad).trans (sum_le_sum hbound)).trans_lt htotal
  by_contra! hn
  have heq : (⋃ i ∈ S, bad i) = Set.univ := by
    ext ω
    obtain ⟨i,hi,hω⟩ := hn ω
    simp only [Set.mem_iUnion,Set.mem_univ,iff_true]
    exact ⟨i,hi,hω⟩
  rw [heq] at H
  simp at H

/-- Failure estimates obtained from the common-list events remain
valid if additional checks on the same level are included. This
explicitly permits sequentially choosing successful realizations
after each prior preparation history is fixed. -/
theorem two_joint_success (bad₁ bad₂ : Set Ω) (r₁ r₂ : ℝ)
    (h₁ : μ.real bad₁ ≤ r₁) (h₂ : μ.real bad₂ ≤ r₂)
    (h : r₁+r₂ < 1) : ∃ ω, ω ∉ bad₁ ∧ ω ∉ bad₂ := by
  have H := ((measureReal_union_le bad₁ bad₂).trans (add_le_add h₁ h₂)).trans_lt h
  by_contra! hn
  have heq : bad₁ ∪ bad₂ = Set.univ := by
    ext ω
    exact ⟨fun _ => Set.mem_univ _,fun _ => by by_cases h1 : ω ∈ bad₁; exact Or.inl h1; exact Or.inr (hn ω h1)⟩
  rw [heq] at H
  simp at H

end
end MultiplicationBudget.RollingFourier
