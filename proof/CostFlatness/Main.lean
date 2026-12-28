module

public import CostFlatness.Area

@[expose] public section
namespace MultiplicationBudget.CostFlatness
open ReverseBounds StableProfiles Finset MeasureTheory Filter
noncomputable section

variable {P : Sample} {A : Set ℝ} {K : ℝ}

/-- COST-STABILITY (2)–(4), (6), (9). All estimates refer to
the same subsequence, with no restriction on the gaps of A. -/
theorem flatness (h : Test P A K) :
    let u := Real.sqrt (sigma P A K)
    let Δ := u*(P.N*K)
    volume A < ⊤ ∧ volume.real A ≤ 3*P.N/K ∧
    P.slackSum + P.N + (∫ t in A, (P.field t-K)^2) ≤ residual P A K ∧
    (∫ t, P.field t^2) ≤ 3*(P.N*K) ∧
    (∀ w : ℕ → ℝ, (∀ i ∈ P.s, 0 ≤ w i ∧ w i ≤ 1) →
      ∑ i ∈ P.s, w i*P.Q i ≤ 6*K*(∑ i ∈ P.s, w i) + 24*Δ) ∧
    P.heightSum ≤ 128*P.N*u ∧
    (∑ i ∈ P.s, (P.g i).h*P.Q i) ≤ 792*Δ ∧
    ∑ i ∈ P.s, (∫ t, (P.g i).ρ t * |2*past P i t-P.c i|) ≤ 3181*Δ := by
  have hf := h.flat
  refine ⟨h.area_finite,h.area,?_,hf.control,hf.weighted,?_,hf.neighborhood,hf.time_order⟩
  · have h₁ := fund P (restricted P A K)
    rwa [h.exact_budget,restricted_square,integral_indicator h.measurable] at h₁
  apply le_of_mul_le_mul_left _ h.k_pos
  exact hf.height.trans_eq (by unfold tol;ring)

end
end MultiplicationBudget.CostFlatness
