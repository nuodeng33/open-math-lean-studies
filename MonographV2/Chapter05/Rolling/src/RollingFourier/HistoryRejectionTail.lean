module
public import RollingFourier.HistoryRejection
public import RollingFourier.PairMartingale

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal
noncomputable section

variable {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The exact Azuma bound with arbitrary predictable history-dependent
conditional mean majorants, not necessarily deterministic multiples of
i. It is obtained from the already proved centered-count inequality. -/
theorem predictable_count_tail (ℱ : Filtration ℕ mΩ)
    (X bound : ℕ → Ω → ℝ) (B : ℝ≥0)
    (hX : ∀ i, StronglyMeasurable[ℱ (i+1)] (X i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0:ℝ) (B:ℝ))
    (N : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hmean : ∀ i < N, μ[X i | ℱ i] ≤ᵐ[μ] bound i) :
    μ.real {ω | δ ≤ (∑ i ∈ range N, X i ω) - (∑ i ∈ range N, bound i ω)} ≤
      Real.exp (-δ^2/(2*(N:ℝ)*(B:ℝ)^2)) := by
  have hterms : ∀ᵐ ω ∂μ, ∀ i ∈ range N, (μ[X i | ℱ i]) ω ≤ bound i ω := by
    rw [ae_all_iff]
    intro i
    by_cases hi : i ∈ range N
    · exact (hmean i (mem_range.1 hi)).mono (fun _ H _ => H)
    · exact ae_of_all _ fun _ h => (hi h).elim
  have hsub : ∀ᵐ ω ∂μ, (δ ≤ (∑ i ∈ range N, X i ω) - (∑ i ∈ range N, bound i ω)) →
      δ ≤ ∑ i ∈ range N, (X i ω-(μ[X i | ℱ i]) ω) := by
    filter_upwards [hterms] with ω hω h
    rw [sum_sub_distrib]
    linarith [sum_le_sum hω]
  calc
    _ ≤ μ.real {ω | δ ≤ ∑ i ∈ range N, (X i ω-(μ[X i | ℱ i]) ω)} := by
      apply ENNReal.toReal_mono (measure_ne_top μ _)
      apply measure_mono_ae
      filter_upwards [hsub] with ω hω
      exact hω
    _ ≤ _ := stopped_count_tail ℱ X B hX hb N δ hδ

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- Actual rejection count is nondecreasing, and the real indicator
increment equals the difference of consecutive real total counts. -/
lemma revealed_rejection_mono (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (i : ℕ) (ω : Experiment A) :
    (historyAt W allowed i ω).rejected ≤ (historyAt W allowed (i+1) ω).rejected := by
  set h := historyAt W allowed i ω
  have H := revealed_retention W allowed ω.1 ω.2 i
  have hle : h.accepted ≤ h.proposals.length := by
    have hc := card_le_card H.1
    simpa [H.2, h, historyAt] using hc
  change h.rejected ≤ (h.advance W allowed (ω.1 i) (ω.2 h.proposals.length)).rejected
  unfold RevealedHistory.rejected RevealedHistory.advance
  by_cases hc : h.accepted < W ∧ ω.1 i=true
  · cases ha : allowed h (ω.2 h.proposals.length) <;> simp [hc]; omega
  · simp [hc]

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem rejectionAt_sum (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (N : ℕ) (ω : Experiment A) :
    (∑ i ∈ range N, rejectionAt W allowed i ω) =
      ((historyAt W allowed N ω).rejected:ℝ) := by
  induction N with
  | zero => simp [historyAt,revealHistory,RevealedHistory.empty,RevealedHistory.rejected]
  | succ i ih =>
    rw [sum_range_succ,ih,rejectionAt,Nat.cast_sub (revealed_rejection_mono W allowed i ω)]
    ring

/-- Actual adaptive rejection process: finite history cylinder
factorization gives true conditional mean bounds, and the genuine
Azuma inequality yields the rejection-count tail. This is §3's
rejection martingale with the next-unread proposal model. -/
theorem actual_history_rejection_tail (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (p : PMF A) (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (bound : RevealedHistory A → ℝ) (hbound0 : ∀ h, 0 ≤ bound h)
    (hbound : ∀ h, p.toMeasure.real {a | allowed h a=false} ≤ bound h)
    (N : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    (experimentMeasure α hα0 hα1 p).real
      {ω | δ ≤ ((historyAt W allowed N ω).rejected:ℝ) -
        ∑ i ∈ range N, α*bound (historyAt W allowed i ω)} ≤
      Real.exp (-δ^2/(2*(N:ℝ))) := by
  have H := predictable_count_tail (μ := experimentMeasure α hα0 hα1 p)
    (historyFiltration W allowed) (rejectionAt W allowed)
    (fun i ω => α*bound (historyAt W allowed i ω)) 1
    (rejectionAt_adapted W allowed)
    (fun i => ae_of_all _ (rejectionAt_bounded W allowed i)) N δ hδ
    (fun i _ => actual_rejection_conditional_bound α hα0 hα1 p W allowed bound hbound0 hbound i)
  simpa [rejectionAt_sum] using H

end
end MultiplicationBudget.RollingFourier
