module
public import RollingFourier.LevelSuccess
public import RollingFourier.HistoryWeightedTrial
public import RollingFourier.TrialCosts

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory Finset
open scoped NNReal
noncomputable section
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

def historyTrial (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (ω : Experiment A) (i : ℕ) : ℝ :=
  if (historyAt W allowed i ω).accepted < W ∧ ω.1 i = true then 1 else 0

def historyTrialProbability (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (α : ℝ) (ω : Experiment A) (i : ℕ) : ℝ :=
  if (historyAt W allowed i ω).accepted < W then α else 0

def historySampled (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (ω : Experiment A) (i : ℕ) : Prop :=
  (historyAt W allowed i ω).accepted < W ∧ ω.1 i=true ∧
    allowed (historyAt W allowed i ω) (ω.2 (historyAt W allowed i ω).proposals.length)=true

open Classical in
def historyOrdinary (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (ω : Experiment A) (N : ℕ) : Finset ℕ :=
  (range N).filter fun i => ¬historySampled W allowed ω i

theorem history_weighted_deviation_tail (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (p : PMF A) (W : ℕ) (allowed : RevealedHistory A → A → Bool)
    (cost : RevealedHistory A → ℝ) (B : ℝ≥0)
    (hcost : ∀ h, cost h ∈ Set.Icc (0:ℝ) (B:ℝ))
    (N : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    (experimentMeasure α hα0 hα1 p).real
      {ω | δ ≤ ∑ i ∈ range N, cost (historyAt W allowed i ω) *
        (historyTrial W allowed ω i-historyTrialProbability W allowed α ω i)} ≤
      Real.exp (-δ^2/(2*(N:ℝ)*(B:ℝ)^2)) := by
  classical
  have H := weighted_trial_whole_experiment α hα0 hα1 p W allowed cost B hcost N δ hδ
  have heq (ω : Experiment A) (i : ℕ) :
      cost (historyAt W allowed i ω)*(historyTrial W allowed ω i-historyTrialProbability W allowed α ω i) =
        (if (revealHistory W allowed ω.1 ω.2 i).accepted < W
          then cost (revealHistory W allowed ω.1 ω.2 i) else 0)*(coinValue (ω.1 i)-α) := by
    unfold historyTrial historyTrialProbability historyAt coinValue
    by_cases h : (revealHistory W allowed ω.1 ω.2 i).accepted < W <;>
      cases ω.1 i <;> simp [h]
  simp_rw [heq]
  exact H

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem history_ordinary_cost (W N : ℕ) (allowed : RevealedHistory A → A → Bool)
    (ω : Experiment A) (cost : RevealedHistory A → ℝ) (α Δ : ℝ)
    (hα0 : 0 ≤ α) (hα : α ≤ 1/2) (hΔ : 0 ≤ Δ)
    (hcost : ∀ h, 0 ≤ cost h)
    (hdev : ∑ i ∈ range N, cost (historyAt W allowed i ω) *
      (historyTrial W allowed ω i-historyTrialProbability W allowed α ω i) ≤ Δ) :
    (∑ i ∈ range N, cost (historyAt W allowed i ω)) ≤
      2*((∑ i ∈ historyOrdinary W allowed ω N, cost (historyAt W allowed i ω))+Δ) := by
  classical
  apply candidate_ordinary_cost (range N) (fun i => cost (historyAt W allowed i ω))
    (historyTrialProbability W allowed α ω) (historyTrial W allowed ω)
    (historyOrdinary W allowed ω N) α Δ
  · unfold historyOrdinary; exact filter_subset _ _
  · exact fun i _ => hcost _
  · intro i _
    unfold historyTrialProbability
    split
    · exact le_rfl
    · exact hα0
  · exact hα
  · exact hΔ
  · intro i _
    unfold historyTrial
    split <;> norm_num
  · intro i hi
    have hs : historySampled W allowed ω i := by
      by_contra H
      exact (mem_sdiff.1 hi).2 (by unfold historyOrdinary; exact mem_filter.2 ⟨(mem_sdiff.1 hi).1, H⟩)
    unfold historyTrial
    simp [hs.1,hs.2.1]
  · exact hdev

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem history_rejection_ordinary_charge (W N : ℕ) (allowed : RevealedHistory A → A → Bool)
    (ω : Experiment A) (cost : RevealedHistory A → ℝ)
    (α C Wold s₀ Δw Δr : ℝ)
    (hα0 : 0 ≤ α) (hα : α ≤ 1/2) (hC : 0 ≤ C) (hWold : 0 < Wold)
    (hΔw : 0 ≤ Δw) (hcost : ∀ h, 0 ≤ cost h)
    (hdev : ∑ i ∈ range N, cost (historyAt W allowed i ω) *
      (historyTrial W allowed ω i-historyTrialProbability W allowed α ω i) ≤ Δw)
    (hr : ((historyAt W allowed N ω).rejected:ℝ) ≤
      (∑ i ∈ range N, α*(C*(cost (historyAt W allowed i ω)+s₀)/Wold))+Δr) :
    ((historyAt W allowed N ω).rejected:ℝ) ≤
      C*α/Wold*(2*((∑ i ∈ historyOrdinary W allowed ω N, cost (historyAt W allowed i ω))+Δw)+
      (N:ℝ)*s₀)+Δr := by
  have H := history_ordinary_cost W N allowed ω cost α Δw hα0 hα hΔw hcost hdev
  calc
    _ ≤ _ := hr
    _ = C*α/Wold*((∑ i ∈ range N, cost (historyAt W allowed i ω))+(N:ℝ)*s₀)+Δr := by
      congr 1
      have h1 : ∑ i ∈ range N, α * (C * (cost (historyAt W allowed i ω) + s₀) / Wold) =
          ∑ i ∈ range N, (C * α / Wold * cost (historyAt W allowed i ω) + C * α / Wold * s₀) :=
        sum_congr rfl fun i _ => by ring
      rw [h1, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
      ring
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left H _) (by positivity)) _

end
end MultiplicationBudget.RollingFourier
