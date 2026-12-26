module
public import RollingFourier.HistoryCosts

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory Finset
open scoped NNReal
noncomputable section
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem level_complete (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1/2)
    (p : PMF A) (W N : ℕ) (hW : 0 < W) (hN : 0 < N) (hα : α*(N:ℝ)=2*W)
    (allowed : RevealedHistory A → A → Bool)
    (cost : RevealedHistory A → ℝ) (B : ℝ≥0)
    (hcost : ∀ h, cost h ∈ Set.Icc (0:ℝ) (B:ℝ))
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1/2)
    (hsmall : ∀ h, p.toMeasure.real {a | allowed h a=false} ≤ ε/4)
    (C Wold s₀ Δw Δr : ℝ) (hC : 0 ≤ C) (hWold : 0 < Wold) (hs₀ : 0 ≤ s₀)
    (hΔw : 0 ≤ Δw) (hΔr : 0 ≤ Δr)
    (hdetailed : ∀ h, p.toMeasure.real {a | allowed h a=false} ≤ C*(cost h+s₀)/Wold)
    (bad : Set (ℕ → A)) (η : ℝ)
    (hbad : (Measure.infinitePi (fun _ : ℕ => p.toMeasure)).real bad ≤ η)
    (hprob : Real.exp (-(W:ℝ)^2/(8*(N:ℝ))) +
      Real.exp (-(ε*(W:ℝ)/2)^2/(2*(N:ℝ))) +
      (η+(Real.exp (-Δw^2/(2*(N:ℝ)*(B:ℝ)^2))+
          Real.exp (-Δr^2/(2*(N:ℝ))))) < 1) :
    ∃ ω : Experiment A, (historyAt W allowed N ω).accepted = W ∧
      ((historyAt W allowed N ω).rejected:ℝ) < ε*W ∧ ω.2 ∉ bad ∧
      ((historyAt W allowed N ω).rejected:ℝ) ≤
        C*α/Wold*(2*((∑ i ∈ historyOrdinary W allowed ω N, cost (historyAt W allowed i ω))+Δw)+
        (N:ℝ)*s₀)+Δr := by
  classical
  let μ := experimentMeasure α hα0 (hα1.trans (by norm_num)) p
  let Ew : Set (Experiment A) := {ω | Δw ≤ ∑ i ∈ range N,
    cost (historyAt W allowed i ω)*(historyTrial W allowed ω i-
      historyTrialProbability W allowed α ω i)}
  let Er : Set (Experiment A) := {ω | Δr ≤ ((historyAt W allowed N ω).rejected:ℝ)-
    ∑ i ∈ range N, α*(C*(cost (historyAt W allowed i ω)+s₀)/Wold)}
  have hwprob : μ.real Ew ≤ Real.exp (-Δw^2/(2*(N:ℝ)*(B:ℝ)^2)) :=
    history_weighted_deviation_tail α hα0 _ p W allowed cost B hcost N Δw hΔw
  have hrprob : μ.real Er ≤ Real.exp (-Δr^2/(2*(N:ℝ))) :=
    actual_history_rejection_tail α hα0 _ p W allowed (fun h => C*(cost h+s₀)/Wold)
      (fun h => by have H := (hcost h).1; positivity) hdetailed N Δr hΔr
  have H := level_filled_with_checks_and_history α hα0 (hα1.trans (by norm_num))
    p W N hW hN hα allowed ε hε0 hε1 hsmall bad η hbad (Ew ∪ Er) _
    ((measureReal_union_le _ _).trans (add_le_add hwprob hrprob)) hprob
  obtain ⟨ω,hfill,hreject,hcheck,hgood⟩ := H
  have hgood' := not_or.mp hgood
  have hdev : (∑ i ∈ range N, cost (historyAt W allowed i ω) *
      (historyTrial W allowed ω i-historyTrialProbability W allowed α ω i)) ≤ Δw :=
    (lt_of_not_ge hgood'.1).le
  have hr : ((historyAt W allowed N ω).rejected:ℝ) ≤
      (∑ i ∈ range N, α*(C*(cost (historyAt W allowed i ω)+s₀)/Wold))+Δr := by
    have H0 : ¬ (Δr ≤ ((historyAt W allowed N ω).rejected:ℝ) -
        ∑ i ∈ range N, α*(C*(cost (historyAt W allowed i ω)+s₀)/Wold)) := hgood'.2
    linarith [lt_of_not_ge H0]
  exact ⟨ω,hfill,hreject,hcheck,history_rejection_ordinary_charge W N allowed ω cost α C Wold s₀ Δw Δr
    hα0 hα1 hC hWold hΔw (fun h => (hcost h).1) hdev hr⟩

end
end MultiplicationBudget.RollingFourier
