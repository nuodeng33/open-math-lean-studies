module
public import RollingFourier.HistoryRetainedLaw
public import RollingFourier.EmpiricalDeterministic
@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory Finset
open scoped NNReal
noncomputable section
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem level_complete_retained_prefix (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1/2)
    (p : PMF A) (W N : ℕ) (hW : 0 < W) (hN : 0 < N) (hα : α*(N:ℝ)=2*W)
    (allowed : RevealedHistory A → A → Bool)
    (cost : RevealedHistory A → ℝ) (B : ℝ≥0) (hcost : ∀ h, cost h ∈ Set.Icc (0:ℝ) (B:ℝ))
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
    ∃ ω : Experiment A, let h := historyAt W allowed N ω
      ∃ S : Finset (Fin h.proposals.length), S.card = W ∧
        h.accepted = W ∧ h.proposals.length = W+h.rejected ∧
        S.image Fin.val = h.retained ∧ (h.proposals.length:ℝ) < (1+ε)*W ∧
        h.proposals.length ≤ 2*W ∧ ω.2 ∉ bad ∧
        ((h.rejected:ℝ)) ≤ C*α/Wold*(2*((∑ i ∈ historyOrdinary W allowed ω N,
         cost (historyAt W allowed i ω))+Δw)+(N:ℝ)*s₀)+Δr := by
  classical
  obtain ⟨ω,hfill,hreject,hgood,hcharge⟩ := level_complete α hα0 hα1 p W N hW hN hα
    allowed cost B hcost ε hε0 hε1 hsmall C Wold s₀ Δw Δr hC hWold hs₀ hΔw hΔr hdetailed bad η hbad hprob
  obtain ⟨S,hcard,_,hlen,hS⟩ := filled_history_retained W allowed ω.1 ω.2 N hW hfill
  let h := historyAt W allowed N ω
  change h.proposals.length = W+h.rejected at hlen
  have ht : (h.proposals.length:ℝ) < (1+ε)*W := by
    rw [hlen,Nat.cast_add]
    linarith
  have ht2 : h.proposals.length ≤ 2*W := by
    have H := mul_le_mul_of_nonneg_right hε1 (show (0:ℝ) ≤ W by positivity)
    exact_mod_cast (show (h.proposals.length:ℝ) ≤ 2*W by linarith)
  exact ⟨ω,S,hcard,hfill,hlen,hS,ht,ht2,hgood,hcharge⟩
end
end MultiplicationBudget.RollingFourier
