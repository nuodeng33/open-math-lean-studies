module
public import RollingFourier.HistoryQuota
public import RollingFourier.HistoryWeightedTrial
public import RollingFourier.JointSuccess

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory Finset
open scoped NNReal ENNReal
noncomputable section
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem level_filled_with_checks_and_history (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (p : PMF A) (W N : ℕ) (hW : 0 < W) (hN : 0 < N) (hα : α*(N:ℝ)=2*W)
    (allowed : RevealedHistory A → A → Bool)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1/2)
    (hsmall : ∀ h, p.toMeasure.real {a | allowed h a=false} ≤ ε/4)
    (bad : Set (ℕ → A)) (η : ℝ)
    (hbad : (Measure.infinitePi (fun _ : ℕ => p.toMeasure)).real bad ≤ η)
    (badHist : Set (Experiment A)) (ηHist : ℝ)
    (hHist : (experimentMeasure α hα0 hα1 p).real badHist ≤ ηHist)
    (hprob : Real.exp (-(W:ℝ)^2/(8*(N:ℝ))) +
      Real.exp (-(ε*(W:ℝ)/2)^2/(2*(N:ℝ))) + (η+ηHist) < 1) :
    ∃ ω : Experiment A, (historyAt W allowed N ω).accepted = W ∧
      ((historyAt W allowed N ω).rejected:ℝ) < ε*W ∧ ω.2 ∉ bad ∧ ω ∉ badHist := by
  classical
  let μ := experimentMeasure α hα0 hα1 p
  let Ecoin : Set (Experiment A) :=
    {ω | (∑ i : Fin N, coinValue (ω.1 i.val)) ≤ 3*(W:ℝ)/2}
  let Ereject : Set (Experiment A) :=
    {ω | ε*(W:ℝ)/2 ≤ ((historyAt W allowed N ω).rejected:ℝ) -
      ∑ i ∈ range N, α*(ε/4)}
  let Ebad : Set (Experiment A) := (Set.univ : Set (ℕ → Bool)) ×ˢ bad
  have hmean : (∑ i ∈ range N, α*(ε/4)) = ε*(W:ℝ)/2 := by
    rw [sum_const,card_range,nsmul_eq_mul]
    calc
      _ = (α*(N:ℝ))*(ε/4) := by ring
      _ = _ := by rw [hα]; ring
  have hcprob : μ.real Ecoin ≤ Real.exp (-(W:ℝ)^2/(8*(N:ℝ))) := by
    let C : Set (Fin N → Bool) := {coin | (∑ i, coinValue (coin i)) ≤ 3*(W:ℝ)/2}
    have heq : Ecoin = ((fun coin : ℕ → Bool => fun i : Fin N => coin i.val) ⁻¹' C) ×ˢ (Set.univ : Set (ℕ → A)) := by
      ext ω
      simp [Ecoin,C]
    unfold μ experimentMeasure
    rw [heq,measureReal_prod_prod,probReal_univ,mul_one,infinite_prefix_event]
    exact coin_quota_tail α hα0 hα1 N W hN hα
  have hrprob : μ.real Ereject ≤ Real.exp (-(ε*(W:ℝ)/2)^2/(2*(N:ℝ))) :=
    actual_history_rejection_tail α hα0 hα1 p W allowed (fun _ => ε/4)
      (fun _ => by positivity) hsmall N (ε*(W:ℝ)/2) (by positivity)
  have hbadprob : μ.real Ebad ≤ η := by
    unfold μ Ebad experimentMeasure
    rw [measureReal_prod_prod,probReal_univ,one_mul]
    exact hbad
  obtain ⟨ω,hcr,hb⟩ := two_joint_success (μ := μ) (Ecoin ∪ Ereject) (Ebad ∪ badHist)
    _ _ ((measureReal_union_le _ _).trans (add_le_add hcprob hrprob))
    ((measureReal_union_le _ _).trans (add_le_add hbadprob hHist)) hprob
  have hcr' : ω ∉ Ecoin ∧ ω ∉ Ereject := not_or.mp hcr
  have hraw : 3*(W:ℝ)/2 < ∑ i : Fin N, coinValue (ω.1 i.val) := lt_of_not_ge hcr'.1
  have hreject : ((historyAt W allowed N ω).rejected:ℝ) < ε*W := by
    have H0 : ¬ (ε*(W:ℝ)/2 ≤ ((historyAt W allowed N ω).rejected:ℝ) - ∑ i ∈ range N, α*(ε/4)) := hcr'.2
    linarith [lt_of_not_ge H0, hmean]
  have hcoins : 3*W ≤ 2*(∑ i ∈ range N, if ω.1 i then 1 else 0) := by
    have Heq : (∑ i : Fin N, coinValue (ω.1 i.val)) =
        ((∑ i ∈ range N, if ω.1 i then 1 else 0 : ℕ):ℝ) := by
      rw [← Fin.sum_univ_eq_sum_range]
      push_cast
      apply sum_congr rfl
      intro i _
      cases ω.1 i.val <;> simp [coinValue]
    rw [Heq] at hraw
    exact_mod_cast (show (3:ℝ)*W ≤ 2*((∑ i ∈ range N, if ω.1 i then 1 else 0 : ℕ):ℝ) by linarith)
  have hreject' : 2*(historyAt W allowed N ω).rejected < W := by
    have H := mul_le_mul_of_nonneg_right hε1 (show (0:ℝ) ≤ W by positivity)
    exact_mod_cast (show (2:ℝ)*(historyAt W allowed N ω).rejected < W by linarith)
  have H := not_or.mp hb
  exact ⟨ω,revealed_quota_filled W allowed ω.1 ω.2 N hcoins hreject',hreject,
    (fun h => H.1 ⟨Set.mem_univ _,h⟩),H.2⟩

end
end MultiplicationBudget.RollingFourier
