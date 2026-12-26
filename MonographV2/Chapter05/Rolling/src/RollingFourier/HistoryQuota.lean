module
public import RollingFourier.HistoryRejectionTail
public import RollingFourier.CoinQuota
public import RollingFourier.InfinitePrefix

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
noncomputable section
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Actual quota-failure upper bound for the original trial algorithm.
The crude rejected proposal mass is at most 1/8 at every possible
past history (provided by the small-set/forbidden-list estimates).
With α*N=2W, the conditional rejection means total at most W/4.
The actual rejection martingale allows W/8 deviation; the raw coin
count lower tail and this rejection tail force quota filling. No
success-to-fill assumption or independence of accepted entries. -/
theorem actual_quota_failure_bound (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (p : PMF A) (W N : ℕ) (hW : 0 < W) (hN : 0 < N) (hα : α*(N:ℝ)=2*W)
    (allowed : RevealedHistory A → A → Bool)
    (hsmall : ∀ h, p.toMeasure.real {a | allowed h a=false} ≤ 1/8) :
    (experimentMeasure α hα0 hα1 p).real
      {ω | (historyAt W allowed N ω).accepted ≠ W} ≤
      Real.exp (-(W:ℝ)^2/(8*(N:ℝ))) + Real.exp (-(W:ℝ)^2/(128*(N:ℝ))) := by
  classical
  let μ := experimentMeasure α hα0 hα1 p
  let Ecoin : Set (Experiment A) :=
    {ω | (∑ i : Fin N, coinValue (ω.1 i.val)) ≤ 3*(W:ℝ)/2}
  let Ereject : Set (Experiment A) :=
    {ω | (W:ℝ)/8 ≤ ((historyAt W allowed N ω).rejected:ℝ) -
      ∑ i ∈ range N, α*(1/8:ℝ)}
  have hmean : (∑ i ∈ range N, α*(1/8:ℝ)) = (W:ℝ)/4 := by
    rw [sum_const,card_range,nsmul_eq_mul]
    linarith [hα]
  have hsub : {ω : Experiment A | (historyAt W allowed N ω).accepted ≠ W} ⊆ Ecoin ∪ Ereject := by
    intro ω hω
    by_contra hn
    have hn' : ω ∉ Ecoin ∧ ω ∉ Ereject := not_or.mp hn
    have hc : 3*(W:ℝ)/2 < ∑ i : Fin N, coinValue (ω.1 i.val) := lt_of_not_ge hn'.1
    have hr : ((historyAt W allowed N ω).rejected:ℝ) - (W:ℝ)/4 < (W:ℝ)/8 := by
      have H : ¬ ((W:ℝ)/8 ≤ ((historyAt W allowed N ω).rejected:ℝ) - ∑ i ∈ range N, α*(1/8:ℝ)) := hn'.2
      linarith [lt_of_not_ge H, hmean]
    have hcoins : 3*W ≤ 2*(∑ i ∈ range N, if ω.1 i then 1 else 0) := by
      have Heq : (∑ i : Fin N, coinValue (ω.1 i.val)) =
          ((∑ i ∈ range N, if ω.1 i then 1 else 0 : ℕ):ℝ) := by
        rw [← Fin.sum_univ_eq_sum_range]
        push_cast
        apply sum_congr rfl
        intro i _
        cases ω.1 i.val <;> simp [coinValue]
      rw [Heq] at hc
      exact_mod_cast (show (3:ℝ)*W ≤ 2*((∑ i ∈ range N, if ω.1 i then 1 else 0 : ℕ):ℝ) by linarith)
    have hrejected : 2*(historyAt W allowed N ω).rejected < W := by
      exact_mod_cast (show (2:ℝ)*(historyAt W allowed N ω).rejected < W by linarith)
    exact hω (revealed_quota_filled W allowed ω.1 ω.2 N hcoins hrejected)
  have hcprob : μ.real Ecoin ≤ Real.exp (-(W:ℝ)^2/(8*(N:ℝ))) := by
    let C : Set (Fin N → Bool) := {coin | (∑ i, coinValue (coin i)) ≤ 3*(W:ℝ)/2}
    have heq : Ecoin = ((fun coin : ℕ → Bool => fun i : Fin N => coin i.val) ⁻¹' C) ×ˢ (Set.univ : Set (ℕ → A)) := by
      ext ω
      simp [Ecoin,C]
    unfold μ experimentMeasure
    rw [heq,measureReal_prod_prod,probReal_univ,mul_one,infinite_prefix_event]
    exact coin_quota_tail α hα0 hα1 N W hN hα
  have hrprob : μ.real Ereject ≤ Real.exp (-(W:ℝ)^2/(128*(N:ℝ))) := by
    have H := actual_history_rejection_tail α hα0 hα1 p W allowed (fun _ => 1/8)
      (fun _ => by norm_num) hsmall N ((W:ℝ)/8) (by positivity)
    refine H.trans_eq ?_
    congr 1
    field_simp
    ring
  calc
    _ ≤ μ.real (Ecoin ∪ Ereject) := measureReal_mono hsub
    _ ≤ μ.real Ecoin+μ.real Ereject := measureReal_union_le _ _
    _ ≤ _ := add_le_add hcprob hrprob

end
end MultiplicationBudget.RollingFourier
