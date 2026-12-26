module
public import RollingFourier.ConditionalTail

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset
noncomputable section

/-- From the actual trial deviation event, derive precisely the ordinary
cost charging inequality of ROLLING-POOLS §3. Sampling implies trial;
ordinary includes rejected and nontrial gates. No maximum sampling-gate
cost is charged as a substitute for the weighted martingale bound. -/
theorem candidate_ordinary_cost {I : Type} [DecidableEq I] (S : Finset I) (e p trial : I → ℝ)
    (Ord : Finset I) (α Δ : ℝ)
    (hOrd : Ord ⊆ S) (he : ∀ i ∈ S, 0 ≤ e i)
    (hp : ∀ i ∈ S, p i ≤ α) (hα : α ≤ 1/2)
    (_hΔ : 0 ≤ Δ)
    (htrial : ∀ i ∈ S, 0 ≤ trial i)
    (hsampling : ∀ i ∈ S \ Ord, trial i = 1)
    (hdev : ∑ i ∈ S, e i*(trial i-p i) ≤ Δ) :
    (∑ i ∈ S, e i) ≤ 2*((∑ i ∈ Ord, e i)+Δ) := by
  have hpw : ∑ i ∈ S, e i*p i ≤ α*(∑ i ∈ S, e i) := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => (mul_le_mul_of_nonneg_left (hp i hi) (he i hi)).trans_eq (mul_comm _ _)
  have hdev' : ∑ i ∈ S, e i*trial i ≤ α*(∑ i ∈ S, e i)+Δ := by
    simp_rw [mul_sub] at hdev
    rw [sum_sub_distrib] at hdev
    linarith
  have hsam : ∑ i ∈ S \ Ord, e i ≤ ∑ i ∈ S, e i*trial i := by
    calc
      _ = ∑ i ∈ S \ Ord, e i*trial i := by
        apply sum_congr rfl
        intro i hi
        rw [hsampling i hi,mul_one]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i hi _ =>
        mul_nonneg (he i hi) (htrial i hi))
  have H : (∑ i ∈ S \ Ord, e i)+(∑ i ∈ Ord, e i) = ∑ i ∈ S, e i :=
    sum_sdiff hOrd
  have hsum : 0 ≤ ∑ i ∈ S, e i := sum_nonneg he
  have hhalf := mul_le_mul_of_nonneg_right hα hsum
  linarith

/-- The trial probability α=2W/G' is stopped by a predictable indicator.
On the actual deviation event, the number of rejected trials is bounded
using the ordinary unused cost, exactly with the conditional mean bound
in the paper before dividing by W. -/
theorem rejection_charge (R Gp Wold K L α Z C Δ D : ℝ)
    (_hK : 0 ≤ K) (_hL : 0 < L) (hWold : 0 < Wold)
    (hα : 0 ≤ α) (hC : 0 ≤ C)
    (hcost : D ≤ 2*K^2*(R+Δ))
    (hcount : Z ≤ C*α/Wold*(D + Gp*K/L^2)+Δ) :
    Z ≤ C*α/Wold*(2*K^2*(R+Δ)+Gp*K/L^2)+Δ := by
  exact hcount.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (add_le_add_left hcost _) (by positivity)) _)

end
end MultiplicationBudget.RollingFourier
