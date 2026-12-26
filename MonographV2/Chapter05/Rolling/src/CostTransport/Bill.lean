module

public import CostTransport.Slice

@[expose] public section
namespace MultiplicationBudget.CostTransport
open ReverseBounds StableProfiles CostFlatness Finset MeasureTheory Filter
noncomputable section

def localBill (P : Sample) (i : ℕ) (t : ℝ) (e : ℝ → ℝ) :=
  |2*past P i t-P.c i| + 2 + 2*e t

variable {P : Sample} {K u : ℝ} {e : ℝ → ℝ} {i : ℕ} (h : Flat P K u e)
include h

lemma charge_slice (hi : i ∈ P.s) {t : ℝ}
    (ht : P.field t = 0 ∨ |P.field t-K| ≤ e t) :
    K*(∫ v, bill P K i (t,v)) ≤ (P.g i).ρ t * localBill P i t e := by
  rw [←integral_const_mul,←integral_slice P hi t,←integral_mul_const]
  have integ : Integrable (fun v => density P i (t,v)) :=
    (band_integrable (start P i t) (stop P i t)).const_mul (P.field t/2)
  apply integral_mono_of_nonneg (Eventually.of_forall fun v =>
    mul_nonneg h.scale_pos.le (bill_nonneg ..)) (integ.mul_const _)
  apply Eventually.of_forall
  intro v
  change K*(density P i (t,v)*|v-P.c i/K|) ≤ density P i (t,v) * localBill P i t e
  rw [mul_left_comm]
  rcases (density_nonneg P i (t,v)).eq_or_lt with zero|pos
  · rw [←zero,zero_mul,zero_mul]
  obtain ⟨hp,hv,lo,up⟩ := sheet_mem P hi pos
  exact mul_le_mul_of_nonneg_left
    (local_distance h.scale_pos (ht.resolve_left hp.ne') hv lo up) pos.le

lemma row_bill (hi : i ∈ P.s) :
    K*(∫ p, bill P K i p ∂plane) ≤ deviation P i + 2 + 2*rowError P e i := by
  have parts : Integrable (fun t => (P.g i).ρ t * localBill P i t e) ∧
      (∫ t, (P.g i).ρ t * localBill P i t e) = deviation P i + 2 + 2*rowError P e i := by
    have a := deviation_int P i
    have b := (P.g i).int.mul_const (2:ℝ)
    have c := (h.row_cross i).const_mul (2:ℝ)
    have eq (t : ℝ) : (P.g i).ρ t * localBill P i t e =
        (P.g i).ρ t*|2*past P i t-P.c i|+(P.g i).ρ t*2+2*((P.g i).ρ t*e t) := by
      unfold localBill
      ring
    simp_rw [eq]
    refine ⟨(a.add b).add c,?_⟩
    rw [integral_add (f := fun t =>
      (P.g i).ρ t*|2*past P i t-P.c i|+(P.g i).ρ t*2) (a.add b) c,
      integral_add a b,integral_mul_const,(P.g i).unit,one_mul,integral_const_mul]
    rfl
  rw [integral_prod _ (bill_int P hi K),←integral_const_mul,←parts.2]
  exact integral_mono_ae ((bill_int P hi K).integral_prod_left.const_mul _) parts.1
    (h.cover.mono fun _ ht => charge_slice h hi ht)

theorem total_bill :
    (∑ i ∈ P.s, ∫ p, bill P K i p ∂plane) ≤ 3187*u*P.N := by
  apply le_of_mul_le_mul_left _ h.scale_pos
  rw [mul_sum]
  refine (sum_le_sum fun _ hi => row_bill h hi).trans ?_
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
  have count : (P.s.card:ℝ) ≤ tol P K u := h.count
  have past_bound := h.time_order
  have cross := h.sum_errors
  unfold tol at count past_bound cross
  linarith only [count,past_bound,cross]

end
end MultiplicationBudget.CostTransport
