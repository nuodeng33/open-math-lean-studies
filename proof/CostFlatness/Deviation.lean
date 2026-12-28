module

public import CostFlatness.Centered

@[expose] public section
namespace MultiplicationBudget.CostFlatness
open ReverseBounds StableProfiles Finset MeasureTheory Filter
noncomputable section

namespace Flat

variable {P : Sample} {i : ℕ} {K u : ℝ} {e : ℝ → ℝ} (h : Flat P K u e)
include h

lemma per_row (hi : i ∈ P.s) :
    deviation P i ≤ P.S i + 2 + 4*rowError P e i +
      2*∑ j ∈ P.post i, (P.g i).dev (P.g j) := by
  have hf (j : ℕ) (_ : j ∈ P.post i) := (P.g i).dev_integrable (P.g j) ((P.g i).E (P.g j))
  have hb := (P.g i).int.mul_const (rowBound P e i)
  have he := (h.row_cross i).const_mul (2:ℝ)
  have hg := (integrable_finsetSum _ hf).const_mul (2:ℝ)
  have le := integral_mono_ae (deviation_int P i) ((hb.add he).add hg) (h.pointwise hi)
  refine le.trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (f := fun t => (P.g i).ρ t * rowBound P e i + 2*((P.g i).ρ t*e t))
    (hb.add he) hg,integral_add hb he,integral_mul_const,(P.g i).unit,one_mul,
    integral_const_mul,integral_const_mul,integral_finsetSum _ hf]
  unfold rowBound rowError Row.dev
  ring

/-- COST-STABILITY (9), with an absolute constant. -/
theorem time_order :
    ∑ i ∈ P.s, deviation P i ≤ 3181*tol P K u := by
  refine (sum_le_sum (fun _ hi => h.per_row hi)).trans ?_
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
  have cap : ∑ i ∈ P.s, P.S i ≤ tol P K u := h.reserve
  have count : (P.s.card:ℝ) ≤ tol P K u := h.count
  linarith only [cap,count,h.sum_errors,h.future]

end Flat

end
end MultiplicationBudget.CostFlatness
