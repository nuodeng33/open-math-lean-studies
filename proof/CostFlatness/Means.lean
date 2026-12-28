module

public import CostFlatness.Tolls

@[expose] public section
namespace MultiplicationBudget.CostFlatness
open ReverseBounds StableProfiles Finset MeasureTheory Filter
noncomputable section

def past (P : Sample) (i : ℕ) (t : ℝ) := ∑ j ∈ P.pre i, (P.g j).ρ t
def mean (P : Sample) (i : ℕ) := ∑ j ∈ P.s, (P.g i).E (P.g j)
def rowError (P : Sample) (e : ℝ → ℝ) (i : ℕ) := ∫ t, (P.g i).ρ t * e t
def deviation (P : Sample) (i : ℕ) := ∫ t, (P.g i).ρ t * |2*past P i t-P.c i|

variable (P : Sample) {i : ℕ}

lemma row_le (hi : i ∈ P.s) (t : ℝ) : (P.g i).ρ t ≤ P.field t :=
  single_le_sum (f := fun j => (P.g j).ρ t) (fun _ _ => (Row.bounds ..).1) hi

lemma row_zero (hi : i ∈ P.s) (t : ℝ) (ht : P.field t = 0) : (P.g i).ρ t = 0 :=
  le_antisymm ((row_le P hi t).trans ht.le) ((P.g i).bounds _).1

lemma past_int (i : ℕ) : Integrable (past P i) :=
  integrable_finsetSum _ fun _ _ => Row.int _

lemma past_le (i : ℕ) (t : ℝ) : past P i t ≤ P.field t :=
  sum_le_sum_of_subset_of_nonneg (P.pre_sub i) (fun _ _ _ => (Row.bounds ..).1)

lemma deviation_int (i : ℕ) :
    Integrable (fun t => (P.g i).ρ t * |2*past P i t-P.c i|) := by
  have h := (((P.g i).density.product _ ((past_int P i).const_mul (2:ℝ))).sub
    ((P.g i).int.mul_const (P.c i))).abs
  convert h using 1
  funext t
  change _ = |(P.g i).ρ t*(2*past P i t)-(P.g i).ρ t*P.c i|
  rw [←mul_sub,abs_mul,abs_of_nonneg ((P.g i).bounds _).1]

lemma mean_eq (i : ℕ) (K : ℝ) :
    mean P i-K = ∫ t, (P.g i).ρ t*P.field t-(P.g i).ρ t*K := by
  rw [integral_sub ((P.g i).density.product _ P.total_integral) ((P.g i).int.mul_const _),
    integral_mul_const,(P.g i).unit,one_mul]
  unfold Sample.field mean Row.E overlap
  simp_rw [mul_sum]
  rw [integral_finsetSum _ (fun j _ => (P.g i).density.product _ (P.g j).int)]

namespace Flat

variable {P} {K u : ℝ} {e : ℝ → ℝ} (h : Flat P K u e)
include h

lemma row_cross (i : ℕ) : Integrable (fun t => (P.g i).ρ t*e t) :=
  integrable_cross (P.g i).int.aestronglyMeasurable h.measurable (P.g i).square h.square

lemma row_error (hi : i ∈ P.s) :
    |mean P i-K| ≤ rowError P e i := by
  rw [mean_eq]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae (((P.g i).density.product _ P.total_integral).sub
    ((P.g i).int.mul_const K)).abs (h.row_cross _)
  filter_upwards [h.cover] with t ht
  change |(P.g i).ρ t*P.field t-(P.g i).ρ t*K| ≤ (P.g i).ρ t*e t
  rw [←mul_sub,abs_mul,abs_of_nonneg ((P.g i).bounds _).1]
  rcases ht with zero|le
  · rw [row_zero P hi t zero,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left le ((P.g i).bounds _).1

lemma sum_errors : ∑ i ∈ P.s, rowError P e i ≤ 2*tol P K u := by
  have he := h.field_error
  unfold Sample.field at he
  simp_rw [sum_mul] at he
  rwa [integral_finsetSum _ (fun i _ => h.row_cross i)] at he

end Flat

end
end MultiplicationBudget.CostFlatness
