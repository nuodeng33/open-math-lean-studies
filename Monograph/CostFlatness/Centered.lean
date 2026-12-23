module

public import CostFlatness.Means

@[expose] public section
namespace MultiplicationBudget.CostFlatness
open ReverseBounds StableProfiles Finset MeasureTheory Filter
noncomputable section

def scatter (P : Sample) (i : ℕ) (t : ℝ) :=
  ∑ j ∈ P.post i, |(P.g j).ρ t-(P.g i).E (P.g j)|

variable (P : Sample) {i : ℕ} (K : ℝ)

lemma decomposition (hi : i ∈ P.s) (t : ℝ) :
    2*past P i t - P.c i =
      2*(P.field t-K)-2*(mean P i-K)-P.S i-
      2*((P.g i).ρ t-(P.g i).E (P.g i))-
      2*∑ j ∈ P.post i, ((P.g j).ρ t-(P.g i).E (P.g j)) := by
  unfold past mean Sample.field Sample.S
  rw [←P.split (fun j => (P.g j).ρ t) hi,←P.split (fun j => (P.g i).E (P.g j)) hi,
    sum_sub_distrib]
  ring

lemma centered (hi : i ∈ P.s) (t : ℝ) :
    |2*past P i t-P.c i| ≤
      P.S i + 2*|mean P i-K| + 2 + 2*|P.field t-K| + 2*scatter P i t := by
  have b := (P.g i).bounds t
  have a := abs_le.mp (le_refl |P.field t-K|)
  have d := abs_le.mp (le_refl |mean P i-K|)
  have sum := abs_le.mp (abs_sum_le_sum_abs
    (fun j => (P.g j).ρ t-(P.g i).E (P.g j)) (P.post i))
  unfold scatter
  rw [decomposition P K hi,abs_le]
  constructor <;> linarith only [a,d,sum,b,P.slack hi,(P.g i).E_le (P.g i),
    (P.g i).E_nonneg (P.g i)]

def rowBound (P : Sample) (e : ℝ → ℝ) (i : ℕ) := P.S i + 2*rowError P e i + 2

namespace Flat

variable {P K} {u : ℝ} {e : ℝ → ℝ} (h : Flat P K u e)
include h

lemma pointwise (hi : i ∈ P.s) :
    ∀ᵐ t ∂volume, (P.g i).ρ t * |2*past P i t-P.c i| ≤
      (P.g i).ρ t * rowBound P e i + 2*((P.g i).ρ t*e t) +
      2*∑ j ∈ P.post i, (P.g i).ρ t*|(P.g j).ρ t-(P.g i).E (P.g j)| := by
  filter_upwards [h.cover] with t ht
  rw [←mul_sum]
  rcases ht with hz|le
  · rw [row_zero P hi t hz]
    simp
  have bound : |2*past P i t-P.c i| ≤ rowBound P e i + 2*e t + 2*scatter P i t := by
    unfold rowBound
    linarith only [centered P K hi t,le,h.row_error hi]
  refine (mul_le_mul_of_nonneg_left bound ((P.g i).bounds t).1).trans_eq ?_
  unfold scatter
  ring

end Flat

end
end MultiplicationBudget.CostFlatness
