module

public import CostFlatness.Main
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
namespace MultiplicationBudget.CostTransport
open ReverseBounds StableProfiles CostFlatness Finset MeasureTheory Filter
noncomputable section

variable {a b c : ℝ}

lemma join (ab : a ≤ b) (bc : b ≤ c) (t : ℝ) :
    band a b t + band b c t = band a c t := by
  rcases le_or_gt t a with l|l
  · rw [band_zero (.inl l),band_zero (.inl (l.trans ab)),band_zero (.inl l),add_zero]
  rcases le_or_gt t b with m|m
  · rw [band_one l m,band_zero (.inl m),band_one l (m.trans bc),add_zero]
  rw [band_zero (.inr m),zero_add]
  rcases le_or_gt t c with r|r
  · rw [band_one m r,band_one l r]
  rw [band_zero (.inr r),band_zero (.inr r)]

def left (s : Finset ℕ) (w : ℕ → ℝ) (i : ℕ) := ∑ j ∈ s.filter (fun j => j < i), w j

/-- Exactly one consecutive half-open interval contains each
point of the whole interval. Zero weights give empty intervals. -/
theorem partition (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (t : ℝ) :
    ∑ i ∈ s, band (left s w i) (left s w i + w i) t = band 0 (∑ i ∈ s, w i) t := by
  induction s using Finset.induction_on_max with
  | empty => simp [band]
  | insert i s hi ih =>
    have out : i ∉ s := fun he => (hi i he).false
    have atI : left (insert i s) w i = ∑ j ∈ s, w j := by
      rw [left,filter_insert,ite_eq_right (lt_irrefl i),filter_true_of_mem hi]
    have old (j : ℕ) (hj : j ∈ s) : left (insert i s) w j = left s w j := by
      rw [left,filter_insert,ite_eq_right (hi j hj).not_gt,left]
    have sum : ∑ j ∈ s, band (left (insert i s) w j) (left (insert i s) w j+w j) t =
        band 0 (∑ j ∈ s, w j) t :=
      (sum_congr rfl fun j hj => by rw [old j hj]).trans ih
    rw [sum_insert out,sum_insert out,atI,sum,add_comm,add_comm (w i)]
    exact join (sum_nonneg (fun j _ => hw j)) (le_add_of_nonneg_right (hw i)) t

end
end MultiplicationBudget.CostTransport
