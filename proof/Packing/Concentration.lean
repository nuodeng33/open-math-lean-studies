module

public import Packing.Windows

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

open ReverseBounds MeasureTheory

variable {S D I : Finset ℕ} {B b n c : ℕ} {f : ℕ → ℝ → ℝ}

lemma concentration (covering : Covered B D I) (hist : Histogram 1 b S f)
    (inc : I ⊆ S) (mass : ∀ j ∈ I, (∫ t, f j t) = 1) (z : ℝ) :
    2*z*I.card ≤ power (total S f) + z^2*((D.card:ℝ)*(B+2)) := by
  have fi : Integrable (total I f) :=
    integrable_finsetSum I (fun j hj => (hist.valid _ (inc hj)).integrable)
  have area : (∫ t, total I f t) = (I.card:ℝ) := by
    unfold total
    rw [integral_finsetSum _ (fun j hj => (hist.valid _ (inc hj)).integrable),
      Finset.sum_congr rfl mass,Finset.sum_const,nsmul_eq_mul,mul_one]
  have le : (∫ t, (2*z)*total I f t) ≤ ∫ t, total S f t * total S f t + z^2*cover B D t := by
    apply integral_mono (fi.const_mul _) (hist.product.add ((cover_int ..).const_mul _))
    intro t
    change 2*z*total I f t ≤ total S f t * total S f t + z^2*cover B D t
    by_cases zero : total I f t = 0
    · rw [zero,mul_zero]
      exact add_nonneg (mul_self_nonneg _) (mul_nonneg (sq_nonneg _) (cover_pos ..))
    have bound := mul_le_mul_of_nonneg_left (covered_one covering hist inc zero) (sq_nonneg z)
    have pos : 0 ≤ total I f t :=
      Finset.sum_nonneg fun i hi => ((hist.valid i (inc hi)).bounds _).1
    have cmp : total I f t ≤ total S f t :=
      Finset.sum_le_sum_of_subset_of_nonneg inc (fun i hi _ => ((hist.valid i hi).bounds _).1)
    linarith only [bound,sq_nonneg (total I f t-z),pow_le_pow_left₀ pos cmp 2]
  rw [integral_const_mul,area,integral_add hist.product ((cover_int ..).const_mul _),
    integral_const_mul,cover_size] at le
  exact le

theorem spatial_estimate (led : Ledger b S n c) (inc : I ⊆ S)
    (high : ∀ j ∈ I, 4 ≤ j) (covering : Covered B D I) (z : ℝ) :
    2*z*I.card ≤ (c:ℝ)+n + z^2*((D.card:ℝ)*(B+2)) := by
  obtain ⟨f,hist,power',full⟩ := led.histogram (S.sup id)
  have mass (j : ℕ) (hj : j ∈ I) : (∫ t, f j t) = 1 := by
    obtain ⟨x,hx,eq⟩ := full j (inc hj) (high j hj) (Finset.le_sup (f := id) (inc hj))
    rw [eq,strip_mass _ hx]
  exact (concentration covering hist inc mass z).trans (add_le_add_left power' _)

end
end MultiplicationBudget.Packing
