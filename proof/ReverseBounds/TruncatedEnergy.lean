module

public import ReverseBounds.Truncate

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section

open MeasureTheory Set

variable {M n c b d j : ℕ} {D : Finset ℕ} {f : ℕ → ℝ → ℝ} {p : ℝ → ℝ}

lemma covered_product (d M : ℕ) (h : Integrable p) :
    Integrable (fun t => band (level d) (level M) t * p t) :=
  h.bdd_mul (c := 1) (band_integrable ..).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (band_bounds ..).1];exact (band_bounds ..).2)

lemma cover_row (hd : 2 ≤ d) (h : Density (level j) p)
    (hp : 4 ≤ j → j ≤ M → ∃ x ∈ Icc (0:ℝ) 1, p = strip (level j) x) :
    2 * (if 1 < j ∧ j ≤ M then (1:ℝ) else 0) ≤ 2*covered d M p +
      (if 0 < j ∧ j < 2*d then 1 else 0) + (if 0 < j ∧ j < 4*d then 1 else 0) := by
  have nn : 0 ≤ covered d M p :=
    integral_nonneg (fun t => mul_nonneg (band_bounds ..).1 (h.bounds _).1)
  by_cases ok : 1 < j ∧ j ≤ M
  · rw [ite_eq_left ok]
    by_cases h₁ : j < 2*d
    · rw [ite_eq_left (by omega : 0 < j ∧ j < 2*d),ite_eq_left (by omega : 0 < j ∧ j < 4*d)]
      linarith
    obtain ⟨x,hx,rfl⟩ := hp (by omega) ok.2
    rw [ite_eq_right (by omega : ¬(0 < j ∧ j < 2*d))]
    by_cases h₂ : j < 4*d
    · rw [ite_eq_left (by omega : 0 < j ∧ j < 4*d)]
      linarith [coverage_half (show 0 < d by omega) (not_lt.mp h₁) ok.2 hx]
    rw [ite_eq_right (by omega : ¬(0 < j ∧ j < 4*d)),coverage_full (show 0 < d by omega) (not_lt.mp h₂) ok.2 hx]
    norm_num
  rw [ite_eq_right ok]; split <;> split <;> linarith

lemma small_filter (D : Finset ℕ) (u : ℕ) :
    (D.filter fun j => 0 < j ∧ j < u).card ≤ u := by
  apply le_trans _ (Finset.card_range u).le
  exact Finset.card_le_card (fun _ hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2.2)

theorem Histogram.coverage (h : Histogram 1 M D f) (hd : 2 ≤ d)
    (hf : ∀ j ∈ D, 4 ≤ j → j ≤ M → ∃ x ∈ Icc (0:ℝ) 1, f j = strip (level j) x) :
    (count M D:ℝ) ≤ covered d M (total D f) + 3*d := by
  have he := Finset.sum_le_sum (s := D) fun j hj => cover_row hd (h.valid j hj) (hf j hj)
  have eq : covered d M (total D f) = ∑ j ∈ D, covered d M (f j) := by
    unfold covered total
    simp only [Finset.mul_sum]
    exact integral_finsetSum _ (fun i hi => covered_product _ _ (h.valid _ hi).integrable)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,←eq,Finset.sum_boole,Finset.sum_boole,Finset.sum_boole] at he
  have hl : ((D.filter fun j => 0 < j ∧ j < 2*d).card:ℝ) ≤ 2*d := by
    exact_mod_cast small_filter D (2*d)
  have hh : ((D.filter fun j => 0 < j ∧ j < 4*d).card:ℝ) ≤ 4*d := by
    exact_mod_cast small_filter D (4*d)
  unfold count
  linarith only [he,hl,hh]

theorem Histogram.truncated (h : Histogram 1 M D f) (hd : 0 < d) (le : d ≤ M) (u : ℝ) :
    2*u * covered d M (total D f) ≤ power (total D f) + u^2*(level M-level d) := by
  have bound : (∫ t, (2*u)*(band (level d) (level M) t * total D f t)) ≤
      ∫ t, total D f t*total D f t + (u^2)*band (level d) (level M) t := by
    apply integral_mono ((covered_product _ _ h.integrable).const_mul _)
      (h.product.add ((band_integrable ..).const_mul _))
    intro t
    change 2*u * (band (level d) (level M) t * total D f t) ≤
      total D f t * total D f t + u^2 * band (level d) (level M) t
    by_cases inside : t ∈ Ioc (level d) (level M)
    · rw [band_one inside.1 inside.2]
      nlinarith [sq_nonneg (u-total D f t)]
    rw [band,indicator_of_notMem inside]
    nlinarith [sq_nonneg (total D f t)]
  rw [integral_const_mul,integral_add h.product ((band_integrable ..).const_mul _),
    integral_const_mul,band_area (level_le hd le)] at bound
  exact bound

theorem Ledger.sharp_dual (h : Ledger b D n c) (hd : 2 ≤ d)
    (le : d ≤ M) {u : ℝ} (hu : 0 ≤ u) :
    2*u*((count M D:ℝ)-3*d) ≤ (c:ℝ)+n+u^2*(level M-level d) := by
  obtain ⟨f,hf,hp,hx⟩ := h.histogram M
  have h₁ := hf.truncated (show 0 < d by omega) le u
  have h₂ := mul_le_mul_of_nonneg_left (hf.coverage hd hx) hu
  linarith only [hp,h₁,h₂]

end
end MultiplicationBudget.ReverseBounds
