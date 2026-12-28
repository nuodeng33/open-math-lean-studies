module

public import CutRanks.Separated

@[expose] public section
namespace MultiplicationBudget.CutRanks
open Polynomial
noncomputable section

open ReverseBounds MeasureTheory

variable {D : Finset ℕ} {M b n c : ℕ} {f : ℕ → ℝ → ℝ}

/-- At most the pivots 0, 1, 2 and 3 can be lost in the histogram.
This estimate does not use any intermediate degree restriction. -/
lemma all_mass (h : Ledger b D n c) :
    ∃ f, Histogram 1 b D f ∧ power (total D f) ≤ (c:ℝ)+n ∧
      (n:ℝ)-2 ≤ area (total D f) := by
  obtain ⟨f,hf,hp,fill⟩ := h.histogram b
  refine ⟨f,hf,hp,?_⟩
  have big : (D.filter fun j => 4 ≤ j ∧ j ≤ b).card + 2 ≥ n := by
    let A := (D.filter fun j => 1 < j ∧ j ≤ b)
    have ha : A.card = n := h.count_cap le_rfl
    have cover : A ⊆ (D.filter fun j => 4 ≤ j ∧ j ≤ b) ∪ {2,3} := by
      intro i hi
      obtain ⟨hit,lo,up⟩ := Finset.mem_filter.mp hi
      by_cases lt : 4 ≤ i
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hit,lt,up⟩)
      exact Finset.mem_union_right _ (by
        simp only [Finset.mem_insert,Finset.mem_singleton]
        omega)
    have le := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
    rw [ha,show ({2,3}:Finset ℕ).card = 2 by decide] at le
    exact le
  have bound (j : ℕ) (hj : j ∈ D) :
      (if 4 ≤ j ∧ j ≤ b then (1:ℝ) else 0) ≤ ∫ t, f j t := by
    split
    next ok =>
      obtain ⟨x,hx,eq⟩ := fill j hj ok.1 ok.2
      rw [eq,strip_mass _ hx]
    exact integral_nonneg fun t => ((hf.valid _ hj).bounds t).1
  have he := Finset.sum_le_sum bound
  rw [Finset.sum_boole] at he
  unfold area total
  rw [integral_finsetSum _ (fun j hj => (hf.valid _ hj).integrable)]
  apply le_trans _ he
  rw [sub_le_iff_le_add]
  exact_mod_cast big

lemma density_window {t y : ℝ} {g : ℝ → ℝ} (h : Density y g) (ne : g t ≠ 0) :
    y-2 < t ∧ t ≤ y := by
  rcases h with rfl|⟨x,hx,rfl⟩
  · contradiction
  refine ⟨?_,le_of_not_gt (fun ht => ne (strip_late x ht))⟩
  by_contra! ht
  exact ne (strip_early hx.2 (by linarith [hx.1]))

lemma total_window (h : Histogram 1 b D f) {t : ℝ} (ne : total D f t ≠ 0) :
    0 < t ∧ ∃ j ∈ D, level j-2 < t ∧ t ≤ level j := by
  have loc : t ∈ Set.Ioc (level 1) (level b) := by
    by_contra hx
    exact ne (h.outside t hx)
  obtain ⟨j,hj,hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  exact ⟨by simpa [level] using loc.1,j,hj,density_window (h.valid _ hj) hg⟩

end
end MultiplicationBudget.CutRanks
