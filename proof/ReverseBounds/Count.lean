module

public import ReverseBounds.Histogram

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section

open MeasureTheory Set

def count (M : ℕ) (D : Finset ℕ) := (D.filter fun j => 1 < j ∧ j ≤ M).card

variable {d M n c b z : ℕ} {D : Finset ℕ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}

lemma count_start (M : ℕ) : count M {0,1} = 0 := by
  simp [count,Finset.filter_insert]

lemma count_insert (M : ℕ) (hn : z ∉ D) (pos : 1 < z) :
    count M (insert z D) = count M D + if z ≤ M then 1 else 0 := by
  unfold count
  simp only [Finset.filter_insert,and_iff_right pos]
  split
  · have he : z ∉ D.filter (fun j => 1 < j ∧ j ≤ M) := by simp [hn]
    rw [Finset.card_insert_of_notMem he]
  rw [Nat.add_zero]

lemma Ledger.fresh (h : Ledger b D n c) (hn : z ∉ D) : 1 < z := by
  by_contra! le
  have ⟨h₀,h₁⟩ := h.basic
  interval_cases z <;> contradiction

theorem Ledger.count_le (h : Ledger b D n c) (M : ℕ) : count M D ≤ n := by
  induction h with
  | start => rw [count_start]
  | step old fresh _ _ ih =>
    rw [count_insert _ fresh (old.fresh fresh)]
    split <;> omega

theorem Ledger.count_cap (h : Ledger b D n c) (hm : b ≤ M) : count M D = n := by
  induction h with
  | start => rw [count_start]
  | step old fresh _ le ih =>
    rw [count_insert _ fresh (old.fresh fresh),ite_eq_left (le.trans hm),ih]

lemma Histogram.blank (M d : ℕ) : Histogram d M {0,1} (fun _ => 0) := by
  exact ⟨rfl,fun _ _ => Or.inl rfl,fun t _ => by simp [total]⟩

theorem Histogram.extend (h : Histogram d M D f) (hz : z ∉ D) (pos : 1 < z)
    (dg : Density (level z) g) (out : ∀ t ∉ Ioc (level d) (level M), g t = 0) :
    ∃ q, Histogram d M (insert z D) q ∧ total (insert z D) q = fun t => g t + total D f t := by
  let q := Function.update f z g
  have hz' : q z = g := Function.update_self ..
  have hi (j : ℕ) (hj : j ∈ D) : q j = f j := Function.update_of_ne
    (by intro e;exact hz (e ▸ hj)) _ _
  have eq : total (insert z D) q = fun t => g t + total D f t := by
    funext t
    rw [total,Finset.sum_insert hz,hz']
    exact congrArg (g t + ·) (Finset.sum_congr rfl (fun j hj => by rw [hi j hj]))
  refine ⟨q,⟨?_,?_,?_⟩,eq⟩
  · rw [show q 0 = f 0 from Function.update_of_ne (by omega) _ _,h.zero]
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|mem
    · rwa [hz']
    rw [hi j mem]
    exact h.valid _ mem
  intro t ht
  simp only [eq,out t ht,h.outside t ht,add_zero]

theorem Histogram.add_piece (h : Histogram d M D f) {a : ℕ} (hd : 0 < d)
    (hz : z ∉ D) (pos : 1 < z) (ha : a+d ≤ z) (ht : z ≤ 2*a) (le : z ≤ M) :
    ∃ q, Histogram d M (insert z D) q ∧
      area (total (insert z D) q) = 1 + area (total D f) ∧
      power (total (insert z D) q) ≤ power (total D f) + cost D a z + 1 := by
  have big : a < z := by omega
  have hx := width_range big ht
  have ds := step_density big ht
  have out (t : ℝ) (h : t ∉ Ioc (level d) (level M)) : piece a z t = 0 := by
    rcases le_or_gt t (level d) with small|large
    · exact strip_early hx.2 (small.trans (start_bound hd (by omega) ha))
    have high : level M < t := lt_of_not_ge (fun hm => h ⟨large,hm⟩)
    exact ds.late ((level_le (by omega) le).trans_lt high)
  obtain ⟨q,hq,eq⟩ := h.extend hz pos ds out
  refine ⟨q,hq,?_,?_⟩
  · rw [eq,area,area,integral_add ds.integrable h.integrable,piece,strip_mass _ hx]
  rw [eq]
  exact h.power_step big ht

end
end MultiplicationBudget.ReverseBounds
