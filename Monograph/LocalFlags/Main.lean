module

public import LocalFlags.Density

@[expose] public section
namespace MultiplicationBudget.LocalFlags
open CutRanks Variations Specialization ProjectiveSections Submodule Polynomial
noncomputable section

open ReverseBounds Finset

variable {K : Type} [Field K] [CharZero K] {P : Route K} {D : Finset ℕ}
  {i n a b z bound d : ℕ}

lemma Selection.exception (h : Selection P i D a b z) (old : State P i D)
    (valid : P.Valid bound n) (hi : i < n) (short : b = 0 ∨ z ≤ a) :
    i+1 ≤ charge D a b z := by
  have zero : threshold a b z = 0 := by unfold threshold;omega
  have low := h.threshold_cost
  rw [zero] at low
  have count := old.reached.card valid hi.le
  have split := first_high D 0
  have few : (firstRows D 0).card ≤ 1 := by
    exact card_le_one.mpr (fun _ hx _ hy =>
      le_antisymm ((mem_filter.mp hx).2.trans (Nat.zero_le _))
        ((mem_filter.mp hy).2.trans (Nat.zero_le _)))
  omega

theorem Selection.large (h : Selection P i D a b z) (cost : P.loss ⊤ i < d)
    (many : d ≤ (D.filter (fun j => n ≤ j)).card) :
    n ≤ threshold a b z ∧ 2*n ≤ z := by
  have le : n ≤ threshold a b z := by
    by_contra! bad
    have sub : D.filter (fun j => n ≤ j) ⊆ highRows D (threshold a b z) := by
      intro j hj
      obtain ⟨hx,hy⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hx,bad.trans_le hy⟩
    exact cost.not_ge (many.trans ((card_le_card sub).trans (h.threshold_cost.trans h.le)))
  have ord := h.order
  exact ⟨le,by unfold threshold at le;omega⟩

theorem Selection.overlap_bound (h : Selection P i D a b z) (lt : a < z)
    {f : ℕ → ℝ → ℝ} (zero : f 0 = 0) (ok : ∀ j ∈ D, Density (level j) (f j)) :
    2*∑ j ∈ D, overlap (profile a z) (f j) ≤ charge D a b z :=
  (profile_cost lt zero ok).trans (by exact_mod_cast h.compare)

/-- Choose the ordinary step first. Its charge and residual allowance
apply to every subsequent choice of the two low input positions. -/
theorem local_flag (valid : P.Valid bound n) (hi : i < n) (state : State P i D) :
    ∃ a b z : ℕ, Selection P i D a b z ∧
      charge D a b z ≤ P.loss ⊤ i ∧
      (highRows D (threshold a b z)).card ≤ charge D a b z ∧
      (b = 0 ∨ z ≤ a → i+1 ≤ charge D a b z) ∧
      (a < z → (∫ t, profile a z t) = 1 ∧
        ∀ f : ℕ → ℝ → ℝ, f 0 = 0 → (∀ j ∈ D, Density (level j) (f j)) →
          2*∑ j ∈ D, overlap (profile a z) (f j) ≤ charge D a b z) ∧
      let A := positive D (threshold a b z)
      ∃ p q : ℕ, p+q ≤ P.loss ⊤ i-charge D a b z ∧
        ∃ F ⊆ A, A.card ≤ F.card+p ∧ ∀ x ∈ F,
          ∃ G ⊆ A, A.card ≤ G.card+q ∧ ∀ y ∈ G, insert_sum P i D x y := by
  obtain ⟨a,b,z,h⟩ := LocalFlags.choose valid hi state
  exact ⟨a,b,z,h,h.le,h.threshold_cost,h.exception state valid hi,
    fun lt => ⟨profile_mass lt,fun _ zero ok => h.overlap_bound lt zero ok⟩,h.positive_pairs⟩

end
end MultiplicationBudget.LocalFlags
