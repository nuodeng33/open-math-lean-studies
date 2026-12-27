module

public import LogRank.SquareCriterion

/-! Raise the host rank one at a time while spending one edit in
the local rigidity guarantee. The host remains Boolean. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank.Sample

open Matrix Finset Module
variable {N r L : ℕ}

def toggle (g : Fin N → Fin N → Bool) (i j x y : Fin N) : Bool :=
  if x = i ∧ y = j then !(g i j) else g x y

theorem toggle_rank_le (g : Fin N → Fin N → Bool) (i j : Fin N) :
    (bitMatrix (toggle g i j)).rank ≤ (bitMatrix g).rank+1 := by
  let A := bitMatrix g
  let B := bitMatrix (toggle g i j)
  have hh : (A-B).rank ≤ 1 := by
    rw [← card_singleton i]
    apply Sparse.rank_supported
    intro x y h
    by_contra hx
    have hx' : x ≠ i := fun e => hx (mem_singleton.mpr e)
    exact h (sub_eq_zero.mpr (by simp [A,B,toggle,hx']))
  have he := (rank_sub A (A-B)).trans (Nat.add_le_add_left hh _)
  rw [sub_sub_cancel] at he
  exact he

private theorem missing_direction (A : Matrix (Fin N) (Fin N) ℝ) (h : A.rank < N) :
    ∃ i, Pi.single i 1 ∉ Submodule.span ℝ (Set.range A.col) := by
  by_contra! h'
  have ht : Submodule.span ℝ (Set.range A.col) = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun ℝ (Fin N)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [Pi.basisFun_apply]
    exact h' i
  rw [← Matrix.finrank_span_range_col,ht] at h
  simp at h

theorem toggle_rank (g : Fin N → Fin N → Bool) (h : (bitMatrix g).rank < N) :
    ∃ i j, (bitMatrix (toggle g i j)).rank = (bitMatrix g).rank+1 := by
  let A := bitMatrix g
  obtain ⟨c,_,hc⟩ := code_columns A
  have hn : ¬ Function.Surjective c := by
    intro he
    have hv := Fintype.card_le_of_surjective c he
    rw [Fintype.card_fin,Fintype.card_fin] at hv
    exact h.not_ge hv
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨j,hj⟩ := hn
  obtain ⟨i,hi⟩ := missing_direction A h
  let B := bitMatrix (toggle g i j)
  have hm : Submodule.span ℝ (Set.range A.col) ≤ Submodule.span ℝ (Set.range B.col) := by
    rw [← hc]
    apply Submodule.span_mono
    rintro _ ⟨k,rfl⟩
    refine ⟨c k,?_⟩
    ext x
    simp [A,B,toggle,hj k,Matrix.col_apply]
  have hs : Submodule.span ℝ (Set.range A.col) < Submodule.span ℝ (Set.range B.col) := by
    apply lt_of_le_not_ge hm
    intro h'
    have ha : A.col j ∈ Submodule.span ℝ (Set.range A.col) :=
      Submodule.subset_span (Set.mem_range_self _)
    have hb := h' (show B.col j ∈ Submodule.span ℝ (Set.range B.col) from
      Submodule.subset_span (Set.mem_range_self _))
    apply hi
    cases he : g i j
    · convert Submodule.sub_mem _ hb ha using 1
      ext x
      by_cases hx : x = i <;> simp [A,B,Matrix.col_apply,toggle,hx,he]
    · convert Submodule.sub_mem _ ha hb using 1
      ext x
      by_cases hx : x = i <;> simp [A,B,Matrix.col_apply,toggle,hx,he]
  have ht := Submodule.finrank_lt_finrank_of_lt hs
  rw [Matrix.finrank_span_range_col,Matrix.finrank_span_range_col] at ht
  exact ⟨i,j,le_antisymm (toggle_rank_le g i j) ht⟩

theorem toggle_cost (g : Fin N → Fin N → Bool) (i j : Fin N)
    (e d : Fin r ↪ Fin N) (A : Matrix (Fin r) (Fin r) ℝ) :
    nnz (square g e d - A) ≤ nnz (square (toggle g i j) e d - A)+1 := by
  classical
  let P := univ.filter fun z : Fin r × Fin r => e z.1 = i ∧ d z.2 = j
  have hp : P.card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro a b ha hb
    obtain ⟨hi,hj⟩ := (mem_filter.mp ha).2
    obtain ⟨hk,hl⟩ := (mem_filter.mp hb).2
    exact Prod.ext (e.injective (hi.trans hk.symm)) (d.injective (hj.trans hl.symm))
  let F (u : Fin N → Fin N → Bool) :=
    univ.filter fun z : Fin r × Fin r => (square u e d - A) z.1 z.2 ≠ 0
  have hs : F g ⊆ F (toggle g i j) ∪ P := by
    intro z hz
    by_cases he : e z.1 = i ∧ d z.2 = j
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he⟩)
    refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
    simpa only [Matrix.sub_apply,square,Matrix.submatrix_apply,bitMatrix_apply,
      toggle,ite_eq_right he] using (mem_filter.mp hz).2
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hp _))

theorem Rigid.raise {g : Fin N → Fin N → Bool} (hN : r ≤ N)
    (hg : (bitMatrix g).rank ≤ r) (hs : Rigid g r (L+(r-(bitMatrix g).rank))) :
    ∃ g' : Fin N → Fin N → Bool, (bitMatrix g').rank = r ∧ Rigid g' r L := by
  generalize he : r-(bitMatrix g).rank = k at hs
  induction k generalizing g with
  | zero => exact ⟨g, by omega, by simpa using hs⟩
  | succ k ih =>
    obtain ⟨i,j,hh⟩ := toggle_rank g (by omega)
    refine ih (g := toggle g i j) (by omega) (by omega) ?_
    intro e d A ha
    have hl := hs e d A ha
    have hc := toggle_cost g i j e d A
    omega

theorem Rigid.weaken {L' : ℕ} {g : Fin N → Fin N → Bool}
    (hg : Rigid g r L) (hl : L' ≤ L) : Rigid g r L' :=
  fun e d A ha => hl.trans_lt (hg e d A ha)

end LogRank.Sample
