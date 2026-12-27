module

public import LogRank.GreedyBasis

/-!
Select independent rows of one matrix avoiding all errors of another
matrix on the retained columns. The columns of the two matrices may
have different index sets. In particular the rank test can use all
original columns even if the edit bound holds only on a submatrix.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Greedy

open Finset
variable {X Y Z : Type} {r k b q : ℕ}

theorem clean [Fintype X] [Finite Y] [Fintype Z] [Nonempty X] [Nonempty Z]
    (M : Matrix X Y ℝ) (E : Matrix X Z ℝ)
    (h : ∀ A : Finset X, Fintype.card X ≤ 2*A.card → k ≤ rrank M A)
    (hr : 0 < r) (hk : k ≤ r) (hb : 4*b ≤ r)
    (he : r * nnz E ≤ b * (Fintype.card X * Fintype.card Z)) :
    ∃ (I : Finset X) (V : Finset Z), k ≤ rrank M I ∧
      Fintype.card Z ≤ 2^(4*b)*V.card ∧ ∀ i ∈ I, ∀ j ∈ V, E i j = 0 := by
  classical
  let w (x : X) (y : Z) : ℝ := if E x y = 0 then 1 else 0
  have hw (x y) : 0 ≤ w x y := by unfold w; split <;> norm_num
  have hw' (x y) : w x y ≤ 1 := by unfold w; split <;> norm_num
  have ht : (∑ x, ∑ y, (1 - w x y)) = (nnz E:ℝ) := by
    rw [Sparse.nnz_rows]
    push_cast
    refine sum_congr rfl fun x _ => ?_
    simp only [Sparse.rowSupport,card_filter,Nat.cast_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases hj : E x y = 0 <;> simp [w,hj]
  obtain ⟨I,_,hi,hi'⟩ := select M w hw hw' univ_nonempty univ_nonempty
    (fun A _ ha => h A (by simpa using ha)) hr hk hb (by
      rw [ht,card_univ,card_univ,mul_assoc (b:ℝ)]
      exact_mod_cast he)
  let V := univ.filter fun j : Z => ∀ i ∈ I, E i j = 0
  have hv : (∑ y, ∏ i ∈ I, w i y) = (V.card:ℝ) := by
    simp only [V, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : ∀ i ∈ I, E i y = 0
    · rw [ite_eq_left hy, Nat.cast_one]
      exact prod_eq_one (fun i hh => ite_eq_left (hy _ hh))
    rw [ite_eq_right hy,Nat.cast_zero]
    push Not at hy
    obtain ⟨i,hj,hij⟩ := hy
    exact prod_eq_zero hj (ite_eq_right hij)
  rw [hv,card_univ] at hi'
  exact ⟨I,V,hi,by exact_mod_cast hi',fun i hii j hj => (mem_filter.mp hj).2 i hii⟩

theorem ambient_rrank [Finite Y] (M : Matrix X Y ℝ) {S : Finset X} (A : Finset ↥S) :
    rrank (M.submatrix (Subtype.val : ↥S → X) id) A ≤ rrank M (ambient A) := by
  let u := (Subtype.val : ↥(ambient A) → X)
  let i (x : ↥A) : ↥(ambient A) := ⟨x.val.val,ambient_mem x.property⟩
  exact Matrix.rank_submatrix_le (M.submatrix u id) i id

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

/-- On a sparsely edited submatrix, either half the candidate rows or
a fraction 2^(-4b) of the candidate columns form a low-rank strip through
the entire ambient table. The mean loss is measured on S × T. -/
theorem strip_of_edits (S : Finset X) (T : Finset Y) (L : Matrix ↥S ↥T ℝ)
    (hr : 0 < r) (hf : (bitMatrix f).rank ≤ r) (hb : 4*b ≤ r)
    (he : r*nnz (bitMatrix (block f S T) - L) ≤ b * (S.card*T.card)) :
    (∃ U ⊆ S, S.card ≤ 2*U.card ∧ Thin f ((r+L.rank)/2) U) ∨
    (∃ V ⊆ T, T.card ≤ 2^(4*b)*V.card ∧ Thin (Function.swap f) ((r+L.rank)/2) V) := by
  by_cases hlo : r ≤ L.rank
  · exact Or.inl ⟨S,le_rfl,by omega,
      (rank_pullInputs f (Subtype.val : ↥S → X) id).trans (hf.trans (by omega))⟩
  by_cases hx : S.Nonempty
  case neg =>
    have hc : S.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hx)
    exact Or.inl ⟨S,le_rfl,by omega,(rrank_card (bitMatrix f) S).trans (by omega)⟩
  by_cases hy : T.Nonempty
  case neg =>
    have hc : T.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hy)
    exact Or.inr ⟨T,le_rfl,by rw [hc,mul_zero],
      (rrank_card (bitMatrix (Function.swap f)) T).trans (by omega)⟩
  let _ := hx.to_subtype
  let _ := hy.to_subtype
  apply or_iff_not_imp_left.mpr
  intro hno
  let k := (r+L.rank)/2 + 1
  let M := (bitMatrix f).submatrix (Subtype.val : ↥S → X) id
  have h (A : Finset ↥S) (ha : Fintype.card ↥S ≤ 2*A.card) : k ≤ rrank M A := by
    by_contra! hn
    apply hno
    refine ⟨ambient A,Sparse.ambient_subset A,by simpa only [stable_ambient_card,Fintype.card_coe]
      using ha,?_⟩
    let u (x : ↥(ambient A)) : ↥A :=
      ⟨(mem_ambient.mp x.property).choose,(mem_ambient.mp x.property).choose_spec.1⟩
    have hv (x : ↥(ambient A)) : (u x).val.val = x.val :=
      (mem_ambient.mp x.property).choose_spec.2
    have hi := rank_pullInputs (strip (strip f S) A) u id
    simp only [strip,id_eq,hv] at hi
    exact hi.trans (show rrank M A ≤ (r+L.rank)/2 by unfold k at hn; omega)
  obtain ⟨I,V,hi,hv,hzero⟩ := clean M (bitMatrix (block f S T) - L)
    h hr (by unfold k; omega) hb (by rw [Fintype.card_coe,Fintype.card_coe]; exact he)
  have hlow : (bitMatrix (block f (ambient I) (ambient V))).rank ≤ L.rank := by
    apply le_trans (Sparse.ambient_rank (bitMatrix f) I V)
    have eq : (bitMatrix (block f S T)).submatrix (Subtype.val : ↥I → ↥S)
        (Subtype.val : ↥V → ↥T) = L.submatrix (Subtype.val : ↥I → ↥S)
        (Subtype.val : ↥V → ↥T) := by
      ext i j
      exact sub_eq_zero.mp (hzero i.val i.property j.val j.property)
    change ((bitMatrix (block f S T)).submatrix _ _).rank ≤ _
    rw [eq]
    exact Matrix.rank_submatrix_le _ _ _
  refine ⟨ambient V,Sparse.ambient_subset V,by simpa only [Fintype.card_coe,
    stable_ambient_card] using hv,?_⟩
  have hh := (thin_of_rank_block (f := f) (ambient I) (ambient V) hlow).resolve_left
    (fun hn => by
      have hx' : k ≤ ((bitMatrix f).rank+L.rank)/2 :=
        (hi.trans (ambient_rrank (bitMatrix f) I)).trans hn
      unfold k at hx'
      omega)
  exact hh.mono (Nat.div_le_div_right (Nat.add_le_add_right hf _))

end LogRank.Greedy
