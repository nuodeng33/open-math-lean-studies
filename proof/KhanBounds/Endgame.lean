module

public import KhanBounds.Track

@[expose] public section
namespace MultiplicationBudget.KhanBounds
open Polynomial BudgetAsymptotics.Circuit ReverseBounds
noncomputable section

variable {K : Type} [Field K] [CharZero K] {V : Space K} {p f g : K[X]}
  {D : Finset ℕ} {s : Finset K} {a b e z n m r : ℕ}

lemma readout_low (h : Defined (generated s) V) (piv : Pivots V D) (hp : p ∈ V)
    (hd : p.natDegree = r)
    (hi : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val)) :
    r+1 + rank D r ≤ s.card+D.card := by
  classical
  let t := s ∪ (firstRows D r).image p.coeff
  have ht := h.mono (generated_mono (show s ⊆ t from Finset.subset_union_left))
  have hx : Over (generated t) p := ht.known piv hp fun j hj le =>
    in_generated (Finset.mem_union_right _ (Finset.mem_image_of_mem p.coeff
      (Finset.mem_filter.mpr ⟨hj,le.trans_eq hd⟩)))
  have tc : t.card ≤ s.card + (firstRows D r).card :=
    (Finset.card_union_le ..).trans (Nat.add_le_add_left Finset.card_image_le _)
  have h₁ := param_bound hi fun i => hx i.val
  have h₂ := rank_split D r
  omega

omit [CharZero K] in
lemma overshoot (piv : Pivots V D) (hf : Clean V f) (hg : Clean V g)
    (hp : p ∈ adjoin V (f*g)) (out : p ∉ V) (hd : p.natDegree = r)
    (lt : r < f.natDegree+g.natDegree) : f.natDegree+g.natDegree ∈ D := by
  obtain ⟨v,hv,c,rfl⟩ := split_mem hp
  have hc : c ≠ 0 := fun h => out (by simpa [h] using hv)
  have eh := natDegree_smul (f*g) hc
  rw [natDegree_mul hf.normal.ne_zero hg.normal.ne_zero] at eh
  have high := lt.trans_eq eh.symm
  have eq : v.natDegree = (c • (f*g)).natDegree := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with h|h
    · rw [natDegree_add_eq_right_of_natDegree_lt h] at hd
      omega
    rw [natDegree_add_eq_left_of_natDegree_lt h] at hd
    omega
  have nv : v ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at eq
    omega
  exact (eq.trans eh) ▸ piv.mem hv nv

lemma last_le (tr : Track D n e) (piv : Pivots V D) (df : Defined (generated s) V)
    (pay : s.card + e + n ≤ n^2) (unit : (1:K[X]) ∈ V) (hf : Clean V f)
    (hg : Clean V g) (hp : p ∈ adjoin V (f*g)) (out : p ∉ V) (hd : p.natDegree = r)
    (hi : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val))
    (big : n^2+n ≤ r) : f.natDegree ≤ r ∧
      r+e+rank D f.natDegree+rank D (r-f.natDegree) ≤ n^2+2*n+2 := by
  have cnt := last_count df piv unit hf hg.mem hp hd hi
  rw [tr.card] at cnt
  have card := lower_card tr.card tr.fixed.1 (piv.mem hf.mem hf.normal.ne_zero) hf.positive
  rcases le_or_gt f.natDegree r with le|lt
  · have eq : bottom D f.natDegree r = firstRows D (r-f.natDegree) := by
      ext x
      simp only [bottom,firstRows,Finset.mem_filter]
      apply and_congr_right'
      omega
    rw [eq] at cnt
    have sp := rank_split D (r-f.natDegree)
    rw [tr.card] at sp
    exact ⟨le,by omega⟩
  have he : bottom D f.natDegree r = ∅ := by
    ext x
    simp only [bottom,Finset.mem_filter,Finset.notMem_empty,iff_false]
    omega
  rw [he,Finset.card_empty] at cnt
  have top := overshoot piv hf hg hp out hd (by omega)
  have hit := rank_lt (Nat.lt_add_of_pos_right hg.positive) top
  omega

end
end MultiplicationBudget.KhanBounds
