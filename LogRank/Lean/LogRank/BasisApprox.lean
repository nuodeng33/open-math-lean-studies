module

public import LogRank.Quarter
public import LogRank.SparseBuckets

/-!
Only a basis need be approximated. A small *total* list of exceptional
entries can be removed from that requirement. No bounds on the values
at those positions and no conditioning bounds on the basis are needed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank
open Finset

variable {X Y : Type} {r e b q : ℕ}

theorem rank_round_table [Fintype X] [Fintype Y] {f : X → Y → Bool}
    (B : Matrix X Y ℝ) (hB : B.rank ≤ (r+1)/2)
    (h : ∀ x y, |bitMatrix f x y - B x y| < cubicRadius r) :
    (bitMatrix f).rank ≤ shrink r := by
  let L := Submodule.span ℝ (Set.range B.row)
  have hL : Module.finrank ℝ L ≤ (r+1)/2 :=
    (Matrix.finrank_span_range_row B).trans_le hB
  have he : Thin f (shrink r) univ := by
    apply rank_round L hL
    intro x _
    refine ⟨B.row x,Submodule.subset_span (Set.mem_range_self x),?_⟩
    rw [dist_pi_lt_iff (cubicRadius_pos _)]
    exact fun y => by rw [Real.dist_eq]; exact h x y
  exact (thin_univ_iff f (shrink r)).mp he

/-- On at most r rows, remove exceptions on a large set of columns.
The exceptional coordinates on the retained columns need only span a
space of dimension at most r/4. -/
theorem few_bad_columns [Fintype Y] (E : Matrix (Fin e) Y ℝ) (he : e ≤ r)
    (hb : 16*b ≤ r) (hs : nnz E ≤ Fintype.card Y * b) :
    ∃ V : Finset Y, Fintype.card Y ≤ 2 ^ (16*b+1) * V.card ∧
      (E.submatrix id (Subtype.val : ↥V → Y)).rank ≤ r/4 := by
  rw [Sparse.nnz_cols] at hs
  obtain ⟨G,hG,hg⟩ := Sparse.half (fun y => (Sparse.colSupport E y).card)
    (r := 1) (C := b) (by simpa only [one_mul] using hs)
  have hh (y : Y) (hy : y ∈ G) : (Sparse.colSupport E y).card ≤ 2*b := by
    simpa only [one_mul] using hg y hy
  obtain ⟨V,_,hv,hr⟩ := Sparse.bucket_rank (r := r) (Q := 4) (c := 1)
    E G hh (by simpa only [one_mul] using he) (by decide) (by omega)
  refine ⟨V, hG.trans ((Nat.mul_le_mul_left _ hv).trans ?_),hr⟩
  rw [show 2*4*(2*b)*1 = 16*b by omega, pow_succ' 2 (16*b),mul_assoc]

/-- A certificate at ambient rank r. Its entries include a spanning
list of actual rows, one real matrix of low rank on that list and
a correction supported on at most b times the number of columns. -/
def SparseBasisApprox [Fintype Y] (f : X → Y → Bool) (r b : ℕ) : Prop :=
  ∃ (e : ℕ) (u : Fin e → X) (L E : Matrix (Fin e) Y ℝ),
    e ≤ r ∧ Submodule.span ℝ (Set.range ((bitMatrix f).row ∘ u)) =
      Submodule.span ℝ (Set.range (bitMatrix f).row) ∧
    L.rank + r/4 ≤ (r+1)/2 ∧ nnz E ≤ Fintype.card Y * b ∧
    ∀ i y, |bitMatrix f (u i) y - (L i y - E i y)| < cubicRadius r

theorem SparseBasisApprox.drop [Fintype X] [Fintype Y] {f : X → Y → Bool} (h : SparseBasisApprox f r b)
    (hb : 16*b ≤ r) :
    ∃ V : Finset Y, Fintype.card Y ≤ 2 ^ (16*b+1) * V.card ∧
      ((bitMatrix f).submatrix id (Subtype.val : ↥V → Y)).rank ≤ shrink r := by
  obtain ⟨e,u,L,E,he,hspan,hL,hE,ha⟩ := h
  obtain ⟨V,hv,hr⟩ := few_bad_columns E he hb hE
  refine ⟨V,hv,?_⟩
  let v := (Subtype.val : ↥V → Y)
  rw [Sparse.rank_on_basis (bitMatrix f) u v hspan]
  have hsub := rank_sub (L.submatrix id v) (E.submatrix id v)
  have hbound := hsub.trans ((Nat.add_le_add (L.rank_submatrix_le id v) hr).trans hL)
  exact rank_round_table (f := fun i y => f (u i) (v y)) _ hbound
    (fun i y => ha i (v y))

theorem fragile_low_rank [Fintype X] [Fintype Y] {f : X → Y → Bool} (hr : 0 < r)
    (hf : (bitMatrix f).rank ≤ 1) : SparseBasisApprox f r b := by
  let M := bitMatrix f
  obtain ⟨u,_,hu⟩ := code_columns M.transpose
  have h := Matrix.rank_transpose M
  have hle : M.rank ≤ 1 := hf
  refine ⟨_,u,M.submatrix u id,0,by omega,hu,?_,?_,?_⟩
  · have := M.rank_submatrix_le u id
    omega
  · simp [nnz]
  · intro i y
    simpa [Matrix.submatrix_apply,M] using cubicRadius_pos r

end LogRank
