module

public import LogRank.SparseBuckets

/-! Rank reduction for sparse real matrices. The parameter r in the
density denominator need not equal the actual rank, and the matrix
may have rank as high as c times r. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

variable {X Y : Type} [Fintype X] [Fintype Y] {r b c Q : ℕ}

/-- An arbitrary real matrix with rank at most cr and density at
most b/r has a large submatrix of rank at most r/Q. The exponent
in the column-density loss does not depend on r. -/
theorem sparse_rank_block_scaled (M : Matrix X Y ℝ)
    (hr : 0 < r) (hQ : 0 < Q) (hb : 8*Q*c*b ≤ r) (hrank : M.rank ≤ c*r)
    (hs : r * nnz M ≤ b * (Fintype.card X * Fintype.card Y)) :
    ∃ (U : Finset X) (V : Finset Y),
      Fintype.card X ≤ 2*U.card ∧ Fintype.card Y ≤ 2^(8*Q*c*c*b+1)*V.card ∧
      (M.submatrix (Subtype.val : ↥U → X) (Subtype.val : ↥V → Y)).rank ≤ r/Q := by
  obtain ⟨U,e,a,hU,he,hspan,hcount⟩ := Sparse.basis M hr hrank hs
  let N := M.submatrix (Subtype.val : ↥U → X) id
  let B := N.submatrix a id
  have hn : 1 * (∑ y, (Sparse.colSupport B y).card) ≤ Fintype.card Y * (2*c*b) := by
    rw [one_mul,← Sparse.nnz_cols]
    exact hcount
  obtain ⟨G,hG,hw⟩ := Sparse.half _ hn
  simp only [one_mul] at hw
  have hh : 2*Q*(2*(2*c*b)) ≤ r := by
    rw [show 2*Q*(2*(2*c*b)) = 8*Q*c*b by ring]
    exact hb
  obtain ⟨V,_,hc,hV⟩ := Sparse.bucket_rank B G hw he hQ hh
  refine ⟨U,V,hU,?_,(Sparse.rank_on_basis N a (Subtype.val : ↥V → Y) hspan).trans_le hV⟩
  rw [show 8*Q*c*c*b = 2*Q*(2*(2*c*b))*c by ring,pow_succ',Nat.mul_assoc]
  exact hG.trans (Nat.mul_le_mul_left 2 hc)

/-- Version for rank at most r. -/
theorem sparse_rank_block (M : Matrix X Y ℝ)
    (hr : 0 < r) (hQ : 0 < Q) (hb : 8*Q*b ≤ r) (hrank : M.rank ≤ r)
    (hs : r * nnz M ≤ b * (Fintype.card X * Fintype.card Y)) :
    ∃ (U : Finset X) (V : Finset Y),
      Fintype.card X ≤ 2*U.card ∧ Fintype.card Y ≤ 2^(8*Q*b+1)*V.card ∧
      (M.submatrix (Subtype.val : ↥U → X) (Subtype.val : ↥V → Y)).rank ≤ r/Q := by
  simpa only [Nat.mul_one] using sparse_rank_block_scaled (c := 1) M hr hQ
    (by simpa only [Nat.mul_one] using hb) (by simpa only [Nat.one_mul] using hrank) hs

theorem sparse_rank_eighth (M : Matrix X Y ℝ)
    (hr : 0 < r) (hb : 64*b ≤ r) (hrank : M.rank ≤ r)
    (hs : r * nnz M ≤ b * (Fintype.card X * Fintype.card Y)) :
    ∃ (U : Finset X) (V : Finset Y),
      Fintype.card X ≤ 2*U.card ∧ Fintype.card Y ≤ 2^(64*b+1)*V.card ∧
      (M.submatrix (Subtype.val : ↥U → X) (Subtype.val : ↥V → Y)).rank ≤ r/8 :=
  sparse_rank_block M hr (Q := 8) (by decide) hb hrank hs

end LogRank
