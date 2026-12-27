module

public import LogRank.SparseRank
public import LogRank.Criteria

/-! Arbitrary real edits of small support preserve a rank decrease on
a large rectangle, provided the initial rank drop pays for the
restricted rank of the edits. No bound on the edited values is used. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

variable {X Y : Type} [Fintype X] [Fintype Y] {r b Q g : ℕ}

theorem nnz_sub_eq (M L : Matrix X Y ℝ) :
    nnz (M-L) = (Finset.univ.filter (fun z : X × Y => M z.1 z.2 ≠ L z.1 z.2)).card := by
  simp only [nnz,Matrix.sub_apply,ne_eq,sub_eq_zero]

theorem nnz_sub_comm (M L : Matrix X Y ℝ) : nnz (M-L) = nnz (L-M) := by
  rw [nnz_sub_eq,nnz_sub_eq]
  exact congrArg Finset.card (Finset.filter_congr fun _ _ => ne_comm)

/-- The error M−L can have rank up to 2r. On the returned block, at
most r/Q additional rank is needed over the rank of L. -/
theorem sparse_edit_block (M L : Matrix X Y ℝ) (hr : 0 < r) (hQ : 0 < Q)
    (hb : 16*Q*b ≤ r) (hM : M.rank ≤ r) (hL : L.rank ≤ r)
    (hs : r * nnz (M-L) ≤ b * (Fintype.card X * Fintype.card Y)) :
    ∃ (U : Finset X) (V : Finset Y),
      Fintype.card X ≤ 2*U.card ∧ Fintype.card Y ≤ 2^(32*Q*b+1)*V.card ∧
      (M.submatrix (Subtype.val : ↥U → X) (Subtype.val : ↥V → Y)).rank ≤ L.rank + r/Q := by
  have herr : (L-M).rank ≤ 2*r := (rank_sub L M).trans (by omega)
  rw [nnz_sub_comm M L] at hs
  obtain ⟨U,V,hU,hV,he⟩ := sparse_rank_block_scaled (L-M) hr hQ (by
    rw [show 8*Q*2*b = 16*Q*b by ring]
    exact hb) herr hs
  rw [show 8*Q*2*2*b = 32*Q*b by ring] at hV
  let u := (Subtype.val : ↥U → X)
  let v := (Subtype.val : ↥V → Y)
  refine ⟨U,V,hU,hV,?_⟩
  have h := (rank_sub (L.submatrix u v) ((L-M).submatrix u v)).trans
    (Nat.add_le_add (Matrix.rank_submatrix_le L u v) he)
  have hsub : L.submatrix u v - (L-M).submatrix u v = M.submatrix u v := by
    ext i j
    simp only [Matrix.sub_apply,Matrix.submatrix_apply,sub_sub_cancel]
  rwa [hsub] at h

/-- A relative rank saving of 1/g on the edited matrix yields a
saving of at least 1/(2g) on a large unedited block. -/
theorem sparse_edit_drop (M L : Matrix X Y ℝ) (hr : 0 < r) (hg : 0 < g)
    (hb : 32*g*b ≤ r) (hM : M.rank ≤ r) (hL : g*L.rank + r ≤ g*r)
    (hs : r * nnz (M-L) ≤ b * (Fintype.card X * Fintype.card Y)) :
    ∃ (U : Finset X) (V : Finset Y),
      Fintype.card X ≤ 2*U.card ∧ Fintype.card Y ≤ 2^(64*g*b+1)*V.card ∧
      2*g * (M.submatrix (Subtype.val : ↥U → X) (Subtype.val : ↥V → Y)).rank + r ≤ 2*g*r := by
  have hL' : L.rank ≤ r := Nat.le_of_mul_le_mul_left (by omega) hg
  obtain ⟨U,V,hU,hV,he⟩ := sparse_edit_block M L hr (Nat.mul_pos (by decide : 0 < 2) hg)
    (by rw [show 16*(2*g)*b = 32*g*b by ring]; exact hb) hM hL' hs
  rw [show 32*(2*g)*b = 64*g*b by ring] at hV
  refine ⟨U,V,hU,hV,?_⟩
  apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left (2*g) he) _)
  rw [Nat.mul_add,Nat.mul_assoc 2 g L.rank,Nat.mul_assoc 2 g r]
  have := Nat.mul_div_le r (2*g)
  omega

end LogRank
