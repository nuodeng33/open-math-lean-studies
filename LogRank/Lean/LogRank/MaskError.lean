module

public import LogRank.MaskAmplification

/-! An arbitrary real substitute may also have a low-rank error
after multiplication by the mask. Both ranks count in the test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Masking

open ProductGrowth Relations Unified Exceptional Matrix Finset
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {M L N : Matrix X Y ℝ} {K H : ℕ}

omit [Fintype Y] in
theorem entry_pos {x : X} {y : Y} (hn : N x y ≠ 0) : 0 < N.rank := by
  rw [← space_rank]
  have hy : N.col y ∈ space N := Submodule.subset_span (Set.mem_range_self _)
  exact Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨_,hy⟩,fun e => hn (congrFun (congrArg Subtype.val e) x)⟩

omit [Fintype X] in
theorem sub_error (M L N : Matrix X Y ℝ) (l : I → X) (r : J → Y) :
    (times (M.submatrix l r) (N.submatrix l r)).rank ≤
      L.rank * (N.submatrix l r).rank + (times (L-M) N).rank := by
  have he : times (M.submatrix l r) (N.submatrix l r) =
      times (L.submatrix l r) (N.submatrix l r) - (times (L-M) N).submatrix l r := by
    ext x y
    simp only [times,of_apply,submatrix_apply,Matrix.sub_apply]
    ring
  rw [he]
  exact (rank_sub _ _).trans (Nat.add_le_add
    ((upper _ _).trans (Nat.mul_le_mul_right _ (Matrix.rank_submatrix_le _ _ _)))
    (Matrix.rank_submatrix_le _ _ _))

def Cheap (M L N : Matrix X Y ℝ) (K : ℕ) : Prop :=
  K*(L.rank + (times (L-M) N).rank) + 4*M.rank ≤ K*M.rank

omit [Fintype X] in
theorem Cheap.kill (h : Cheap M L N K) (l : I → X) (r : J → Y)
    (hn : 0 < (N.submatrix l r).rank)
    (hg : K*M.rank*(N.submatrix l r).rank <
      K*(times (M.submatrix l r) (N.submatrix l r)).rank + 4*M.rank*(N.submatrix l r).rank) :
    False := by
  have hs := Nat.mul_le_mul_left K (sub_error M L N l r)
  have he := Nat.mul_le_mul_left K (Nat.le_mul_of_pos_right (times (L-M) N).rank hn)
  unfold Cheap at h
  have hu := Nat.mul_le_mul_right (N.submatrix l r).rank h
  nlinarith only [hs,he,hg,hu]

omit [Fintype X] in
theorem blocked {E : Space X} {F : Space Y} {A : Finset X} {D : Finset Y}
    (hs : On M E F A D K) (hn : space N ≤ E) (hn' : space Nᵀ ≤ F)
    (hx : Encoded (space N) K) (hy : Encoded (space Nᵀ) K)
    (hc : Cheap M L N K) : ∀ x ∈ A, ∀ y ∈ D, N x y = 0 := by
  let l := (Subtype.val : ↥A → X)
  let r := (Subtype.val : ↥D → Y)
  intro x hu y hv
  by_contra h
  have hp : 0 < (N.submatrix l r).rank :=
    entry_pos (x := ⟨x,hu⟩) (y := ⟨y,hv⟩) h
  apply hc.kill l r hp
  exact hs _ hp ((space_sub N l r).trans (pull_le hn))
    ((space_sub Nᵀ r l).trans (pull_le hn')) ((hx.restrict l).sub (space_sub N l r))
    ((hy.restrict r).sub (space_sub Nᵀ r l))

end LogRank.Masking
