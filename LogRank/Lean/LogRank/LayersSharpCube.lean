module

public import LogRank.HaloDegreeStep
public import LogRank.HaloWalsh

/-! The coordinate table on the binary cube has one additional
zero column. Its real bit rank is exactly the number of coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers

open Finset Matrix Fork Halo LogRankConjecture

variable {r : ℕ}

def cubeTable (r : ℕ) (x : Fin r → ZMod 2) : Option (Fin r) → Bool
  | none => false
  | some j => decide (x j ≠ 0)

theorem cube_rank (r : ℕ) : (commMatrix (cubeTable r)).rank = r := by
  let M := commMatrix (cubeTable r)
  let B := M.submatrix id some
  have hu : M.rank ≤ B.rank := by
    rw [← finrank_span_range_col,← finrank_span_range_col]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    cases j with
    | none =>
      have hz : M.col none = 0 := by
        ext i
        simp [M,commMatrix,cubeTable]
      rw [hz]
      exact Submodule.zero_mem _
    | some j => exact Submodule.subset_span ⟨j,rfl⟩
  refine le_antisymm (hu.trans (B.rank_le_card_width.trans_eq (Fintype.card_fin _))) ?_
  let p : Fin r → Fin r → ZMod 2 := fun i => Pi.single i 1
  have he : M.submatrix p some = 1 := by
    ext i j
    rw [Matrix.one_apply]
    by_cases h : i = j
    · simp [M,commMatrix,cubeTable,p,h]
    simp [M,commMatrix,cubeTable,p,h,Ne.symm h]
  have hl := M.rank_submatrix_le p some
  rw [he,rank_one,Fintype.card_fin] at hl
  exact hl

def cubeAxis (r : ℕ) : Option (Fin r) → Fin r → ZMod 2
  | none => 0
  | some j => Pi.single j 1

theorem cube_sign (x g : Fin r → ZMod 2) (j : Option (Fin r)) :
    walshChar (x + cubeAxis r j) g =
      walshChar x g * Paths.signed (cubeTable r) g j := by
  rw [walshChar_mult,walshChar_symm (cubeAxis r j)]
  congr 1
  cases j with
  | none => simp [walshChar,cubeAxis,Paths.signed,cubeTable]
  | some j =>
    rw [walshChar,cubeAxis,dotProduct_single_one]
    by_cases h : g j = 0 <;> simp [h,Paths.signed,cubeTable]

private theorem weight_up (x : Fin r → ZMod 2) (j : Option (Fin r)) :
    cubeWeight (x + cubeAxis r j) ≤ cubeWeight x + 1 := by
  cases j with
  | none =>
    rw [cubeAxis,add_zero]
    exact Nat.le_succ _
  | some j =>
    unfold cubeWeight
    refine le_trans (card_le_card ?_) (card_insert_le j _)
    intro i hi
    by_cases he : i = j
    · exact mem_insert.mpr (Or.inl he)
    refine mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,?_⟩))
    simpa [cubeAxis,Pi.single_eq_of_ne he] using (mem_filter.mp hi).2

theorem weight_down (x : Fin r → ZMod 2) (j : Option (Fin r)) :
    cubeWeight x ≤ cubeWeight (x + cubeAxis r j) + 1 := by
  have hh := weight_up (x + cubeAxis r j) j
  rw [add_assoc,walsh_binary r (cubeAxis r j),add_zero] at hh
  exact hh

end LogRank.Layers
