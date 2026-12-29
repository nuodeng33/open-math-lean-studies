module

public import LogRank.BoardRank

/-! Any linear test vanishing on the old columns has response rank no greater than the added rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Switchboard

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s a b c d h k n r : ℕ}


def answers (M : Matrix X Y ℝ) (L : (X → ℝ) →ₗ[ℝ] (Z → ℝ)) :=
  Matrix.of (fun z y => L (M.col y) z)

theorem excess [Fintype X] [Fintype Y] [Fintype A] (M : Matrix X Y ℝ)
    (e : A → Y) (L : (X → ℝ) →ₗ[ℝ] (Z → ℝ))
    (hz : ∀ i, L (M.col (e i)) = 0) :
    (answers M L).rank + (M.submatrix id e).rank ≤ M.rank := by
  let V := Submodule.span ℝ (Set.range M.col)
  let F := L.comp V.subtype
  have h₁ : Submodule.span ℝ (Set.range (answers M L).col) ≤ F.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨M.col i,Submodule.subset_span (Set.mem_range_self i)⟩,rfl⟩
  have h₂ : Submodule.span ℝ (Set.range (M.submatrix id e).col) ≤
      (F.ker).map V.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨M.col (e i),Submodule.subset_span (Set.mem_range_self _)⟩,hz i,rfl⟩
  have hv := F.finrank_range_add_finrank_ker
  rw [← finrank_span_range_col,← finrank_span_range_col,← finrank_span_range_col]
  exact (Nat.add_le_add (Submodule.finrank_mono h₁)
    ((Submodule.finrank_mono h₂).trans (Submodule.finrank_map_le _ _))).trans_eq hv

def five : Finset ℝ := {-2,-1,0,1,2}

theorem answer_codes [Fintype X] [Fintype Y] (M : Matrix X Y ℝ)
    (hv : ∀ x y, M x y ∈ five) :
    Fintype.card (Set.range M.col) ≤ 5^M.rank := by
  obtain ⟨u,hu⟩ := matrix_row_separator Mᵀ
  let z (v : Set.range M.col) (i) : five := ⟨v.val (u i),by
    obtain ⟨y,hy⟩ := v.property
    rw [← hy]
    exact hv _ _⟩
  have hi : Function.Injective z := by
    rintro ⟨_,⟨j,rfl⟩⟩ ⟨_,⟨k,rfl⟩⟩ he
    exact Subtype.ext ((hu j k).mpr fun i => congrArg Subtype.val (congrFun he i))
  have h : five.card = 5 := by norm_num [five]
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,h,rank_transpose] using
    Fintype.card_le_of_injective z hi

end LogRank.Switchboard
