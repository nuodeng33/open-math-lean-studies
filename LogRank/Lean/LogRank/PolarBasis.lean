module

public import LogRank.PolarComplete

/-! Two independently selected bases turn any promise on all submatrices into a bound on the original rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Polar

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {x y a b u v : ℝ}

theorem basis (M : Matrix X Y ℝ) [Fintype Y] :
    ∃ S : Finset Y, S.card = M.rank ∧
      ∀ A : Finset Y, A ⊆ S → (M.submatrix id (Subtype.val : A → Y)).rank = A.card := by
  obtain ⟨s,hi,_⟩ := code_columns M
  refine ⟨univ.map s,by simp,fun A hA => ?_⟩
  have hp (a : A) : ∃ k, s k = a.val := by
    obtain ⟨k,_,hk⟩ := mem_map.mp (hA a.property)
    exact ⟨k,hk⟩
  choose g hg using hp
  have hh : Function.Injective g := fun a b he => Subtype.ext
    ((hg a).symm.trans ((congrArg s he).trans (hg b)))
  have hl : LinearIndependent ℝ (M.submatrix id (Subtype.val : A → Y)).col := by
    have he : (M.submatrix id (Subtype.val : A → Y)).col = (M.col ∘ s) ∘ g := by
      funext a x
      simp [Matrix.col_apply,hg]
    rw [he]
    exact hi.comp _ hh
  rw [← Matrix.finrank_span_range_col,finrank_span_eq_card hl,Fintype.card_coe]

variable [Fintype X] [Fintype Y]

theorem corner (M : Matrix X Y ℝ) :
    ∃ (U : Finset X) (V : Finset Y), U.card = M.rank ∧ V.card = M.rank ∧
      ∀ (A : Finset X) (B : Finset Y), A ⊆ U → B ⊆ V →
        A.card+B.card ≤ M.rank +
          (M.submatrix (Subtype.val : A → X) (Subtype.val : B → Y)).rank := by
  obtain ⟨U,hu,h⟩ := basis Mᵀ
  obtain ⟨V,hv,k⟩ := basis M
  rw [rank_transpose] at hu
  refine ⟨U,V,hu,hv,fun A B ha hb => ?_⟩
  have hx := h A ha
  rw [← Matrix.transpose_submatrix,rank_transpose] at hx
  simpa only [hx,k B hb] using
    rank_cross M (Subtype.val : A → X) (Subtype.val : B → Y)

end LogRank.Polar
