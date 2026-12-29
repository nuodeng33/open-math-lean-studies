module

public import LogRank.TallyFinal
public import LogRank.RankDrop

/-! Rank padding for monotone transfer of large one-color requirements. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tally

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


open Module

/-- An arbitrary table with an identity block on fresh inputs. -/
def append (f : X → Y → Bool) (k : ℕ) : X ⊕ Fin k → Y ⊕ Fin k → Bool
  | .inl x, .inl y => f x y
  | .inr i, .inr j => decide (i = j)
  | _, _ => false

theorem right_span (f : X → Y → Bool) (k : ℕ) :
    (LinearMap.funLeft ℝ ℝ (Sum.inl : X → X ⊕ Fin k)).ker ≤
      Submodule.span ℝ (Set.range (bitMatrix (append f k)).col) := by
  intro x hx
  have h (i : X) : x (.inl i) = 0 := congrFun (LinearMap.mem_ker.mp hx) i
  have he : x = ∑ j : Fin k, x (.inr j) • (bitMatrix (append f k)).col (.inr j) := by
    funext i
    cases i <;> simp [Finset.sum_apply,Matrix.col_apply,append,h]
  rw [he]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self _))

theorem left_rank [Fintype X] [Fintype Y] (f : X → Y → Bool) (k : ℕ) :
    ((bitMatrix (append f k)).submatrix Sum.inl id).rank = (bitMatrix f).rank := by
  rw [← finrank_span_range_col,← finrank_span_range_col]
  apply congrArg (fun S : Submodule ℝ (X → ℝ) => finrank ℝ S)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    cases j with
    | inl y => exact Submodule.subset_span ⟨y,rfl⟩
    | inr i =>
      have he : ((bitMatrix (append f k)).submatrix Sum.inl id).col (.inr i) = 0 := by
        funext x
        simp [Matrix.col_apply,append]
      rw [he]
      exact Submodule.zero_mem _
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact Submodule.subset_span ⟨.inl j,rfl⟩

theorem append_rank [Fintype X] [Fintype Y] (f : X → Y → Bool) (k : ℕ) :
    (commMatrix (append f k)).rank = (commMatrix f).rank + k := by
  let p := LinearMap.funLeft ℝ ℝ (Sum.inl : X → X ⊕ Fin k)
  have hp : Function.Surjective p :=
    fun y => ⟨Sum.elim y (fun _ => 0),rfl⟩
  have hr := p.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hp,finrank_top,finrank_pi,finrank_pi,
    Fintype.card_sum,Fintype.card_fin] at hr
  have he := rank_restrict_rows (bitMatrix (append f k)) (Sum.inl : X → X ⊕ Fin k)
  rw [inf_eq_right.mpr (right_span f k),left_rank] at he
  rw [matrix_eq,matrix_eq,← he]
  exact congrArg _ (Nat.add_left_cancel hr)

end LogRank.Tally
