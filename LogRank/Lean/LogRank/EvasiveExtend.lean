module

public import LogRank.EvasiveSample
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Replace one redundant label by a new independent original row. A single linear map recovers every old sublist. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Evasive

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {M : Matrix X Y ℝ} {a : Fin m → X} {g : ℕ}

variable [Fintype Y]

theorem map_list (L : (Y → ℝ) →ₗ[ℝ] (Y → ℝ)) {a b : Fin m → X}
    (h : ∀ i, L (M.row (b i)) = M.row (a i)) :
    (M.submatrix a id).rank ≤ (M.submatrix b id).rank := by
  let W := Submodule.span ℝ (Set.range (M.row ∘ b))
  have hs : Submodule.span ℝ (Set.range (M.row ∘ a)) ≤ W.map L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,Submodule.subset_span (Set.mem_range_self i),h i⟩
  rw [← finrank_span_range_row,← finrank_span_range_row]
  exact (Submodule.finrank_mono hs).trans (Submodule.finrank_map_le _ _)

theorem Spread.gain [Finite X] (hs : Spread M r g a) (hm : M.rank ≤ m)
    (hr : (M.submatrix a id).rank < M.rank) :
    ∃ b : Fin m → X, Spread M r g b ∧ (M.submatrix a id).rank < (M.submatrix b id).rank := by
  let U := Submodule.span ℝ (Set.range (M.row ∘ a))
  have hv : ∃ x, M.row x ∉ U := by
    by_contra! h
    have ht : Submodule.span ℝ (Set.range M.row) ≤ U := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      exact h x
    apply hr.not_ge
    rw [← finrank_span_range_row,← finrank_span_range_row]
    exact Submodule.finrank_mono ht
  obtain ⟨x,hx⟩ := hv
  let N := (M.submatrix a id)ᵀ
  obtain ⟨e,_,he⟩ := code_columns N
  have hn : ¬ Function.Surjective e := by
    intro h
    have ht := Fintype.card_le_of_surjective _ h
    rw [Fintype.card_fin,Fintype.card_fin,show N.rank = _ from rank_transpose _] at ht
    omega
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  let b : Fin m → X := fun j => if j=i then x else a j
  obtain ⟨L,hL,hv⟩ := LinearMap.exists_extend_of_notMem U.subtype hx (M.row (a i))
  have h (j : Fin m) : L (M.row (b j)) = M.row (a j) := by
    by_cases hj : j=i
    · subst j
      simpa only [b,ite_true] using hv
    have hk : M.row (a j) ∈ U := Submodule.subset_span (Set.mem_range_self j)
    rw [show b j = a j by simp [b,hj]]
    exact LinearMap.congr_fun hL ⟨_,hk⟩
  refine ⟨b,fun k hk hk' u => (hs k hk hk' u).trans_le
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (map_list L
      (a := a ∘ u) (b := b ∘ u) (M := M) (fun j => h (u j)))) _),?_⟩
  let V := Submodule.span ℝ (Set.range (M.row ∘ b))
  have huv : U ≤ V := by
    change Submodule.span ℝ (Set.range N.col) ≤ V
    rw [← he]
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨e j,congrArg M.row (show b (e j) = a (e j) by simp [b,hi j])⟩
  have hvx : M.row x ∈ V :=
    Submodule.subset_span ⟨i,congrArg M.row (show b i = x by simp [b])⟩
  rw [← finrank_span_range_row,← finrank_span_range_row]
  exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge huv (fun hl => hx (hl hvx)))

end LogRank.Evasive
