module

public import LogRank.CondenseWindow

/-! At each vertex use two bases relative to the parent rectangle. The resulting joint rank is bounded by the rank on the sampled subtable. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Condense

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {M : Matrix X Y ℝ} {f : X → Y → Bool} {l : Fin m → X} {e : Fin m → Y}
  {S T : Finset (Fin m)} {R : Finset X} {C : Finset Y}

theorem meet (hu : ∀ i ∈ S, l i ∈ R) :
    (slab M (window M R C l S) (window Mᵀ C R e T)).rank ≤
      (M.submatrix (Pick l S) (Pick e T)).rank := by
  apply (bound (M := M) (C := C) (R := R) (l := l) (S := S)
    (Subtype.val : window Mᵀ C R e T → Y) (fun x => (mem_filter.mp x.property).1)).trans
  rw [← rank_transpose (M.submatrix (Pick l S) (Subtype.val : window Mᵀ C R e T → Y)),
    ← rank_transpose (M.submatrix (Pick l S) (Pick e T)),transpose_submatrix,transpose_submatrix]
  exact bound (Pick l S) (fun x => hu x.val x.property)

open Subtable

theorem record (hu : ∀ i ∈ S, l i ∈ R) (hd : (slab M R C).rank ≤ d) :
    ∃ z : Index m d, window M R C l (uses z) = window M R C l S := by
  let N := (M.submatrix (Pick l S) (Subtype.val : C → Y))ᵀ
  let p : ↥S → ↥R := fun i => ⟨l i.val,hu i.val i.property⟩
  have hr : N.rank ≤ d := by
    rw [show N.rank = _ from rank_transpose _]
    exact ((slab M R C).rank_submatrix_le p id).trans hd
  obtain ⟨u,_,he⟩ := code_columns N
  obtain ⟨z,hz⟩ := encode u hr
  have hrange : Set.range (M.submatrix (Pick l (uses z)) (Subtype.val : C → Y)).row =
      Set.range (N.col ∘ u) := by
    ext y
    constructor
    · rintro ⟨j,rfl⟩
      obtain ⟨i,hi⟩ := (hz j.val).mp j.property
      refine ⟨i,?_⟩
      change (fun k : C => M (l (u i).val) k.val) = fun k : C => M (l j.val) k.val
      rw [hi]
    rintro ⟨i,rfl⟩
    exact ⟨⟨(u i).val,(hz _).mpr ⟨i,rfl⟩⟩,rfl⟩
  have h : sectionRows M C l (uses z) = sectionRows M C l S := by
    rw [sectionRows,hrange,he]
    rfl
  exact ⟨z,by simp only [window,h]⟩

end LogRank.Condense
