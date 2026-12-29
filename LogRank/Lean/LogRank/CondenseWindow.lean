module

public import LogRank.ResilientSaving

/-! A row is accepted when its restriction to the current columns belongs to the span of sampled rows. This controls rank for every later choice of columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Condense

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {M : Matrix X Y ℝ} {f : X → Y → Bool} {l : Fin m → X} {e : Fin m → Y}
  {S T : Finset (Fin m)} {R : Finset X} {C : Finset Y}

abbrev Pick (l : Fin m → X) (S : Finset (Fin m)) (i : S) := l i.val

abbrev slab (M : Matrix X Y ℝ) (R : Finset X) (C : Finset Y) :=
  M.submatrix (Subtype.val : R → X) (Subtype.val : C → Y)

def sectionRows (M : Matrix X Y ℝ) (C : Finset Y)
    (l : Fin m → X) (S : Finset (Fin m)) :=
  Submodule.span ℝ (Set.range (M.submatrix (Pick l S) (Subtype.val : C → Y)).row)

def window (M : Matrix X Y ℝ) (R : Finset X) (C : Finset Y)
    (l : Fin m → X) (S : Finset (Fin m)) :=
  R.filter fun x => (fun j : C => M x j.val) ∈ sectionRows M C l S

theorem stays {i : Fin m} (hi : i ∈ S) (hx : l i ∈ R) :
    l i ∈ window M R C l S :=
  mem_filter.mpr ⟨hx,Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩⟩

theorem bound {I : Type} [Finite I] (v : I → Y) (hv : ∀ i, v i ∈ C) :
    (M.submatrix (Subtype.val : window M R C l S → X) v).rank ≤
      (M.submatrix (Pick l S) v).rank := by
  let u : I → ↥C := fun i => ⟨v i,hv i⟩
  let L := LinearMap.funLeft ℝ ℝ u
  rw [← finrank_span_range_row,← finrank_span_range_row]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  have h : (fun j : C => M x.val j.val) ∈ sectionRows M C l S := (mem_filter.mp x.property).2
  have hh : L (fun j : C => M x.val j.val) ∈ (sectionRows M C l S).map L := ⟨_,h,rfl⟩
  rw [sectionRows,Submodule.map_span,← Set.range_comp] at hh
  exact hh

end LogRank.Condense
