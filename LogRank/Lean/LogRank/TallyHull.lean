module

public import LogRank.TallySub
public import LogRank.GreedyBasis

/-! Extend a partially routed independent set and retain every sampled row in its span. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tally

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


open Greedy

variable {f : X → Y → Bool} {R A I U : Finset X} {C B J : Finset Y}

abbrev strip (f : X → Y → Bool) (C : Finset Y) :=
  (commMatrix f).submatrix id (Subtype.val : C → Y)

def hull (f : X → Y → Bool) (R : Finset X) (C : Finset Y) (I : Finset X) :=
  R.filter fun x => (strip f C).row x ∈ spanRows (strip f C) I

theorem hull_sub : hull f R C I ⊆ R := filter_subset _ _

theorem in_hull (hi : I ⊆ R) : I ⊆ hull f R C I :=
  fun _ hx => mem_filter.mpr ⟨hi hx,mem_span _ hx⟩

theorem hull_dim : dim f (hull f R C I) C ≤ dim f I C := by
  change rrank (strip f C) _ ≤ rrank (strip f C) _
  rw [← spanRows_dim,← spanRows_dim]
  exact Submodule.finrank_mono (span_le _ fun _ hx => (mem_filter.mp hx).2)

/-- Extend the inherited labels without charging for them a second time. -/
theorem extend (f : X → Y → Bool) (ha : A ⊆ R) (hi : I ⊆ A)
    (hu : dim f I C = I.card) :
    ∃ H ⊆ A, Disjoint I H ∧ dim f (I ∪ H) C = (I ∪ H).card ∧
      A ⊆ hull f R C (I ∪ H) := by
  let L := A.powerset.filter fun U => I ⊆ U ∧ dim f U C = U.card
  obtain ⟨U,hU,hm⟩ := L.exists_max_image card
    ⟨I,mem_filter.mpr ⟨mem_powerset.mpr hi,Subset.rfl,hu⟩⟩
  obtain ⟨hU,hI,hr⟩ := mem_filter.mp hU
  have he := mem_powerset.mp hU
  refine ⟨U \ I,sdiff_subset.trans he,disjoint_sdiff_self_right,?_⟩
  rw [union_sdiff_of_subset hI]
  refine ⟨hr,fun x hx => mem_filter.mpr ⟨ha hx,?_⟩⟩
  by_contra hv
  have hn : x ∉ U := fun h => hv (mem_span _ h)
  have hz : dim f U C < dim f (insert x U) C := rrank_insert (strip f C) U x hv
  have hc := height_le f (insert x U) C
  have hk := card_insert_of_notMem hn
  have hl := hm (insert x U) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hx he),hI.trans (subset_insert _ _),by omega⟩)
  omega

theorem choose_columns (f : X → Y → Bool) (I : Finset X) (C : Finset Y) :
    ∃ J ⊆ C, J.card = dim f I C ∧ dim f I J = J.card := by
  obtain ⟨H,hH,_,hd,hs⟩ := extend (Function.swap f) (R := C) (Subset.refl C)
    (empty_subset _) (C := I) (Nat.eq_zero_of_le_zero (by
      simpa using height_le (Function.swap f) ∅ I))
  rw [empty_union] at hd hs
  have ht := (mono (Function.swap f) hs (Subset.refl I)).trans hull_dim
  rw [dual f I H] at hd
  rw [dual f I C,dual f I H] at ht
  exact ⟨H,hH,hd.symm.trans (le_antisymm (mono f (Subset.refl I) hH) ht),hd⟩

end LogRank.Tally
