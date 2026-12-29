module

public import LogRank.NestedSuccessor

/-! Recover a common corner from the sampled labels without prescribing any initial positions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairedSample

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

variable {f : X → Y → Bool} {A I : Finset X} {C J : Finset Y}

/-- First reduce the rows against every column. -/
theorem select_rows [Fintype X] [Fintype Y] (f : X → Y → Bool) (A : Finset X) :
    ∃ I ⊆ A, I.card ≤ (commMatrix f).rank ∧
      A ⊆ Tally.hull f univ univ I := by
  obtain ⟨I,hi,_,he,hh⟩ := Tally.extend f (subset_univ A) (empty_subset _)
    (C := univ) (Nat.eq_zero_of_le_zero (by simpa using height_le f ∅ univ))
  rw [empty_union] at he hh
  exact ⟨I,hi,he.ge.trans (rank_pullInputs _ Subtype.val Subtype.val),hh⟩

/-- Select a column basis on those rows. The resulting rectangle spans
at most that many dimensions, even on the first expanded row set. -/
theorem select_cols [Fintype Y] (f : X → Y → Bool) (I : Finset X) (C : Finset Y) :
    ∃ J ⊆ C, J.card ≤ I.card ∧ dim f I J = J.card ∧
      C ⊆ Tally.hull (Function.swap f) univ I J := by
  obtain ⟨J,hj,_,he,hh⟩ := Tally.extend (Function.swap f) (subset_univ C) (empty_subset _)
    (C := I) (Nat.eq_zero_of_le_zero (by simpa using height_le (Function.swap f) ∅ I))
  rw [empty_union] at he hh
  rw [dual] at he
  exact ⟨J,hj,he.ge.trans (height_le _ _ _),he,hh⟩

variable [Fintype Y]

theorem restrict_hull [Fintype X] (f : X → Y → Bool) (I : Finset X) (C : Finset Y) :
    dim f (Tally.hull f univ univ I) C ≤ dim f I C := by
  have hc := Tally.cross f (in_hull (f := f) (C := univ) (subset_univ I)) (subset_univ C)
  have hm : dim f (Tally.hull f univ univ I) univ ≤ dim f I univ := hull_dim
  omega

theorem fixed_frame [Fintype X] (he : dim f I J = J.card) :
    ∃ B ⊆ I, Frame f (Tally.hull f univ univ I)
      (Tally.hull (Function.swap f) univ I J) B J := by
  obtain ⟨B,hb,hk,hj⟩ := choose_columns (Function.swap f) J I
  rw [dual f I J,he] at hk
  rw [dual] at hj
  have h₁ := hb.trans (in_hull (f := f) (C := univ) (subset_univ I))
  have h₂ := in_hull (f := Function.swap f) (C := I) (subset_univ J)
  refine ⟨B,hb,h₁,h₂,hk,hj,le_antisymm ?_ (hj.ge.trans (mono f h₁ h₂))⟩
  apply (restrict_hull f I _).trans
  rw [← dual f I _,hk,← he,← dual f I J]
  exact hull_dim

end LogRank.PairedSample
