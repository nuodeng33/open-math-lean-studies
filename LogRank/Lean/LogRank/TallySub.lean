module

public import LogRank.TallyPin
public import LogRank.CondenseWindow

/-! Keep a common full-rank corner and project after a one-sided split. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tally

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


variable {f : X → Y → Bool} {R A I U : Finset X} {C B J : Finset Y}

abbrev dim (f : X → Y → Bool) (R : Finset X) (C : Finset Y) :=
  (commMatrix (Subtable.cut f R C)).rank

theorem mono (f : X → Y → Bool) (ha : A ⊆ R) (hb : B ⊆ C) :
    dim f A B ≤ dim f R C :=
  (Subtable.monotone ha hb f).2

theorem dual (f : X → Y → Bool) (R : Finset X) (C : Finset Y) :
    dim (Function.swap f) C R = dim f R C :=
  swap_rank (Subtable.cut f R C)

theorem independent (hi : dim f I C = I.card) (ha : A ⊆ I) :
    dim f A C = A.card := by
  let M := commMatrix (Subtable.cut f I C)
  have hl : LinearIndependent ℝ M.row := by
    rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,finrank_span_range_row,
      Fintype.card_coe]
    exact hi.symm
  let g : ↥A → ↥I := fun x => ⟨x.val,ha x.property⟩
  have hg : Function.Injective g :=
    fun _ _ h => Subtype.ext (congrArg (Subtype.val : I → X) h)
  have he : LinearIndependent ℝ (commMatrix (Subtable.cut f A C)).row := hl.comp g hg
  exact he.rank_matrix.trans (Fintype.card_coe A)

theorem height_le (f : X → Y → Bool) (R : Finset X) (C : Finset Y) :
    dim f R C ≤ R.card :=
  (Matrix.rank_le_card_height _).trans (Fintype.card_coe R).le

theorem cross (f : X → Y → Bool) (ha : A ⊆ R) (hb : B ⊆ C) :
    dim f A C + dim f R B ≤ dim f R C + dim f A B :=
  rank_cross (commMatrix (Subtable.cut f R C))
    (fun x : A => (⟨x.val,ha x.property⟩ : R))
    (fun y : B => (⟨y.val,hb y.property⟩ : C))

/-- Both bases are actual labels. Only their ranks are recorded. -/
structure Frame (f : X → Y → Bool) (R : Finset X) (C : Finset Y)
    (I : Finset X) (J : Finset Y) : Prop where
  rows : I ⊆ R
  cols : J ⊆ C
  eq : I.card = J.card
  core : dim f I J = I.card
  whole : dim f R C = I.card

theorem Frame.swap (u : Frame f R C I J) :
    Frame (Function.swap f) C R J I :=
  ⟨u.cols,u.rows,u.eq.symm,(dual _ _ _).trans (u.core.trans u.eq),
    (dual _ _ _).trans (u.whole.trans u.eq)⟩

theorem Frame.ind (u : Frame f R C I J) (ha : A ⊆ I) :
    dim f A C = A.card :=
  independent (I := I) (le_antisymm (height_le _ _ _)
    (u.core.ge.trans (mono f Subset.rfl u.cols))) ha

theorem Frame.project (u : Frame f R C I J) (ha : A ⊆ R) :
    dim f A C = dim f A J := by
  have hw := u.whole
  have hh := u.core
  have hl := cross f ha u.cols
  have hj : dim f I J ≤ dim f R J := mono f u.rows Subset.rfl
  exact le_antisymm (by omega) (mono _ Subset.rfl u.cols)

theorem first [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    ∃ I J, Frame f univ univ I J ∧ I.card = (commMatrix f).rank := by
  obtain ⟨I,J,hi,hj,he⟩ := Polar.corner (commMatrix f)
  have h : I.card + J.card ≤ (commMatrix f).rank + dim f I J :=
    he I J Subset.rfl Subset.rfl
  have hl : dim f univ univ ≤ (commMatrix f).rank :=
    rank_pullInputs f Subtype.val Subtype.val
  have hu : dim f I J ≤ dim f univ univ := mono f (subset_univ _) (subset_univ _)
  exact ⟨I,J,⟨subset_univ _,subset_univ _,by omega,by omega,by omega⟩,hi⟩

end LogRank.Tally
