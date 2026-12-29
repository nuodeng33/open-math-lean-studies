module

public import LogRank.TallyAvoid

/-! A common patch for an arbitrary coupled distribution with finite uniform source. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tally

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


variable [Fintype X] [Fintype Y] [Fintype Z] [Nonempty Z]
  {f : X → Y → Bool} {U : Finset X} {V : Finset Y}

/-- Arbitrary pairs of labels, including repetitions and correlated choices.
A patch on the original alphabets retains a positive fraction of the pairs. -/
theorem paired (h : Request f U V t m b) (l : Z → X) (e : Z → Y) :
    ∃ (R : Finset X) (C : Finset Y), Relay.Patch f R C (t+2) ∧
      Fintype.card Z ≤ 2^b * (univ.filter fun z => l z ∈ R ∧ e z ∈ C).card := by
  obtain ⟨I,J,p,hi,hj,hm,hb⟩ := h.initial
  let D : Deck Z X m (t+1) := ⟨U,l,h.smallX⟩
  let E : Deck Z Y m (t+1) := ⟨V,e,h.smallY⟩
  have hh : Valid f D E univ univ I J D.labels E.labels univ (t+1) := by
    intro w _
    exact ⟨⟨hi.trans (D.base_sub w),subset_univ _,Subset.rfl⟩,
      ⟨hj.trans (E.base_sub w),subset_univ _,Subset.rfl⟩,
      h.valid _ _ (D.base_sub w) (E.base_sub w) (D.short w) (E.short w)⟩
  have he : Frozen (univ : Words Z m) ∅ := fun _ hi => False.elim (notMem_empty _ hi)
  obtain ⟨W,T,R,C,q,hp,hq⟩ := tree Z m (t+1) t p univ_nonempty he hh
  refine ⟨R,C,hp,volume q hm hb _ (fun w j i => mem_filter.mpr
    ⟨mem_univ _,(hq w j).1 (D.pos_mem w i),(hq w j).2 (E.pos_mem w i)⟩)⟩

end LogRank.Tally
