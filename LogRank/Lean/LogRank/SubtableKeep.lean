module

public import LogRank.SubtableSmall

/-! Adjoin an actual full-rank minor without compromising the depth of the sampled table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Subtable

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

def Witness (f : X → Y → Bool) (m d : ℕ) : Prop :=
  ∃ (A : Finset X) (B : Finset Y), A.card ≤ m ∧ B.card ≤ m ∧
    (commMatrix (cut f A B)).rank = (commMatrix f).rank ∧
    d ≤ detCommComplexity (cut f A B)

theorem keep {A : Finset X} {B : Finset Y} (ha : A.card ≤ m) (hb : B.card ≤ m)
    (hc : d ≤ detCommComplexity (cut f A B)) :
    Witness f (m+(commMatrix f).rank) d := by
  obtain ⟨R,C,hr,hs,h⟩ := Polar.corner (commMatrix f)
  refine ⟨A ∪ R,B ∪ C,(card_union_le _ _).trans (Nat.add_le_add ha hr.le),
    (card_union_le _ _).trans (Nat.add_le_add hb hs.le),?_,
    hc.trans (monotone subset_union_left subset_union_left f).1⟩
  have he : R.card+C.card ≤ (commMatrix f).rank+(commMatrix (cut f R C)).rank :=
    h R C Subset.rfl Subset.rfl
  have hh := (monotone (show R ⊆ A ∪ R from subset_union_right)
    (show C ⊆ B ∪ C from subset_union_right) f).2
  exact le_antisymm (rank_pullInputs f _ _) ((by omega : (commMatrix f).rank ≤
    (commMatrix (cut f R C)).rank).trans hh)

omit [Fintype X] [Fintype Y] in
theorem Witness.weaken (h : Witness f m d) (hm : m ≤ n) (hd : c ≤ d) :
    Witness f n c := by
  obtain ⟨A,B,ha,hb,he,ht⟩ := h
  exact ⟨A,B,ha.trans hm,hb.trans hm,he,hd.trans ht⟩

theorem Hard.witness (h : Hard f m c) :
    Witness f (m+(commMatrix f).rank) (c+1) := by
  obtain ⟨_,_,ha,hb,hh⟩ := h.small
  exact keep ha hb hh

end LogRank.Subtable
