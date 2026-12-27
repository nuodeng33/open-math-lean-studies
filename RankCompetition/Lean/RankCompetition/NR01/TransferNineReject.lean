module

public import RankCompetition.NR01.TransferNineMirror
public import RankCompetition.NR01.TransferNineFourBound

/-! The two direct rejection tests check an excessive
number of masks containing a triple, or contained in a
five-element set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine

def tripleReject (x r : ℕ) : Bool :=
  let a := digit r 2
  let b := digit r 3
  let c := digit r 4
  decide (a < b ∧ b < c ∧ 4 < (x &&& (slot a.val &&& slot b.val &&& slot c.val)) % 31)

def fiveReject (x r : ℕ) : Bool :=
  let a := digit r 2
  let b := digit r 3
  let c := digit r 4
  let d := digit r 5
  decide (a < b ∧ b < c ∧ c < d ∧ 2 <
    removeBits x (slot a.val ||| slot b.val ||| slot c.val ||| slot d.val) % 31)

lemma triple_masks (V : Family) (a b c : Label) :
    word (containing V {a,b,c}) =
      word V &&& (slot a.val &&& slot b.val &&& slot c.val) := by
  apply word_filter
  intro S _
  simp only [Nat.testBit_and,Bool.and_eq_true,slot_test]
  simp [insert_subset_iff,and_assoc]

lemma five_masks (V : Family) (a b c d : Label) :
    word (below V ({a,b,c,d}:Pattern)ᶜ) =
      removeBits (word V) (slot a.val ||| slot b.val ||| slot c.val ||| slot d.val) := by
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  rw [remove_test,word_spec,word_spec]
  have hx (S : Pattern) : S ⊆ ({a,b,c,d}:Pattern)ᶜ ↔
      (slot a.val ||| slot b.val ||| slot c.val ||| slot d.val).testBit (index S) ≠ true := by
    simp only [Nat.testBit_or,Ne,Bool.or_eq_true,slot_test]
    constructor
    · intro h
      rintro (((h'|h')|h')|h') <;> exact mem_compl.mp (h h') (by simp)
    intro h i hi
    apply mem_compl.mpr
    intro ht
    apply h
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> tauto
  constructor
  · rintro ⟨S,hS,rfl⟩
    exact ⟨⟨S,(mem_filter.mp hS).1,rfl⟩,(hx S).mp (mem_filter.mp hS).2⟩
  rintro ⟨⟨S,hS,rfl⟩,hn⟩
  exact ⟨S,mem_filter.mpr ⟨hS,(hx S).mpr hn⟩,rfl⟩

variable {W : Submodule ℝ Vector} {b : Vector} (F : Layer W b)
    (e : Equiv.Perm Label) (r : ℕ)

include F in
lemma no_triple : tripleReject (word (family W b e)) r ≠ true := by
  simp only [Ne,tripleReject,decide_eq_true_eq]
  rintro ⟨ha,hb,h⟩
  have hv := (regular F e).size
  rw [← triple_masks,containing,word_count _ ((card_filter_le _ _).trans hv)] at h
  exact h.not_ge (common_bound F e _ (card_eq_three.mpr
    ⟨_,_,_,ha.ne,(ha.trans hb).ne,hb.ne,rfl⟩))

include F in
lemma no_five : fiveReject (word (family W b e)) r ≠ true := by
  simp only [Ne,fiveReject,decide_eq_true_eq]
  rintro ⟨ha,hb,hc,h⟩
  have hv := (regular F e).size
  rw [← five_masks,below,word_count _ ((card_filter_le _ _).trans hv)] at h
  have hh := (regular F e).pairs ({digit r 2,digit r 3,digit r 4,digit r 5}:Pattern)ᶜ
    (by rw [card_compl,Fintype.card_fin,show ({digit r 2,digit r 3,digit r 4,digit r 5}:Pattern).card = 4 from
      card_eq_four.mpr ⟨_,_,_,_,ha.ne,(ha.trans hb).ne,((ha.trans hb).trans hc).ne,hb.ne,
        (hb.trans hc).ne,hc.ne,rfl⟩])
  unfold below at hh
  omega

end RankCompetition.NR01.Odd.Nine
