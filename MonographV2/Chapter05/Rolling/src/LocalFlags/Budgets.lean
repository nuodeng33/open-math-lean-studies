module

public import LocalFlags.Restrictions

@[expose] public section
namespace MultiplicationBudget.LocalFlags
open CutRanks Variations Specialization ProjectiveSections Submodule Polynomial
noncomputable section

open Module Finset

variable {L : Type} [Field L] [CharZero L] {D : Finset ℕ}
  {f g : L[X]} {w : D → ℕ → L} {S : Directions L} {a b : D} {z m : ℕ}

def lowChoices (O : ValuationSubring L) (S : Directions L) (x : D → L) (m : ℕ) :=
  choices O S x ∩ upto D m

lemma choices_le (O : ValuationSubring L) (S : Directions L)
    (deg : f.natDegree = a.val) :
    choices O S (coordinates D f) ⊆ upto D a.val := by
  intro i hi
  rw [upto_iff,←deg]
  exact le_natDegree_of_ne_zero (possible_nonzero (j := i) (x := coordinates D f) hi)

lemma Data.first_low (h : Data S w a b z f g) (ba : b.val ≤ a.val)
    (O : ValuationSubring L) :
    (upto D (threshold a.val b.val z)).card ≤
      (lowChoices O S (coordinates D f) (threshold a.val b.val z)).card + slack S D f a := by
  have low : threshold a.val b.val z ≤ a.val := (min_le_left ..).trans ba
  let A := choices O S (coordinates D f)
  let B := upto D (threshold a.val b.val z)
  have le : A ∪ B ⊆ upto D a.val := union_subset (choices_le O S h.deg₁) (upto_mono low)
  have full : variation S (coordinates D f)+1 ≤ A.card :=
    normalized_choices (x := coordinates D f) (a := a) h.top₁ O S
  have size := card_le_card le
  have both := card_union_add_card_inter A B
  change B.card ≤ (A ∩ B).card + ((upto D a.val).card-(variation S (coordinates D f)+1))
  omega

lemma Data.second_low (h : Data S w a b z f g) (O : ValuationSubring L) :
    ∃ T ≤ remnant S D f, (upto D (threshold a.val b.val z)).card ≤
      (lowChoices O T (coordinates D g) (threshold a.val b.val z)).card +
        unused S D f g a b z := by
  let B := upto D (threshold a.val b.val z)
  have fit := card_le_card (low_allowed (a := a) (b := b) (z := z))
  have bound := h.second_bound
  rcases (show threshold a.val b.val z ≤ b.val from min_le_left ..).eq_or_lt with eq|lt
  · refine ⟨remnant S D f,le_rfl,?_⟩
    have full := normalized_choices (x := coordinates D g) (a := b) h.top₂ O (remnant S D f)
    rw [lowChoices,eq,inter_eq_left.mpr (choices_le _ _ h.deg₂),unused]
    rw [eq] at fit
    omega
  let T := tailDirections S D f g a b z
  refine ⟨T,inf_le_left,?_⟩
  have le : variation T (coordinates D g) ≤
      (lowChoices O T (coordinates D g) (threshold a.val b.val z)).card := by
    apply read_bound
    intro d hd kill
    apply detect (O := O) hd
    intro i hi
    rcases le_or_gt i.val (threshold a.val b.val z) with lo|high
    · exact kill i (mem_inter.mpr ⟨hi,upto_iff.mpr lo⟩)
    exact h.frozen hd high
  have cost : variation (remnant S D f) (coordinates D g) ≤
      (fixedRows D a b z).card+variation T (coordinates D g) :=
    split _ _ _
  have count := h.tail_cost lt
  unfold unused
  omega

end
end MultiplicationBudget.LocalFlags
