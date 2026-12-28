module

public import LocalFlags.Positive

@[expose] public section
namespace MultiplicationBudget.LocalFlags
open CutRanks Variations Specialization ProjectiveSections Submodule Polynomial
noncomputable section

open ReverseBounds Finset

variable {K : Type} [Field K] [CharZero K] {P : Route K} {D : Finset ℕ}
  {i n a b z : ℕ}

lemma first_count (D : Finset ℕ) (a : ℕ) :
    (upto D a).card = (firstRows D a).card := by
  apply Eq.symm
  apply Eq.trans _ (card_image_of_injective (upto D a) Subtype.val_injective)
  apply congrArg Finset.card
  ext x
  rw [firstRows,mem_filter,mem_image]
  constructor
  · exact fun h => ⟨⟨x,h.1⟩,upto_iff.mpr h.2,rfl⟩
  rintro ⟨u,hu,rfl⟩
  exact ⟨u.property,upto_iff.mp hu⟩

lemma high_count (D : Finset ℕ) (a : ℕ) :
    (above D a).card = (highRows D a).card := by
  have eq := upto_size D a
  rw [first_count] at eq
  have := first_high D a
  omega

lemma Selection.le (h : Selection P i D a b z) : charge D a b z ≤ P.loss ⊤ i := by
  obtain ⟨_,_,cost,_⟩ := h.special
  omega

theorem Selection.compare (h : Selection P i D a b z) :
    cost D a z ≤ charge D a b z := by
  have ab := h.order
  have lead : a+b ≤ z ∨ a+b ∈ D := by
    rcases mem_insert.mp h.lead with eq|yes
    · exact Or.inl eq.le
    exact Or.inr yes
  have count := counts (a := ⟨a,h.left⟩) (b := ⟨b,h.right⟩) lead
  dsimp only at count
  have small : (usable D a b z).card ≤ (freeRows D a z).card := by
    rw [←card_image_of_injective _ (Subtype.val_injective (p := fun i => i ∈ D))]
    apply card_le_card
    intro x hx
    obtain ⟨j,hit,rfl⟩ := mem_image.mp hx
    have hv := (mem_filter.mp hit).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨j.property,hv.1.trans ab⟩,hv.2⟩
  have := cost_balance D a z
  have := first_count D a
  omega

lemma threshold_cost (D : Finset ℕ) (a z : ℕ) : (highRows D (z-a)).card ≤ cost D a z := by
  let w := fun j => if z-a < j then (1/2:ℝ) else 0
  have ok : Affordable D a z w := by
    constructor
    · simp [w]
    · intro j _;unfold w;split <;> norm_num
    · intro j _ _;unfold w;split <;> norm_num
    · intro j _ le;rw [show w j = 0 from ite_eq_right (by omega)]
    intro j _ _ _ _ _
    unfold w
    split <;> split <;> norm_num
  have le := ok.bound
  rw [Finset.mul_sum,show (fun j => 2*w j) = fun j => if z-a < j then (1:ℝ) else 0 by
    funext j; unfold w; split <;> norm_num] at le
  rw [sum_boole] at le
  exact_mod_cast le

theorem Selection.threshold_cost (h : Selection P i D a b z) :
    (highRows D (threshold a b z)).card ≤ charge D a b z := by
  rcases le_total b (z-a) with le|le
  · rw [threshold,min_eq_left le,charge,high_count,high_count]
    omega
  rw [threshold,min_eq_right le]
  exact (LocalFlags.threshold_cost D a z).trans h.compare

end
end MultiplicationBudget.LocalFlags
