module

public import KhanBounds.Normalize

@[expose] public section
namespace MultiplicationBudget.KhanBounds
open Polynomial BudgetAsymptotics.Circuit ReverseBounds
noncomputable section

/-- Positive pivot rows strictly below the leading term. -/
def lower (D : Finset ℕ) (a : ℕ) := D.filter (fun j => 0 < j ∧ j < a)

/-- Rows above the requested output that cannot be canceled by an old pivot. -/
def forced (D : Finset ℕ) (a b z : ℕ) :=
  (lower D b).filter (fun j => z < a+j ∧ a+j ∉ D)

def free (D : Finset ℕ) (a b z : ℕ) :=
  (lower D b).filter (fun j => a+j ≤ z ∨ a+j ∈ D)

def rank (D : Finset ℕ) (a : ℕ) := (highRows D a).card

variable {D : Finset ℕ} {a b z n : ℕ}

lemma rank_le (ha : a ≤ b) : rank D b ≤ rank D a :=
  Finset.card_le_card fun _ hj => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hj).1,ha.trans_lt (Finset.mem_filter.mp hj).2⟩

lemma rank_lt (ha : a < b) (hb : b ∈ D) : rank D b < rank D a := by
  apply Finset.card_lt_card
  refine ⟨fun _ hj => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hj).1,ha.trans (Finset.mem_filter.mp hj).2⟩,?_⟩
  intro h
  exact (lt_irrefl b) (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hb,ha⟩))).2

lemma rank_zero (h : rank D a = 0) (hb : b ∈ D) : b ≤ a := by
  by_contra! ht
  exact (Nat.not_lt_of_le (Nat.zero_le _)) (h ▸ rank_lt ht hb)

lemma rank_split (D : Finset ℕ) (a : ℕ) :
    (firstRows D a).card + rank D a = D.card := first_high ..

lemma lower_card (hd : D.card = n+2) (hz : 0 ∈ D) (ha : a ∈ D) (hp : 0 < a) :
    (lower D a).card + rank D a = n := by
  have low : lower D a = ((firstRows D a).erase a).erase 0 := by
    ext d
    simp only [lower,firstRows,Finset.mem_filter,Finset.mem_erase]
    constructor
    · rintro ⟨h,_,_⟩; exact ⟨by omega,by omega,h,by omega⟩
    rintro ⟨_,_,h,_⟩; exact ⟨h,by omega⟩
  have hit : a ∈ firstRows D a := Finset.mem_filter.mpr ⟨ha,le_rfl⟩
  have hit₀ : 0 ∈ (firstRows D a).erase a :=
    Finset.mem_erase.mpr ⟨hp.ne,Finset.mem_filter.mpr ⟨hz,Nat.zero_le _⟩⟩
  have pos := Finset.card_pos.mpr ⟨_,hit₀⟩
  rw [low,Finset.card_erase_of_mem hit₀,Finset.card_erase_of_mem hit]
  rw [Finset.card_erase_of_mem hit] at pos
  have h := rank_split D a
  omega

lemma free_card (D : Finset ℕ) (a b z : ℕ) :
    (free D a b z).card + (forced D a b z).card = (lower D b).card := by
  simpa only [free,forced,not_or,not_le] using
    (Finset.card_filter_add_card_filter_not (s := lower D b) (fun j => a+j ≤ z ∨ a+j ∈ D))

lemma rank_insert (hz : z ∉ D) (a : ℕ) :
    rank (insert z D) a = rank D a + if a < z then 1 else 0 := by
  unfold rank highRows
  rw [Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (by simp [hz])]
  rw [Nat.add_zero]

end
end MultiplicationBudget.KhanBounds
