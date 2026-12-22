module

public import ShiftProfiles.Branch

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

namespace Slots

variable {s f : ℕ → ℕ} {a t i j y z : ℕ}

/-- Slots are numbered from zero. The first a gates are skipped. -/
def above (s : ℕ → ℕ) (a t y : ℕ) : Finset ℕ :=
  (Finset.range t).filter fun i => a ≤ i ∧ y ≤ s i

def count (s : ℕ → ℕ) (a t y : ℕ) := (above s a t y).card

def load (s : ℕ → ℕ) (a t j : ℕ) :=
  ((Finset.range t).filter fun i => a ≤ i ∧ s i = j).card

lemma mem : i ∈ above s a t y ↔ i < t ∧ a ≤ i ∧ y ≤ s i := by simp [above]

lemma inside (s : ℕ → ℕ) (a t y : ℕ) : above s a t y ⊆ Finset.range t :=
  Finset.filter_subset ..

lemma prior_count (hi : i ≤ t) (s : ℕ → ℕ) (a y : ℕ) :
    (prior (above s a t y) i).card = count s a i y := by
  unfold count
  congr 1
  ext j
  simp only [prior,Finset.mem_filter,mem]
  omega

lemma anti (s : ℕ → ℕ) (a t : ℕ) : Antitone (count s a t) := by
  intro y z le
  apply Finset.card_le_card
  intro i hi
  rw [mem] at hi ⊢
  exact ⟨hi.1,hi.2.1,le.trans hi.2.2⟩

lemma count_zero (s : ℕ → ℕ) (a t : ℕ) : count s a t 0 = t-a := by
  have eq : above s a t 0 = Finset.Ico a t := by
    ext i
    rw [mem,Finset.mem_Ico]
    omega
  rw [count,eq,Nat.card_Ico]

lemma step (s : ℕ → ℕ) (a t j : ℕ) :
    count s a t (j+1) + load s a t j = count s a t j := by
  let A := above s a t j
  have first : A.filter (fun i => j+1 ≤ s i) = above s a t (j+1) := by
    ext i
    simp only [A,Finset.mem_filter,mem]
    omega
  have second : A.filter (fun i => ¬j+1 ≤ s i) =
      (Finset.range t).filter fun i => a ≤ i ∧ s i = j := by
    ext i
    simp only [A,Finset.mem_filter,mem,Finset.mem_range]
    omega
  have eq := Finset.card_filter_add_card_filter_not (s := A) (fun i => j+1 ≤ s i)
  rw [first,second] at eq
  exact eq

lemma agree (h : ∀ i, i < t → s i = f i) (a j : ℕ) : load s a t j = load f a t j := by
  unfold load
  congr 1
  apply Finset.filter_congr
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

lemma next (s : ℕ → ℕ) (a t j : ℕ) :
    load s a (t+1) j = load s a t j + if a ≤ t ∧ s t = j then 1 else 0 := by
  rw [load,load,add_last,Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (fun hit =>
      (Nat.lt_irrefl t) (Finset.mem_range.mp (Finset.mem_filter.mp hit).1))]
  simp

end Slots

end
end MultiplicationBudget.ShiftProfiles
