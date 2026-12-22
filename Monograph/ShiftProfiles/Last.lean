module

public import ShiftProfiles.Exceptional

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

open Module Submodule

variable {A B C J E : Finset ℕ} {t i : ℕ}

lemma account (h : ∀ j ∈ A, j+2 ∈ J) (high : ∀ j ∈ A, i ≤ j) :
    A.card + (prior J (i+2)).card ≤ J.card := by
  have sub : A.image (fun j => j+2) ⊆ J \ prior J (i+2) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_sdiff.mpr ⟨h _ hj,fun bad =>
      (Nat.not_lt.mpr (Nat.add_le_add_right (high _ hj) 2)) (Finset.mem_filter.mp bad).2⟩
  have le := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (fun _ _ he => Nat.add_right_cancel he),
    Finset.card_sdiff_of_subset (show prior J (i+2) ⊆ J from Finset.filter_subset ..)] at le
  have aux : (prior J (i+2)).card ≤ J.card := Finset.card_filter_le ..
  omega

theorem last_row (sub : A ⊆ Finset.range t) (large : J.card + E.card < A.card) :
    ∃ i ∈ A, i ∈ pool J t ∧ i ∉ E ∧ (prior J (i+2)).card ≤ (prior A i).card := by
  let C := A \ E
  let G := C.filter fun j => j+2 ∉ J
  have many : J.card < C.card := by
    have := Finset.le_card_sdiff E A
    unfold C
    omega
  have nonempty : G.Nonempty := by
    by_contra empty
    have miss (j : ℕ) (hj : j ∈ C) : j+2 ∈ J := by
      by_contra hit
      exact empty ⟨j,Finset.mem_filter.mpr ⟨hj,hit⟩⟩
    have := account miss (fun _ _ => Nat.zero_le _)
    omega
  let i := G.max' nonempty
  obtain ⟨mem,hit⟩ := Finset.mem_filter.mp (G.max'_mem nonempty)
  obtain ⟨ha,he⟩ := Finset.mem_sdiff.mp mem
  refine ⟨i,ha,pool_mem.mpr ⟨Finset.mem_range.mp (sub ha),hit⟩,he,?_⟩
  let F := C.filter fun j => i < j
  have high (j : ℕ) (hj : j ∈ F) : j+2 ∈ J := by
    obtain ⟨hc,lt⟩ := Finset.mem_filter.mp hj
    by_contra gn
    exact lt.not_ge (Finset.le_max' G j (Finset.mem_filter.mpr ⟨hc,gn⟩))
  have paid := account (i := i) high (fun j hj => (Finset.mem_filter.mp hj).2.le)
  have bound : C ⊆ (prior A i ∪ F) ∪ {i} := by
    intro j hj
    have ha := (Finset.mem_sdiff.mp hj).1
    rcases lt_trichotomy j i with hi|hi|hi
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha,hi⟩))
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hi)
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj,hi⟩))
  have le := (Finset.card_le_card bound).trans (Finset.card_union_le ..)
  rw [Finset.card_singleton] at le
  have := Finset.card_union_le (prior A i) F
  omega

end
end MultiplicationBudget.ShiftProfiles
