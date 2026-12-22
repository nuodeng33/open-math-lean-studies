module

public import Specialization.Step

@[expose] public section
namespace MultiplicationBudget.Specialization
open Polynomial CutRanks Variations
noncomputable section

open Module Submodule Variations.Route

variable {K : Type} [Field K] [CharZero K] {O : ValuationSubring K}
  {D : Finset ℕ} {i n b : ℕ} {P : Route K}

def Reached (P : Route K) (i : ℕ) (D : Finset ℕ) := ∃ O, Record P i O D

lemma Reached.card (h : Reached P i D) (valid : P.Valid b n) (hi : i ≤ n) :
    D.card = i+2 := by
  obtain ⟨_,record⟩ := h
  exact record.card valid hi

/-- A pair of actual pivot choices can be extended at the current
specialized prefix. The second set is allowed to depend on the first.
The total number of exclusions costs at most the original gate loss. -/
theorem Reached.choose (old : Reached P i D) (valid : P.Valid b n) (hi : i < n) :
    ∃ F ⊆ D, F.Nonempty ∧ ∀ x ∈ F,
      ∃ G ⊆ D, G.Nonempty ∧ (D.card-F.card) + (D.card-G.card) ≤ P.loss ⊤ i ∧
        ∀ y ∈ G, ∃ E, D ⊆ E ∧ Reached P (i+1) E ∧ x+y ∈ E := by
  have size := old.card valid hi.le
  obtain ⟨O,v,h,stable⟩ := old
  have gate := valid.gate _ hi
  have nz : P.f i ≠ 0 := fun e => gate.fresh (by rw [product,e,zero_mul]; exact Submodule.zero_mem _)
  let S := P.freeze ⊤ i
  let F := options O S D (P.f i)
  have sub : F ⊆ D := options_sub
  have rank : finrank K (P.first ⊤ i) ≤ F.card := options_rank h (valid.first_le hi ⊤)
  refine ⟨F,sub,options_nonempty h gate.left nz S,?_⟩
  intro x hx
  obtain ⟨mem,B,ext,lead⟩ := options_mem.mp hx
  have newer := Above.table (show Above O S B from ext) h stable
  obtain ⟨G,gsub,ne,rank',lift⟩ := second_options valid hi newer stable lead
  refine ⟨G,gsub,ne,?_,?_⟩
  · have := valid.loss_eq hi ⊤
    have := Finset.card_le_card sub
    have := Finset.card_le_card gsub
    omega
  intro y hy
  obtain ⟨T,E,upper,record,sum⟩ := lift y hy
  exact ⟨E,upper,⟨T,record⟩,sum⟩

theorem Reached.next (old : Reached P i D) (valid : P.Valid b n) (hi : i < n) :
    ∃ E, D ⊆ E ∧ Reached P (i+1) E := by
  obtain ⟨_,_,⟨x,hx⟩,second⟩ := old.choose valid hi
  obtain ⟨_,_,⟨y,hy⟩,_,lift⟩ := second x hx
  obtain ⟨E,sub,reached,_⟩ := lift y hy
  exact ⟨E,sub,reached⟩

theorem Reached.extend {j : ℕ} (old : Reached P i D) (valid : P.Valid b n) (le : i ≤ j)
    (hj : j ≤ n) : ∃ E, D ⊆ E ∧ Reached P j E := by
  induction j,le using Nat.le_induction with
  | base => exact ⟨D,le_rfl,old⟩
  | succ j _ ih =>
    obtain ⟨E,sub,h⟩ := ih (by omega)
    obtain ⟨F,larger,record⟩ := h.next valid hj
    exact ⟨F,sub.trans larger,record⟩

end
end MultiplicationBudget.Specialization
