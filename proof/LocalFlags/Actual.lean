module

public import LocalFlags.Pairs

@[expose] public section
namespace MultiplicationBudget.LocalFlags
open CutRanks Variations Specialization ProjectiveSections Submodule Polynomial
noncomputable section

open Finset IsLocalRing

variable {K : Type} [Field K] [CharZero K] {P : Route K} {D E : Finset ℕ}
  {i n m b : ℕ} {O B : ValuationSubring K} {v : ℕ → K[X]}

def possible (P : Route K) (i : ℕ) (D : Finset ℕ) (a b : D) :=
  ∃ E, D ⊆ E ∧ State P (i+1) E ∧ a.val+b.val ∈ E

lemma reverse_possible {a b : D} (h : possible P i D a b) : possible P i D b a := by
  obtain ⟨E,sub,next,mem⟩ := h
  exact ⟨E,sub,next,by rw [add_comm];exact mem⟩

lemma use_pair (valid : P.Valid b n) (hi : i < n) (rat : Rational O)
    (tab : Table O (P.V i) D v) (still : StableRows (P.freeze ⊤ i) D v)
    {x y : D} (p : Paired O (P.freeze ⊤ i) (coordinates D (P.f i))
      (coordinates D (P.g i)) x y) : possible P i D x y := by
  obtain ⟨L,e,h,k⟩ := p
  obtain ⟨A,sub,record,sum⟩ := operations valid hi (e.table tab still) still h k
  exact ⟨A,sub,⟨L,rat.preserve e,record⟩,sum⟩

lemma unique_insert (sub : D ⊆ E) (card : E.card = D.card+1) :
    ∃ z ∉ D, E = insert z D := by
  obtain ⟨z,hz,miss⟩ := exists_mem_notMem_of_card_lt_card (show D.card < E.card by omega)
  refine ⟨z,miss,(eq_of_subset_of_card_le (insert_subset hz sub) ?_).symm⟩
  rw [card_insert_of_notMem miss,card]

lemma record_insert (valid : P.Valid b n) (hi : i < n)
    (old : Record P i O D) (next : Record P (i+1) B E) (sub : D ⊆ E) :
    ∃ z ∉ D, E = insert z D := by
  apply unique_insert sub
  rw [old.card valid hi.le,next.card valid hi]

lemma use_reduced [CharZero (ResidueField B)] (valid : P.Valid b n) (hi : i < n)
    (rat : Rational O) (tab : Table O (P.V i) D v) (still : StableRows (P.freeze ⊤ i) D v)
    (e : Above O (P.freeze ⊤ i) B) {a b' x y : D}
    (f : Leading B (coordinates D (P.f i)) a)
    (g : Leading B (coordinates D (P.g i)) b')
    (p : Paired ⊤ (relative e) (reduction f) (reduction g) x y) :
    possible P i D x y :=
  use_pair valid hi rat tab still (paired_up e f g p)

end
end MultiplicationBudget.LocalFlags
