module

public import Packing.Greedy

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

variable {S : Finset ℕ} {s u B M : ℕ}

theorem greedy (pos : 0 < s) (after : ∀ z ∈ S, M < z) (u B : ℕ) :
    (∃ f, Blocks S B s M u f) ∨ Shortage S B s u := by
  induction u generalizing S M with
  | zero =>
    exact Or.inl ⟨fun _ => ∅,by constructor <;> intros <;> omega⟩
  | succ u ih =>
    let L := S.filter fun z => z ≤ 2^B*M
    let H := S.filter fun z => ¬ z ≤ 2^B*M
    have sub : L ⊆ S := Finset.filter_subset ..
    have sup : H ⊆ S := Finset.filter_subset ..
    have low : Covered B {M} L := fun z hz =>
      ⟨M,Finset.mem_singleton_self _,after _ (sub hz),(Finset.mem_filter.mp hz).2⟩
    have later (z : ℕ) (hz : z ∈ H) : 2^B*M < z :=
      lt_of_not_ge (Finset.mem_filter.mp hz).2
    have count : L.card+H.card=S.card := Finset.card_filter_add_card_filter_not ..
    rcases Nat.lt_or_ge H.card s with few|many
    · right
      exact ⟨{M},L,by simp,sub,low,by rw [Nat.succ_mul]; omega⟩
    obtain ⟨A,R,part,before⟩ := take_block many
    have ne : A.Nonempty := Finset.card_pos.mp (part.size.symm ▸ pos)
    have next (z : ℕ) (hz : z ∈ R) : A.max' ne < z :=
      before _ (A.max'_mem ne) _ hz
    rcases ih next with ⟨g,h⟩|h
    · left
      exact h.add ne (part.left.trans sup) part.size (fun _ hx => later _ (part.left hx))
        (part.right.trans sup) (fun _ hx => later _ (part.right hx))
    right
    have dis : Disjoint L H := by
      rw [Finset.disjoint_left]
      exact fun _ hl hh => (Finset.mem_filter.mp hh).2 (Finset.mem_filter.mp hl).2
    exact h.add low sub (part.right.trans sup) (dis.mono_right part.right)
      (by have := part.rest;omega)

structure Groups (S : Finset ℕ) (B g s u : ℕ) (f : ℕ → Finset ℕ) : Prop where
  sub : ∀ i ≤ u, f i ⊆ S
  first : (f 0).card = g
  rest : ∀ i < u, (f (i+1)).card = s
  distinct : ∀ i j, i < j → j ≤ u → ∀ z ∈ f i, ∀ w ∈ f j, 2^B*z < w

theorem groups {g : ℕ} (pos : 0 < g) (slot : 0 < s) (size : g ≤ S.card)
    (room : ∀ I ⊆ S, ∀ D : Finset ℕ, D.card ≤ u → Covered B D I → g+u*s+I.card < S.card) :
    ∃ f, Groups S B g s u f := by
  obtain ⟨A,R,part,before⟩ := take_block size
  have ne : A.Nonempty := Finset.card_pos.mp (part.size.symm ▸ pos)
  rcases greedy (S := R) slot (fun z hz => before _ (A.max'_mem ne) z hz) u B with ⟨v,h⟩|bad
  · let f : ℕ → Finset ℕ := fun i => Nat.casesOn i A v
    refine ⟨f,?_,part.size,fun _ hi => h.size _ hi,?_⟩
    · rintro (_|i) hi
      · exact part.left
      exact (h.sub _ (by omega : i < u)).trans part.right
    rintro (_|i) (_|j) lt le <;> try omega
    · intro z hz w hw
      exact (Nat.mul_le_mul_left (2^B) (Finset.le_max' A z hz)).trans_lt
        (h.start _ (by omega : j < u) _ hw)
    exact h.apart i j (by omega) (by omega)
  obtain ⟨D,I,le,inc,covering,count⟩ := bad
  have := room I (inc.trans part.right) D le covering
  have := part.rest
  omega

end
end MultiplicationBudget.Packing
