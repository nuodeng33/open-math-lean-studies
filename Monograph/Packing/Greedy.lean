module

public import Packing.Concentration

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

variable {S D I L H A R : Finset ℕ} {s u B M : ℕ} {g : ℕ → Finset ℕ}

structure Blocks (S : Finset ℕ) (B s M u : ℕ) (g : ℕ → Finset ℕ) : Prop where
  sub : ∀ i < u, g i ⊆ S
  size : ∀ i < u, (g i).card = s
  start : ∀ i < u, ∀ z ∈ g i, 2^B*M < z
  apart : ∀ i j, i < j → j < u → ∀ z ∈ g i, ∀ w ∈ g j, 2^B*z < w

lemma Blocks.add (ne : A.Nonempty) (h : Blocks R B s (A.max' ne) u g)
    (ha : A ⊆ S) (size : A.card=s) (big : ∀ z ∈ A, 2^B*M < z)
    (hr : R ⊆ S) (later : ∀ z ∈ R, 2^B*M < z) :
    ∃ f, Blocks S B s M (u+1) f := by
  let f : ℕ → Finset ℕ := fun i => Nat.casesOn i A g
  refine ⟨f,?_,?_,?_,?_⟩
  · rintro (_|i) hi
    · exact ha
    exact (h.sub _ (by omega : i < u)).trans hr
  · rintro (_|i) hi
    · exact size
    exact h.size _ (by omega : i < u)
  · rintro (_|i) hi
    · exact big
    exact fun z hz => later _ (h.sub _ (by omega : i < u) hz)
  rintro (_|i) (_|j) lt le <;> try omega
  · intro z hz w hw
    exact (Nat.mul_le_mul_left (2^B) (Finset.le_max' A z hz)).trans_lt
      (h.start _ (by omega : j < u) _ hw)
  exact h.apart i j (by omega) (by omega)

def Shortage (S : Finset ℕ) (B s u : ℕ) := ∃ D I : Finset ℕ, D.card ≤ u ∧ I ⊆ S ∧
  Covered B D I ∧ S.card ≤ u*s + I.card

lemma Shortage.add (h : Shortage R B s u) (low : Covered B {M} L)
    (sub : L ⊆ S) (rest : R ⊆ S) (dis : Disjoint L R)
    (count : S.card=L.card+s+R.card) : Shortage S B s (u+1) := by
  obtain ⟨D,I,le,inc,covering,size⟩ := h
  refine ⟨insert M D,L ∪ I,?_,Finset.union_subset sub (inc.trans rest),?_,?_⟩
  · have := Finset.card_insert_le M D
    omega
  · intro z hz
    rcases Finset.mem_union.mp hz with a|b
    · obtain ⟨y,hy,hit⟩ := low z a
      rw [Finset.mem_singleton] at hy
      exact ⟨y,Finset.mem_insert.mpr (Or.inl hy),hit⟩
    obtain ⟨y,hy,hit⟩ := covering z b
    exact ⟨y,Finset.mem_insert_of_mem hy,hit⟩
  rw [Finset.card_union_of_disjoint (dis.mono_right inc),Nat.succ_mul]
  omega

end
end MultiplicationBudget.Packing
