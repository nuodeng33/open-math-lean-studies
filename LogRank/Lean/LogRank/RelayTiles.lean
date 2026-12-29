module

public import LogRank.RelayOuter

/-! For each column and each position, one label selects many admissible row words on which the column is constant. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


abbrev Tag (b : ℕ) := Bool × Fin (2^b)

structure Tiles (M : A → B → Bool) (b : ℕ) where
  rows : Tag b → Set A
  columns : Tag b → Set B
  cover : ∀ x z, ∃ j, x ∈ rows j ∧ z ∈ columns j
  read : ∀ j, ∀ x ∈ rows j, ∀ z ∈ columns j, M x z = j.1

variable {M : A → B → Bool}

theorem tiles (hb : ∀ v, Covers M v (2^b)) : Nonempty (Tiles M b) := by
  unfold Covers at hb
  choose R S h using hb
  refine ⟨⟨fun j => R j.1 j.2,fun j => S j.1 j.2,?_,?_⟩⟩
  · intro x z
    obtain ⟨i,hi⟩ := (h (M x z) x z).mp rfl
    exact ⟨(M x z,i),hi⟩
  exact fun j x hx z hz => (h _ _ _).mpr ⟨j.2,hx,hz⟩

theorem tag_count (b : ℕ) : Fintype.card (Tag b) = 2^(b+1) := by
  simp [Tag,pow_succ']

theorem Tiles.pick [Fintype U] [Nonempty U] (D : Tiles M b) (l : U → A) (z : B) :
    ∃ j, z ∈ D.columns j ∧
      Fintype.card U ≤ 2^(b+1)*(univ.filter fun x => l x ∈ D.rows j).card := by
  choose a ha using fun x => D.cover (l x) z
  obtain ⟨j,hh⟩ := Periods.largest a
  rw [tag_count] at hh
  have he := card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hh))
  obtain ⟨x,hx⟩ := he
  refine ⟨j,?_,hh.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  · rw [← (mem_filter.mp hx).2]
    exact (ha x).2
  intro i hi
  rw [← (mem_filter.mp hi).2]
  exact mem_filter.mpr ⟨mem_univ _,(ha i).1⟩

end LogRank.Relay
