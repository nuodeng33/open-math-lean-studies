module

public import LogRank.RankRamsey

/-! A menu for the one entries covers the diagonal. Its largest
diagonal class gives an actual clique. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

variable {g : X → X → Bool} {d : ℕ}

omit [Nonempty X] in
theorem diagonal_clique (h : Covers g true (2^d)) (hd : ∀ x, g x x = true)
    (ht : 2^d*m ≤ Fintype.card X) : Clique g m := by
  classical
  obtain ⟨A,B,h⟩ := h
  let S (i : Fin (2^d)) := univ.filter (fun x => x ∈ A i ∧ x ∈ B i)
  have hcover : univ ⊆ univ.biUnion S := by
    intro x hx
    obtain ⟨i,hi⟩ := (h x x).mp (hd x)
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hx,hi⟩⟩
  have hn : Nonempty (Fin (2^d)) := ⟨⟨0,Nat.two_pow_pos _⟩⟩
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => (S i).card) univ_nonempty
  have he := (card_le_card hcover).trans (card_biUnion_le_card_mul _ _ (S i).card hi)
  rw [card_univ,card_univ,Fintype.card_fin] at he
  have hm : m ≤ (S i).card := Nat.le_of_mul_le_mul_left (ht.trans he) (Nat.two_pow_pos _)
  obtain ⟨l⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card ↥(S i) by simpa using hm)
  refine ⟨l.trans ⟨Subtype.val,Subtype.val_injective⟩,fun a c => ?_⟩
  exact (h _ _).mpr ⟨i,(mem_filter.mp (l a).property).2.1,(mem_filter.mp (l c).property).2.2⟩

def GraphTest : Prop :=
  ∃ A t : ℕ, ∀ R : ℕ, ∃ n : ℕ, 0 < n ∧ n ≤ A*height R^t ∧ GraphAt R n

theorem GraphTest.to_test (h : GraphTest) : Test := by
  obtain ⟨A,t,h⟩ := h
  refine ⟨A+1,t,fun R => ?_⟩
  obtain ⟨n,_,hn,he⟩ := h R
  have ht : 1 ≤ height R^t := one_le_pow₀ (height_pos _)
  exact ⟨n+1,by omega,by rw [Nat.add_mul]; omega,he.atSize⟩

end LogRank.Grid
