module

public import RankCompetition.NR01.TransferWedgeBlocks

/-! For a fixed pair of labels, the adjacent positions that
transmit only through these labels form a rectangle-free
bipartite graph. Count ordered neighbor pairs in each column. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Wedge

variable {n r : ℕ} {u : Fin n → Fin r → ℝ} {v : Fin r → Fin n → ℝ}

def meetings (u : Fin n → Fin r → ℝ) (v : Fin r → Fin n → ℝ)
    (T : Finset (Fin r)) (j : Fin n) :=
  univ.filter fun i => slots u v i j ⊆ T

def uses (u : Fin n → Fin r → ℝ) (v : Fin r → Fin n → ℝ) (T : Finset (Fin r)) :=
  ∑ j, (meetings u v T j).card

variable {T : Finset (Fin r)}

lemma meetings_sparse (hn : 3 ≤ n)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j) (ht : T.card ≤ 2) :
    (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun j => (meetings u v T j).offDiag) := by
  intro z _ w _ hzw
  apply disjoint_left.mpr
  rintro ⟨x,y⟩ hz hw
  obtain ⟨hxz,hyz,hxy⟩ := mem_offDiag.mp hz
  obtain ⟨hxw,hyw,_⟩ := mem_offDiag.mp hw
  apply ht.not_gt
  apply three_slots hn he hxy hzw
  intro i hi j hj
  rcases mem_insert.mp hi with h|h
  · subst i
    rcases mem_insert.mp hj with h|h
    · subst j
      exact (mem_filter.mp hxz).2
    rw [mem_singleton.mp h]
    exact (mem_filter.mp hxw).2
  rw [mem_singleton.mp h]
  rcases mem_insert.mp hj with h|h
  · subst j
    exact (mem_filter.mp hyz).2
  rw [mem_singleton.mp h]
  exact (mem_filter.mp hyw).2

lemma pair_budget (hn : 3 ≤ n) (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (ht : T.card ≤ 2) :
    (uses u v T)^2 ≤ n * (n*(n-1) + uses u v T) := by
  let X := meetings u v T
  let m := fun j => (X j).card
  have hsub : (univ.biUnion fun j => (X j).offDiag) ⊆
      (univ : Finset (Fin n)).offDiag := by
    intro p hp
    obtain ⟨j,_,h⟩ := mem_biUnion.mp hp
    exact mem_offDiag.mpr ⟨mem_univ _,mem_univ _,(mem_offDiag.mp h).2.2⟩
  have hu := card_le_card hsub
  rw [card_biUnion (meetings_sparse hn he ht),offDiag_card,card_univ,Fintype.card_fin,
    ← Nat.mul_sub_one] at hu
  have hd (j) : m j ^ 2 = (X j).offDiag.card + m j := by
    rw [offDiag_card,sq]
    exact (Nat.sub_add_cancel (Nat.le_mul_self _)).symm
  have hs : ∑ j, m j ^ 2 ≤ n*(n-1) + uses u v T := by
    simp only [hd,sum_add_distrib]
    exact Nat.add_le_add_right hu _
  have hh := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) (fun _ => 1) m
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hh
  exact hh.trans (Nat.mul_le_mul_left n hs)

end RankCompetition.NR01.Transfer.Wedge
