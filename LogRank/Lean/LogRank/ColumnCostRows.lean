module

public import LogRank.ColumnCostRank

/-! A fraction of all certified cells is sufficient. Rows with too few certificates are discarded only after counting all cells. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ColumnCost

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth StatePick
variable {ε : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

variable {G : X → Finset Y}

theorem rows_of_density [Nonempty Y]
    (h : Fintype.card X*Fintype.card Y ≤ 2^q*∑ x, (G x).card) :
    ∃ S : Finset X, Fintype.card X ≤ 2^(q+1)*S.card ∧
    ∀ x ∈ S, Fintype.card Y ≤ 2^(q+1)*(G x).card := by
  let S := univ.filter (fun x => Fintype.card Y ≤ 2^(q+1)*(G x).card)
  refine ⟨S,?_,fun x hx => (mem_filter.mp hx).2⟩
  have he : 2^(q+1)*∑ x, (G x).card ≤
      2^(q+1)*(S.card*Fintype.card Y) + Fintype.card X*Fintype.card Y := by
    rw [← sum_add_sum_compl S (fun x => (G x).card),mul_add]
    apply Nat.add_le_add
    · apply Nat.mul_le_mul_left
      simpa using sum_le_sum (s := S) (fun x _ => card_le_univ (G x))
    rw [Finset.mul_sum]
    have hh : ∑ x ∈ Sᶜ, 2^(q+1)*(G x).card ≤ ∑ _x ∈ Sᶜ, Fintype.card Y := by
      apply sum_le_sum
      intro x hx
      exact le_of_not_ge (fun h₀ => (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _,h₀⟩))
    simpa using hh.trans (sum_le_sum_of_subset (subset_univ _))
  rw [pow_succ',mul_assoc,← mul_assoc (2*2^q) S.card] at he
  rw [pow_succ']
  apply le_of_mul_le_mul_right _ (Fintype.card_pos (α := Y))
  omega

end LogRank.ColumnCost
