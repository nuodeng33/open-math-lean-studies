module

public import LogRank.SpanListBasis

/-! A single basis works on all ordered sublists for a whole
family of rare exceptions. No uniform distribution on bases is needed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SpanList

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Greedy Echo
variable {X Y Z I E : Type} {f : X → Y → Bool} {a b d h k m n r s t u : ℕ}


variable [Fintype X] [Fintype Y] [Fintype I]

theorem simultaneously (hc : Stable f d a) (ha : 0 < a)
    (hr : 2 ≤ (bitMatrix f).rank) (ht : t ≤ (bitMatrix f).rank)
    (hi : Fintype.card I ≤ (bitMatrix f).rank^k)
    (P : I → (Fin t → X) → Prop)
    (hp : ∀ i, (univ.filter fun x => ¬P i x).card * (bitMatrix f).rank ^ (2*t+k+1) ≤
      Fintype.card X ^ t) :
    ∃ l : Fin (bitMatrix f).rank ↪ X, LinearIndependent ℝ ((bitMatrix f).row ∘ l) ∧
      ∀ e : Fin t ↪ Fin (bitMatrix f).rank, ∀ i, P i (l ∘ e) := by
  let _ := hc.left
  let r := (bitMatrix f).rank
  let B := fun i => univ.filter fun x => ¬P i x
  have hh : (univ.biUnion B).card * r^(2*t+k+1) ≤ r^k * Fintype.card X^t := by
    apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [sum_mul]
    apply (sum_le_sum fun i _ => hp i).trans
    rw [sum_const,card_univ,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hi
  have hb : (univ.biUnion B).card * r^(2*t) < Fintype.card X^t := by
    apply Nat.lt_of_mul_lt_mul_right (a := r^(k+1))
    rw [mul_assoc,← pow_add,← add_assoc,mul_comm (Fintype.card X^t)]
    exact hh.trans_lt (Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right (by unfold r;omega : 1 < r) (Nat.lt_succ_self _))
        (pow_pos Fintype.card_pos _))
  obtain ⟨l,hl,h⟩ := block hc ha hr ht _ hb
  refine ⟨l,full hl,fun e i => ?_⟩
  by_contra hn
  exact h e (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hn⟩⟩)

end LogRank.SpanList
