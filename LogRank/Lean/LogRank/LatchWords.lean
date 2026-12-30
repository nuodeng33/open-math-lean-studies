module

public import LogRank.LatchEscape

/-! Polynomial word frequencies inside any prescribed initial set.
The failure fraction is independent of the numbers of rows and columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Latch

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid
variable {X Y Z I : Type} {f : X → Y → Bool} {a b d h k m n r s t u R : ℕ}
variable {A B : Finset Y} {U : Submodule ℝ (Y → ℝ)} {x : X} {g : Y → Bool}

open LogRank.Bracket

def fee (u t : ℕ) := u+2*t

theorem cost (hr : 64 ≤ r) (ht : t ≤ r) :
    r^u*Bracket.rate r^t ≤ r^(fee u t) ∧ bill r (r^u) t ≤ r^(fee u t+2) := by
  have h : Bracket.rate r ≤ r^2 := by unfold Bracket.rate; nlinarith
  have hh : r^u*Bracket.rate r^t ≤ r^(fee u t) := by
    rw [fee,pow_add,pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
  refine ⟨hh,?_⟩
  rw [bill,mul_assoc 2 (r^u),mul_comm 2,mul_assoc,pow_add,sq]
  exact Nat.mul_le_mul hh (Nat.mul_le_mul (by omega) ht)

variable [Fintype X] [Fintype Y]

theorem tail (hc : Stable f d a) (hr : 64 ≤ (bitMatrix f).rank)
    (ht : t ≤ (bitMatrix f).rank) (ha : fee u t+2+k ≤ a)
    (hA : Fintype.card Y ≤ (bitMatrix f).rank^u*A.card) (b : Fin t → Bool) :
    (fails f A b ((bitMatrix f).rank^(fee u t))).card*(bitMatrix f).rank^k ≤
      Fintype.card X^t := by
  let r := (bitMatrix f).rank
  obtain ⟨hp,hq⟩ := cost (u:=u) hr ht
  have hi : fails f A b (r^(fee u t)) ⊆
      fails f A b (r^u*Bracket.rate r^t) := by
    intro p h
    exact mem_filter.mpr ⟨mem_univ _,(Nat.mul_le_mul_right _ hp).trans_lt (mem_filter.mp h).2⟩
  apply (Nat.mul_le_mul_right _ (card_le_card hi)).trans
  have hh := (single hc le_rfl hA b).trans (Nat.mul_le_mul_right _ hq)
  apply Nat.le_of_mul_le_mul_left _ (by unfold r;positivity : 0 < r^(fee u t+2))
  rw [mul_left_comm,← pow_add]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by unfold r;omega) ha)).trans hh

end LogRank.Latch
