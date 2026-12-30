module

public import LogRank.BraidSize
public import LogRank.SpanListAvoid

/-! Count all binary words and all sets of a fixed catalogue before
choosing any row basis. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Braid

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Greedy Echo
variable {X Y Z I E : Type} {f : X → Y → Bool} {a b d h k m n r s t u : ℕ}
variable {W : Submodule ℝ (Y → ℝ)} {v w : Y → ℝ} {A B : Finset Y}

open LogRank.Bracket

variable [Fintype X] [Fintype Y]

def Works (f : X → Y → Bool) (D : Finset (Finset Y)) (l : Fin t → X) :=
  ∀ A ∈ D, ∀ w : Fin t → Bool,
    Fintype.card Y ≤ scale (bitMatrix f).rank*Bracket.rate (bitMatrix f).rank^t*
      (fiber f A l w).card

theorem all_words (hc : Stable f d a) (hr : 64 ≤ (bitMatrix f).rank)
    (ht : t ≤ (bitMatrix f).rank) {D : Finset (Finset Y)}
    (hD : D.card ≤ (bitMatrix f).rank^(40*k))
    (hs : ∀ A ∈ D, Fintype.card Y ≤ scale (bitMatrix f).rank*A.card)
    (ha : 40*k+3*t+5+m ≤ a) :
    (univ.filter fun l : Fin t → X => ¬Works f D l).card*(bitMatrix f).rank^m ≤
      Fintype.card X^t := by
  let r := (bitMatrix f).rank
  let P := D ×ˢ (univ : Finset (Fin t → Bool))
  let F (z : Finset Y × (Fin t → Bool)) := fails f z.1 z.2 (scale r*Bracket.rate r^t)
  have hi : (univ.filter fun l : Fin t → X => ¬Works f D l) ⊆ P.biUnion F := by
    intro l hl
    have hn := (mem_filter.mp hl).2
    unfold Works at hn
    push Not at hn
    obtain ⟨A,hA,w,hw⟩ := hn
    exact mem_biUnion.mpr ⟨(A,w),mem_product.mpr ⟨hA,mem_univ _⟩,
      mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  have hp : P.card ≤ r^(40*k+t) := by
    rw [card_product,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,pow_add]
    exact Nat.mul_le_mul hD (Nat.pow_le_pow_left (by unfold r;omega) _)
  have hh : (P.biUnion F).card*r^a ≤ r^(40*k+3*t+5)*Fintype.card X^t := by
    apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [sum_mul]
    refine (sum_le_sum fun z hz => single hc le_rfl (hs z.1 (mem_product.mp hz).1) z.2).trans ?_
    rw [sum_const,smul_eq_mul,← mul_assoc,show 40*k+3*t+5 = 40*k+t+(5+2*t) by omega,
      pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hp (bill_le hr ht))
  apply (Nat.mul_le_mul_right _ (card_le_card hi)).trans
  apply Nat.le_of_mul_le_mul_left _ (by unfold r; positivity : 0 < r^(40*k+3*t+5))
  rw [mul_left_comm,← pow_add]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by unfold r;omega) ha)).trans hh

end LogRank.Braid
