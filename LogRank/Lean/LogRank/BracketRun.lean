module

public import LogRank.BracketWords

/-! Bound the number of ordered row tuples that leave too few
columns for one fixed response word inside a fixed initial set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bracket

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}
open Echo
variable {W W' : Submodule ℝ (Y → ℝ)} {S P : Finset Y} {v w : Y → ℝ}


variable [Fintype X] [Fintype Y] {A : Finset Y}

theorem single (hc : Stable f d a) (hr : (bitMatrix f).rank ≤ r)
    (hA : Fintype.card Y ≤ s*A.card) (w : Fin t → Bool) :
    (fails f A w (s*rate r^t)).card * (bitMatrix f).rank^a ≤
      bill r s t * Fintype.card X^t := by
  induction t generalizing A s with
  | zero =>
    have hh : fails f A w (s*rate r^0) = ∅ := by
      ext x
      simp [fails,fiber,not_lt.mpr hA]
    rw [hh, card_empty,zero_mul]
    exact Nat.zero_le _
  | succ t ih =>
    let C := short f r A (w 0)
    let E := fun i => (fails f (children (f i) (w 0) A) (Fin.tail w) (s*rate r^(t+1))).card
    let V := (bitMatrix f).rank^a
    have step (i : X) :
        E i*V ≤ (if i ∈ C then 1 else 0)*V*(Fintype.card X)^t +
          bill r (s*rate r) t*Fintype.card X^t := by
      by_cases hi : i ∈ C
      · rw [ite_eq_left hi,one_mul,mul_comm V]
        have hh : E i ≤ Fintype.card X^t := by
          simpa only [Fintype.card_fun,Fintype.card_fin] using
            (card_le_univ (fails f (children (f i) (w 0) A) (Fin.tail w) (s*rate r^(t+1))))
        exact (Nat.mul_le_mul_right V hh).trans (Nat.le_add_right _ _)
      rw [ite_eq_right hi,zero_mul,zero_mul,zero_add]
      have he : A.card ≤ rate r * (children (f i) (w 0) A).card :=
        le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
      have hm : Fintype.card Y ≤ s*rate r*(children (f i) (w 0) A).card := by
        rw [mul_assoc]
        exact hA.trans (Nat.mul_le_mul_left _ he)
      unfold E
      rw [pow_succ',← mul_assoc]
      exact ih hm _
    rw [expand,sum_mul]
    refine (sum_le_sum (s := univ) fun i _ => step i).trans ?_
    rw [sum_add_distrib,← sum_mul,← sum_mul,← card_filter,sum_const,card_univ,smul_eq_mul,
      filter_mem_eq_inter,univ_inter]
    have hh : C.card*V ≤ 2*s*Fintype.card X := sparse hc hr A hA _
    apply (Nat.add_le_add (Nat.mul_le_mul_right _ hh) le_rfl).trans
    refine le_trans ?_ (Nat.mul_le_mul_right _ (bill_next r s t))
    rw [pow_succ]
    exact le_of_eq (by ring)

end LogRank.Bracket
