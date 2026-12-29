module

public import LogRank.RelayProjection

/-! A dense choice of positions and labels has few positions with a small label projection. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


theorem few [Fintype X] [Nonempty X] {A : Finset (Fin n → X)}
    (ha : Fintype.card (Fin n → X) ≤ 2^b * A.card)
    (hp : 1 < k) (he : 2*(k-1)^k ≤ k^k) : (small A k).card ≤ k*b := by
  have hs : 0 < A.card := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le ha)
  apply max_loss hp he
  apply Nat.le_of_mul_le_mul_right _ hs
  exact (price A k).trans ((Nat.mul_le_mul_left _ ha).trans_eq (mul_assoc _ _ _).symm)

theorem at_one [Fintype X] [Nonempty X] {A : Finset (Fin n → X)}
    (ha : Fintype.card (Fin n → X) ≤ 2^b * A.card) (hn : 64*b < n) :
    ∃ j, 63*Fintype.card X ≤ 64*(proj A j).card := by
  have hh := few ha (by decide : 1 < 64) (by norm_num)
  by_contra! h
  have hs : small A 64 = univ := eq_univ_of_forall fun j => mem_filter.mpr ⟨mem_univ _,h j⟩
  rw [hs,card_univ,Fintype.card_fin] at hh
  omega

variable [Fintype V]

def choices (R : Finset (Fin q × V)) (i : Fin q) :=
  univ.filter fun z => (i,z) ∈ R

def tight (R : Finset (Fin q × V)) :=
  univ.filter fun i => 16*(choices R i).card < 15*Fintype.card V

theorem choices_sum (R : Finset (Fin q × V)) :
    ∑ i, (choices R i).card = R.card := by
  simp only [choices,card_filter]
  rw [← Fintype.sum_prod_type (fun x : Fin q × V => if x ∈ R then (1:ℕ) else 0)]
  simp

theorem few_tight [Nonempty V] {R : Finset (Fin q × V)}
    (hr : 63*Fintype.card (Fin q × V) ≤ 64*R.card) : 4*(tight R).card ≤ q := by
  have hi (i) : 16*(choices R i).card +
      (if i ∈ tight R then Fintype.card V else 0) ≤ 16*Fintype.card V := by
    split_ifs with h
    · have ht := (mem_filter.mp h).2
      omega
    have ht := card_le_univ (choices R i)
    omega
  have hs := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [sum_add_distrib,← mul_sum,choices_sum,← sum_filter,
    show univ.filter (fun i => i ∈ tight R) = tight R by ext; simp,
    sum_const,smul_eq_mul,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
    mul_left_comm q 16] at hs
  rw [Fintype.card_prod,Fintype.card_fin] at hr
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := V))
  rw [mul_assoc]
  omega

end LogRank.Relay
