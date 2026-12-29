module

public import LogRank.RelaySlots

/-! Move all sample columns by the same public index. A common endpoint law suffices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


theorem same_mass [Fintype I] [Fintype B] {T : I → B → B} (h : Switchboard.Common T)
    (S : Finset I) (u v : B) :
    S.card ≤ (univ.filter fun i => T i u ∈ S.image (fun j => T j v)).card := by
  let D := S.image (fun j => T j v)
  have he := Axis.common_avg h v u (fun z => if z ∈ D then 1 else 0)
  change S.card ≤ (univ.filter fun i => T i u ∈ D).card
  rw [card_filter,← he,← card_filter]
  exact card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ hi⟩)

theorem return_mass [Fintype I] [Nonempty I] [Fintype B] [Fintype X]
    {T : I → B → B} (h : Switchboard.Common T)
    {S : Finset I} (hs : Fintype.card I ≤ 2^b*S.card)
    (e : X → B) (v : B) :
    ∃ i, Fintype.card X ≤ 2^b * (univ.filter fun x => T i (e x) ∈
      S.image (fun j => T j v)).card := by
  let C := S.image (fun j => T j v)
  let Z i := univ.filter fun x => T i (e x) ∈ C
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => (Z i).card) univ_nonempty
  have ht : Fintype.card X*S.card ≤ ∑ i, (Z i).card := by
    have hm := sum_le_sum (s := univ) (fun x _ => same_mass h S (e x) v)
    rw [sum_const,card_univ,smul_eq_mul] at hm
    simp only [Z,card_filter,C] at hm ⊢
    rw [sum_comm]
    exact hm
  have hx := ht.trans (sum_le_card_nsmul univ _ _ hi)
  rw [card_univ,smul_eq_mul] at hx
  refine ⟨i,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := I))
  apply (Nat.mul_le_mul_left _ hs).trans
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ hx).trans_eq (by change _ = 2^b * (Z i).card * _;ring)

theorem joint [Fintype U] [Nonempty U] [Fintype V] [Nonempty V]
    {R : Finset (Fin q × V)} (hr : 63*Fintype.card (Fin q × V) ≤ 64*R.card)
    {Z : Finset (Fin q → U)} (hz : Fintype.card (Fin q → U) ≤ 2^b * Z.card)
    (hq : 64*b < q) :
    ∃ i, 15*Fintype.card U ≤ 16*(proj Z i).card ∧
         15*Fintype.card V ≤ 16*(choices R i).card := by
  have ht := few_tight hr
  have hs := few hz (by decide : 1 < 16) (by norm_num)
  have hk := card_union_le (small Z 16) (tight R)
  have hh : small Z 16 ∪ tight R ≠ univ := by
    intro e
    rw [e,card_univ,Fintype.card_fin] at hk
    omega
  obtain ⟨i,hi⟩ := not_forall.mp (fun h => hh (eq_univ_of_forall h))
  exact ⟨i,le_of_not_gt (fun h => hi (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))),
    le_of_not_gt (fun h => hi (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)))⟩

end LogRank.Relay
