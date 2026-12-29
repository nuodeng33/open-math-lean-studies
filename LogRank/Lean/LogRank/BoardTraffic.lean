module

public import LogRank.BoardChoice

/-! Counting over the private words permits a nonuniform endpoint distribution and an exceptional collection of maps. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Switchboard

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s a b c d h k n r : ℕ}


variable [Fintype B] {S : Finset I} {M : B → ℕ} {E : I → Word s → B}

def Dominated (S : Finset I) (E : I → Word s → B) :=
  ∃ M : B → ℕ, 2*(∑ z, M z) ≤ 2^s * S.card ∧
    ∀ w z, (S.filter fun i => E i w = z).card ≤ M z

def Fail (E : I → Word s → B) (bad : B → Word s → Prop) (i : I) :=
  ∀ w, bad (E i w) w

theorem word_loss (bad : B → Word s → Prop)
    (hm : ∀ w z, (S.filter fun i => E i w = z).card ≤ M z)
    (w : Word s) :
    (S.filter (Fail E bad)).card ≤ ∑ z, if bad z w then M z else 0 := by
  rw [card_eq_sum_card_fiberwise (f := fun i => E i w) (fun _ _ => mem_univ _)]
  apply sum_le_sum
  intro z _
  split_ifs with h
  · apply le_trans _ (hm w z)
    exact card_le_card (fun i hi =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩)
  rw [nonpos_iff_eq_zero,card_eq_zero,eq_empty_iff_forall_notMem]
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  exact h (he ▸ (mem_filter.mp hi).2 w)

theorem incidence (hm : ∀ w z, (S.filter fun i => E i w = z).card ≤ M z)
    (bad : B → Word s → Prop) (hb : ∀ z, (univ.filter (bad z)).card ≤ 2^s) :
    2^s * (S.filter (Fail E bad)).card ≤ ∑ z, M z := by
  have he := sum_le_sum (s := univ) (fun w _ => word_loss bad hm w)
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_fin,sum_comm] at he
  have hg : 4^s * (S.filter (Fail E bad)).card ≤ 2^s * ∑ z, M z := by
    apply he.trans
    rw [mul_sum]
    apply sum_le_sum
    intro z _
    rw [← sum_filter,sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hb z)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos s)
  rw [← mul_assoc,← mul_pow]
  exact hg

theorem half (hd : Dominated S E) (bad : B → Word s → Prop)
    (hb : ∀ z, (univ.filter (bad z)).card ≤ 2^s) :
    S.card ≤ 2*(S.filter fun i => ¬ Fail E bad i).card := by
  obtain ⟨M,hM,hm⟩ := hd
  have hg := incidence hm bad hb
  have hx : 2*(S.filter (Fail E bad)).card ≤ S.card := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos s)
    rw [mul_left_comm (2^s) 2]
    apply (Nat.mul_le_mul_left _ hg).trans
    exact hM
  have hy := card_filter_add_card_filter_not (s := S) (Fail E bad)
  omega

end LogRank.Switchboard
