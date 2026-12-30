module

public import LogRank.LatchWords

/-! Condition on all but one position. A failure can occur in either
tail count or in a small set of head choices depending on the whole tail. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Latch

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid
variable {X Y Z I : Type} {f : X → Y → Bool} {a b d h k m n r s t u R : ℕ}
variable {A B : Finset Y} {U : Submodule ℝ (Y → ℝ)} {x : X} {g : Y → Bool}

variable [Fintype X]

theorem count (D : (Fin t → X) → Finset X) :
    (univ.filter fun p : Fin (t+1) → X => p 0 ∈ D (Fin.tail p)).card =
      ∑ p : Fin t → X, (D p).card := by
  let F (p : Fin (t+1) → X) : ℕ := if p 0 ∈ D (Fin.tail p) then 1 else 0
  have h := Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t+1) => X)) F
  rw [Fintype.sum_prod_type,sum_comm] at h
  simpa only [F,Fin.consEquiv_apply,Fin.cons_zero,Fin.tail_cons,← card_filter,
    filter_mem_eq_inter,univ_inter] using h.symm

theorem conditional (hr : 3 ≤ r) {D : (Fin t → X) → Finset X}
    {S T : Finset (Fin t → X)}
    (hs : S.card*r^(k+1) ≤ Fintype.card X^t)
    (ht : T.card*r^(k+1) ≤ Fintype.card X^t)
    (hd : ∀ p ∉ S, p ∉ T → r^(k+1)*(D p).card ≤ Fintype.card X) :
    (univ.filter fun p : Fin (t+1) → X => p 0 ∈ D (Fin.tail p)).card*r^k ≤
      Fintype.card X^(t+1) := by
  have h (p) : (D p).card*r^(k+1) ≤ Fintype.card X +
      (if p ∈ S ∪ T then 1 else 0)*r^(k+1)*Fintype.card X := by
    by_cases hi : p ∈ S ∪ T
    · rw [ite_eq_left hi,one_mul,mul_comm (r^(k+1))]
      exact (Nat.mul_le_mul_right _ (card_le_univ _)).trans (Nat.le_add_left ..)
    rw [ite_eq_right hi,zero_mul,zero_mul,add_zero,mul_comm]
    exact hd p (fun he => hi (mem_union_left _ he)) (fun he => hi (mem_union_right _ he))
  have hh := sum_le_sum (s:=univ) fun p _ => h p
  rw [← sum_mul,sum_add_distrib,← sum_mul,← sum_mul,← card_filter,
    filter_mem_eq_inter,univ_inter,sum_const,card_univ,Fintype.card_fun,
    Fintype.card_fin,smul_eq_mul] at hh
  have hx : (S ∪ T).card*r^(k+1) ≤ 2*Fintype.card X^t := by
    apply (Nat.mul_le_mul_right _ (card_union_le ..)).trans
    rw [add_mul,two_mul]
    exact Nat.add_le_add hs ht
  rw [count]
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < r)
  rw [mul_assoc,← pow_succ,pow_succ (Fintype.card X)]
  exact hh.trans (by nlinarith only [Nat.mul_le_mul_right (Fintype.card X) hx,
    Nat.mul_le_mul_left (Fintype.card X^t*Fintype.card X) hr])

end LogRank.Latch
