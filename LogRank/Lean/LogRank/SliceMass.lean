module

public import LogRank.SliceWeight

/-! An elementary tangent inequality on integers converts a large mean number of exclusions to a lower bound on the exponential moment. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slice

open Finset Matrix Module Switchboard Axis Fibre LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}

variable {H : B → Fin s → Finset (Fin q)} {T : I → B → B}
  {S : Finset I} {e : Query s q Y → B} {t : B → B}

theorem tangent (b n : ℕ) : 2^b * (1+n) ≤ 2^n + 2^b*b := by
  by_cases h : n < b
  · exact (Nat.mul_le_mul_left _ (by omega : 1+n ≤ b)).trans (Nat.le_add_left _ _)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [pow_add,← mul_add]
  exact Nat.mul_le_mul_left _ (by have := Nat.lt_two_pow_self (n := m); omega)

theorem moment_lower [Fintype Y] {N : Y → ℕ}
    (h : s*Fintype.card Y ≤ 8*∑ y, N y) :
    2^(2*s)*Fintype.card Y ≤ ∑ y, 2^(16*N y) := by
  have ht := sum_le_sum (s := univ) (fun y _ => tangent (2*s) (16*N y))
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_univ,mul_one,
    sum_add_distrib,sum_const,smul_eq_mul,card_univ] at ht
  have hh : (2*s)*Fintype.card Y ≤ 16*∑ y, N y := by
    rw [mul_assoc]
    omega
  have hn := Nat.mul_le_mul_left (2^(2*s)) (Nat.add_le_add_left hh (Fintype.card Y))
  rw [mul_add,← mul_assoc _ (2*s),mul_comm (2^(2*s)*(2*s)) (Fintype.card Y)] at hn
  exact Nat.le_of_add_le_add_right (hn.trans ht)

variable [Fintype Y]

def clients (H : B → Fin s → Finset (Fin q)) (e : Query s q Y → B)
    (t : B → B) (w : Choice s q) (j : Fin s) :=
  univ.filter fun y => w j ∉ H (t (e (w,y))) j

def Poor (H : B → Fin s → Finset (Fin q)) (e : Query s q Y → B) (t : B → B) :=
  ∀ w j, 8*(clients H e t w j).card < 7*Fintype.card Y

theorem heavy (hp : Poor H e t) (w : Choice s q) :
    2^(2*s) * Fintype.card Y ≤ ∑ y, weight H w (t (e (w,y))) := by
  apply moment_lower
  unfold lostCount
  rw [sum_comm,mul_sum]
  have h (j : Fin s) : Fintype.card Y ≤
      8*∑ y, chargeAt (H (t (e (w,y))) j) (w j) := by
    unfold chargeAt
    rw [← card_filter]
    have ht := card_filter_add_card_filter_not (s := univ)
      (fun y => w j ∈ H (t (e (w,y))) j)
    rw [card_univ] at ht
    have hi := hp w j
    unfold clients at hi
    omega
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
    sum_le_sum (s := univ) (fun j _ => h j)

end LogRank.Slice
