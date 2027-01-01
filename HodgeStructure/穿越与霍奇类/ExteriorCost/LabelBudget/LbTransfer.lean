import LbCriterion

namespace LabelBudget
open Finset

theorem lower_sum {s : ℕ} (hs : 0<s) (r a : ℕ) :
    (a+1)*r ≤ price s r + s*tri a := by
  have h : ∀ i ∈ range s,
      (a+1)*#(labels s r i) ≤ weight (labels s r i) + tri a :=
    fun i _ => (local_bound _ _).1
  have z := sum_le_sum h
  rw [← mul_sum,load hs,sum_add_distrib,← attained hs,sum_const,card_range,
    nsmul_eq_mul] at z
  simpa only [Nat.cast_id] using z

theorem cheaper {t s : ℕ} (ht : 0<t) (h : t ≤ s) (r : ℕ) :
    price s r ≤ price t r := by
  have l := lower_sum ht r (r/s)
  have b := Nat.mul_le_mul_right (tri (r/s)) h
  have z := price_id s r
  omega

theorem inherit_cost {n s t r p q : ℕ} (ht : 0<t) (h : t ≤ s)
    (hl : q ≤ p) (hh : p+n*t ≤ q+n*s)
    (small : realizes n t r q) : realizes n s r p := by
  obtain ⟨a,l,u⟩ := necessary small
  have b := cheaper ht h r
  exact sufficient (ht.trans_le h) (a.trans (Nat.mul_le_mul_right _ h))
    (by omega) (by omega)

theorem one_slot (r n p : ℕ) :
    realizes n 1 r p ↔ tri r ≤ p ∧ tri r + p ≤ n := by
  rw [threshold (by omega),Nat.one_mul,Nat.mul_one,room]
  simp only [price,Nat.div_one,Nat.mod_one,Nat.one_mul,Nat.zero_mul,Nat.add_zero]
  omega

theorem rank21 (n p : ℕ) :
    realizes n 1 21 p ↔ 231 ≤ p ∧ 231 + p ≤ n := by
  have h := twice 21
  rw [one_slot]
  omega

theorem seven_hits (p : ℕ) :
    realizes 7 11 21 p ↔ 31 ≤ p ∧ p ≤ 46 := by
  rw [threshold (by omega)]
  have h : price 11 21 = 31 := by decide
  have c : capacity 7 = 2 := by decide
  omega

theorem seven_below {s p : ℕ} (hs : s ≤ 10) : ¬ realizes 7 s 21 p := by
  intro h
  have c : capacity 7 = 2 := by decide
  have l := (necessary h).1
  rw [c] at l
  omega

end LabelBudget
