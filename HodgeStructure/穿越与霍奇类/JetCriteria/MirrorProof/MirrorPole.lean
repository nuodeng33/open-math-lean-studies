import MirrorDiff
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Mirror

theorem orders (n x y a b : ℕ) (ha : a = 0 ∨ a = x) (hb : b = 0 ∨ b = y)
    (aux : (a = 0 ↔ b = 0) ∨ x = y)
    (eq : (n+2)*x + b = (n+2)*y + a) :
    x = y ∧ a = b := by
  have ex : x = y := by
    rcases aux with aux|aux
    · by_cases h : a = 0
      · rw [h, aux.mp h, add_zero, add_zero] at eq
        exact Nat.eq_of_mul_eq_mul_left (by omega) eq
      have h' : b ≠ 0 := fun e => h (aux.mpr e)
      rw [ha.resolve_left h,hb.resolve_left h', Nat.add_mul, Nat.add_mul] at eq
      apply Nat.eq_of_mul_eq_mul_left (show 0 < n+1 by omega)
      rw [Nat.add_mul,Nat.add_mul]
      omega
    · exact aux
  refine ⟨ex, ?_⟩
  rw [ex] at eq
  exact (Nat.add_left_cancel eq).symm

variable {K I : Type*} [Field K] [CharZero K]
theorem cross (a b c e d : ℕ) (ha : a ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (eq : ((b:K) / a)^d = ((e:K) / c)^d) : b*c = e*a := by
  rw [div_pow,div_pow,div_eq_div_iff (pow_ne_zero d (Nat.cast_ne_zero.mpr ha))
    (pow_ne_zero d (Nat.cast_ne_zero.mpr hc)),← mul_pow,← mul_pow] at eq
  apply (Nat.pow_left_inj hd).mp
  apply Nat.cast_injective (R:=K)
  exact (by push_cast; exact eq)

theorem common (P : Finset I) (x y : I → ℕ) (d : ℕ) (hd : d ≠ 0)
    (hx : ∀ i ∈ P, x i ≠ 0) (pos : ∑ i ∈ P, x i ≠ 0)
    (sum : ∑ i ∈ P, x i = ∑ i ∈ P, y i)
    (c : K) (eq : ∀ i ∈ P, c = ((y i:K) / x i)^d) :
    ∀ i ∈ P, x i = y i := by
  intro i hi
  apply mul_right_cancel₀ pos
  calc
    x i * ∑ j ∈ P, x j = x i * ∑ j ∈ P, y j := by rw [sum]
    _ = y i * ∑ j ∈ P, x j := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [mul_comm (x i)]
      exact cross (x j) (y j) (x i) (y i) d (hx j hj) (hx i hi) hd
        ((eq j hj).symm.trans (eq i hi))

end Mirror
