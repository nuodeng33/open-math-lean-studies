import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

namespace TateRack
open Nat

def starts (q k : ℕ) := q.choose 2 * (q-2).choose k
def finishes (q i k : ℕ) := q.choose (k+i)

theorem first_two {q k : ℕ} (h : k+2 ≤ q) :
    2 * starts q k * k.factorial * (q-2-k).factorial = q.factorial := by
  unfold starts
  have hc := choose_mul_factorial_mul_factorial (show k ≤ q-2 by omega)
  have hd := choose_mul_factorial_mul_factorial (show 2 ≤ q by omega)
  rw [factorial_two] at hd
  calc
    _ = q.choose 2 * 2 * ((q-2).choose k * k.factorial * (q-2-k).factorial) := by ring
    _ = _ := by rw [hc, hd]

theorem standard_form {q i k : ℕ} (hi : 2 ≤ i) (h : k+i ≤ q) :
    2 * starts q k * (q-2-k).descFactorial (i-2) =
      finishes q i k * (k+i).descFactorial i := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (factorial_pos k) (factorial_pos (q-(k+i))))
  have hr := factorial_mul_descFactorial (show i-2 ≤ q-2-k by omega)
  rw [show q-2-k-(i-2) = q-(k+i) by omega] at hr
  have hs := factorial_mul_descFactorial (show i ≤ k+i by omega)
  rw [Nat.add_sub_cancel] at hs
  calc
    _ = 2 * starts q k * k.factorial *
          ((q-(k+i)).factorial * (q-2-k).descFactorial (i-2)) := by ring
    _ = q.factorial := by rw [hr, first_two (by omega : k+2 ≤ q)]
    _ = finishes q i k * (k.factorial * (k+i).descFactorial i) *
          (q-(k+i)).factorial := by
        rw [hs]
        exact (choose_mul_factorial_mul_factorial h).symm
    _ = _ := by ring

end TateRack
