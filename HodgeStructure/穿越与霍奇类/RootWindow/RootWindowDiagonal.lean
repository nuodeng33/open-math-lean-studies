import RootWindowArea

namespace RootWindow

open Finset
open scoped Classical

theorem paired_sign (j i : ℕ) (h : i ≤ j) :
    (-1:ℤ)^(j-i) = (-1:ℤ)^j * (-1:ℤ)^i := by
  rw [← pow_add,show j+i = (j-i)+2*i by omega,pow_add,pow_mul]
  simp

theorem alternating_chern (N j : ℕ) :
    ∑ i ∈ range (j+1), (-1:ℤ)^(j-i) * (Nat.choose (N+1) i : ℤ) =
      (Nat.choose N j : ℤ) := by
  calc
    _ = (-1:ℤ)^j * ∑ i ∈ range (j+1), (-1:ℤ)^i * (Nat.choose (N+1) i : ℤ) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [paired_sign j i (Nat.le_of_lt_succ (mem_range.mp hi)),mul_assoc]
    _ = _ := by
      rw [area,← mul_assoc,← pow_add,← two_mul,pow_mul]
      simp

end RootWindow
