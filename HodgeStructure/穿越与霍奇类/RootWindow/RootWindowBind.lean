import RootWindowDiagonal

namespace RootWindow

open Finset
open scoped Classical

theorem mass (N j : ℕ) (base : ℤ) :
    ∑ i ∈ range (j+1),
      ((-2:ℤ)^(j-i) * 2^i * (Nat.choose (N+1) i : ℤ) * base) =
      (2:ℤ)^j * (Nat.choose N j : ℤ) * base := by
  rw [← alternating_chern (N := N) (j := j),mul_sum,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [show (-2:ℤ) = (-1)*2 by ring, mul_pow, mul_assoc ((-1:ℤ)^(j-i)),
    ← pow_add, Nat.sub_add_cancel h]
  ring

end RootWindow
