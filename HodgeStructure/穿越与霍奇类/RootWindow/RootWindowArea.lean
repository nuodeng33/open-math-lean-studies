import RootWindowSharp

namespace RootWindow

open Finset
open scoped Classical

theorem area (N j : ℕ) :
    ∑ i ∈ range (j+1), (-1:ℤ)^i * (Nat.choose (N+1) i : ℤ) =
      (-1:ℤ)^j * (Nat.choose N j : ℤ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,ih,Nat.choose_succ_succ,pow_succ]
    push_cast
    ring

end RootWindow
