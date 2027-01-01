import FlipCountCoeff

namespace FlipCount

open Polynomial

noncomputable def d (j : ℕ) := (j.factorial : ℤ) * P.coeff j

theorem initial : d 0 = 1 ∧ d 1 = -103 := by
  simp [d,zero,one]

theorem recurrence (j : ℕ) :
    d (j+2) = -103 * d (j+1) - (145-j:ℤ)*(j+1) * d j := by
  unfold d
  rw [Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have he := congrArg (fun x : ℤ => (((j:ℤ)+1)*j.factorial)*x) (next_coeff j)
  linarith

end FlipCount
