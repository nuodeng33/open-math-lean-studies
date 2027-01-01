import FlipCountNonzero

namespace FlipCount

theorem d_ne_zero {j : ℕ} (hj : j ≤ 145) : d j ≠ 0 := by
  have h := pass (j := 0) (a := 1) (b := 46) (by decide) (by decide)
    (by simpa using start.1) (by simpa using start.2) actual j (by omega)
  simpa using h

theorem all_coeff {j : ℕ} (hj : j ≤ 145) :
    P.coeff j ≠ 0 := by
  intro h
  exact d_ne_zero hj (by simp [d,h])

open Polynomial in
theorem flip_count (j : ℕ) (hj : j ≤ 145) :
    (((1+X)^21 * (1-X)^124 : ℤ[X]).coeff j) ≠ 0 :=
  all_coeff hj

end FlipCount
