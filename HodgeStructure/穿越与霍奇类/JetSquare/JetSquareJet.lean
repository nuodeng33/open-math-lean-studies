import JetSquareCost

namespace JetSquare

def staircase (v L : ℕ) : ℕ := ∑ i ∈ Finset.range L, min (i+1) v

theorem gain (v L : ℕ) :
    staircase v (L+1) = staircase v L + min (L+1) v :=
  Finset.sum_range_succ _ L

theorem triangle (v L : ℕ) (h : L ≤ v) :
    2*staircase v L = L*(L+1) := by
  induction L with
  | zero => simp [staircase]
  | succ n ih =>
    rw [gain,min_eq_left h,mul_add,ih (by omega)]
    ring

theorem count (v L : ℕ) (h : v ≤ L) :
    2*staircase v L + v^2 = 2*v*L+v := by
  induction L, h using Nat.le_induction with
  | base => rw [triangle v v le_rfl]; ring
  | succ n hn ih =>
    rw [gain,min_eq_right (by omega),mul_add]
    nlinarith

end JetSquare
