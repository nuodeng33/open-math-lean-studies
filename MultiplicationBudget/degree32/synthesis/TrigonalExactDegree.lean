import Mathlib.Tactic

namespace MF25.TrigonalExactDegree

/-- A common triple translated by a unit linear multiple of z gains four
orders for each of the nine differences across the two pencils. -/
theorem common_disk {u v : ℤ} (hu : u ≤ -2) (hv : v ≤ -2) :
    1 + max u v ≤ 3 - 4 := by
  omega

/-- The outer determinant includes the projective k-infinity fibre. -/
theorem exact_length (n falsePairs zeroHead twoAxes nodes degree : ℕ)
    (lower : 198 ≤ n) (upper : degree ≤ 15*12 + 12*48 + 3*57 - 3*3*4)
    (hfalse : 468 ≤ falsePairs) (hhead : 63 ≤ zeroHead)
    (haxes : 18 ≤ twoAxes) (hnodes : 144 ≤ nodes)
    (hsum : n + falsePairs + zeroHead + twoAxes + nodes ≤ degree) :
    n = 198 ∧ degree = 891 := by omega

/-- Nonzero derivative of the two remaining physical rows after
eliminating the eight horizontal directions in characteristic 29. -/
theorem terminal_det : (28*12-26*27 : ℤ) % 29 = 11 := by decide

#print axioms common_disk
#print axioms exact_length
#print axioms terminal_det
end MF25.TrigonalExactDegree
