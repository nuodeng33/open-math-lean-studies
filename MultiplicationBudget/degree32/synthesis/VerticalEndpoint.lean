import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring


namespace MF25.VerticalEndpoint
variable {K : Type*} [Field K] [CharP K 2]

/-- The exact product obtained from the two next-order bottom equations. -/
theorem endpoint_product (W a y L : K) (ha : a ≠ 0) (hy : y ≠ 0) :
    (W/(a*y^2)+W/y)*(y+1/a)+L/a = W+W/(a^2*y^2)+L/a := by
  field_simp
  linear_combination (W * a * y) * (CharTwo.two_eq_zero (R := K))

theorem endpoint_square (W a y z : K) (hw : W ≠ 0) (ha : a ≠ 0) (hy : y ≠ 0)
    (low : z=W+W/(a^2*y^2)+(a*W+a*(z+W))/a) : a^2*y^2=1 := by
  have lin : (a*W+a*(z+W))/a = z := by
    apply (div_eq_iff ha).2
    linear_combination (a*W) * (CharTwo.two_eq_zero (R := K))
  rw [lin] at low
  have step : W/(a^2*y^2)=W := by
    linear_combination -low - W * (CharTwo.two_eq_zero (R := K))
  have mul := (div_eq_iff (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hy))).mp step
  exact mul_left_cancel₀ hw (by simpa using mul.symm)

theorem ramification_even (e p l H : ℤ) (he : e=2*p+l) (hs : 2*H=2*p+l) :
    Even e := ⟨H, by rw [he, ← hs]; ring⟩

#print axioms endpoint_product
#print axioms endpoint_square
#print axioms ramification_even
end MF25.VerticalEndpoint
