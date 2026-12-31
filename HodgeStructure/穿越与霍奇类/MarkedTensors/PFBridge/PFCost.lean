import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Int.Basic

namespace PFBridge

/-- Four vertices with consecutive positive gaps a,b,c. -/
theorem nested_cost (a b c : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    a^2 + c^2 < (a+b)^2 + (b+c)^2 ∧
    (a+b)^2 + (b+c)^2 < (a+b+c)^2 + b^2 := by
  have u : (a+b)^2 + (b+c)^2 = a^2+c^2 + 2*b*(a+b+c) := by ring
  have v : (a+b+c)^2 + b^2 = (a+b)^2 + (b+c)^2 + 2*a*c := by ring
  constructor
  · rw [u]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.mul_pos (by decide) hb) (by omega))
  · rw [v]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.mul_pos (by decide) ha) hc)

/-- Crossing two equally labelled ordered lists strictly raises the total cost. -/
theorem ordered_cost (x y u v : ℤ) (hx : x<y) (hu : u<v) :
    (x-u)^2+(y-v)^2 < (x-v)^2+(y-u)^2 := by
  have e : (x-v)^2+(y-u)^2 = (x-u)^2+(y-v)^2 + 2*(y-x)*(v-u) := by ring
  rw [e]
  have h : (0:ℤ) < 2*(y-x)*(v-u) := Int.mul_pos (Int.mul_pos (by decide) (by omega)) (by omega)
  omega

end PFBridge
