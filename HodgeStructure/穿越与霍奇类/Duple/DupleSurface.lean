import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp

namespace Duple

variable {F : Type*} [Field F]

theorem double_cover (r u x f : F) (b : r^5 = f) (c : u^5 = x*(x-1)) :
    (f*(2*x-1))^2 = f^2 + 4*(r^2*u)^5 := by
  rw [mul_pow (r^2) u, ←pow_mul,show 2*5 = 5*2 by decide,pow_mul,b,c]
  ring

theorem restore (r w y f : F) (b : r^5 = f) (z : f ≠ 0) (q : (2:F) ≠ 0)
    (h : y^2 = f^2+4*w^5) :
    let x := (y+f)/(2*f)
    let u := w/r^2
    u^5 = x*(x-1) ∧ r^2*u=w ∧ f*(2*x-1)=y := by
  have rb : r ≠ 0 := by
    intro k
    apply z
    rw [←b,k]
    simp
  dsimp only
  constructor
  · rw [div_pow,←pow_mul,show 2*5 = 5*2 by decide,pow_mul,b]
    field_simp
    linear_combination -h
  constructor <;> field_simp
  ring

theorem invariant (r u z : F) (q : z^5=1) :
    (z*r)^2*(z^3*u) = r^2*u := by
  calc
    _ = z^5*(r^2*u) := by ring
    _ = _ := by rw [q,one_mul]

theorem singular (y f w : F) (h : y^2 = f^2 + 4*w^5) :
    (y-f)*(y+f) = 4*w^5 := by
  rw [mul_comm,←sq_sub_sq,h]
  ring

end Duple
