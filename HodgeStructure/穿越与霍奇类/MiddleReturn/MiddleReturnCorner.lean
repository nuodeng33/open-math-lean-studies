import MiddleReturnSwap

namespace MiddleReturn

variable {R : Type*} [Ring R]

theorem clip_left {e u : R} (he : e * u = u) (he' : u * e = u) (b : R) :
    clip e b * (1 + u) = clip e (b * (1 + u)) := by
  rw [clip, clip, mul_add, mul_one, add_mul, sub_mul, one_mul, he, sub_self, zero_add,
    mul_assoc (e * b) e, he, mul_add b, mul_one, mul_add e, add_mul, mul_assoc e (b * u), mul_assoc b, he', mul_assoc e b u, add_assoc]

theorem clip_right {e u : R} (he : e * u = u) (he' : u * e = u) (b : R) :
    (1 + u) * clip e b = clip e ((1 + u) * b) := by
  rw [clip, clip, add_mul, one_mul, mul_add, mul_sub, mul_one, he', sub_self, zero_add,
    ← mul_assoc u, ← mul_assoc u, he', add_mul (1 : R) u, one_mul, mul_add e, add_mul,
    ← mul_assoc e u, he]
  exact add_assoc _ _ _

end MiddleReturn
