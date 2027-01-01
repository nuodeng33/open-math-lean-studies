import MiddleReturnParts

namespace MiddleReturn

variable {R : Type*} [Ring R]

theorem switch_left {x y z : R} (h : z * (1 + x * y) = 1) :
    (1 - y * z * x) * (1 + y * x) = 1 := by
  calc
    _ = 1 + y * x - y * (z * (1 + x * y)) * x := by noncomm_ring
    _ = 1 := by rw [h, mul_one, add_sub_cancel_right]

theorem switch_right {x y z : R} (h : (1 + x * y) * z = 1) :
    (1 + y * x) * (1 - y * z * x) = 1 := by
  calc
    _ = 1 + y * x - y * ((1 + x * y) * z) * x := by noncomm_ring
    _ = 1 := by rw [h, mul_one, add_sub_cancel_right]

theorem invertible_of_sides {x z w : R} (hl : z * x = 1) (hr : x * w = 1) :
    IsUnit x := by
  have h : z = w := by rw [← one_mul w, ← hl, mul_assoc, hr, mul_one]
  exact ⟨⟨x,z,h.symm ▸ hr,hl⟩,rfl⟩

end MiddleReturn
