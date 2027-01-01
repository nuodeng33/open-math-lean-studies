import MiddleReturnCorner

namespace MiddleReturn

variable {R T : Type*} [Ring R] [Ring T] {φ : R →+* T}

theorem clipped_error {e a : R} (he : e * e = e) (hn : cornerNil φ e)
    (ha : φ a = 1) : IsNilpotent (1 - clip e a) := by
  have h : 1 - clip e a = e - e * a * e := by rw [clip, ← sub_sub, sub_sub_cancel]
  rw [h]
  apply hn
  · rw [mul_sub, he, ← mul_assoc e (e * a), ← mul_assoc e e, he]
  · rw [sub_mul, he, mul_assoc (e * a), he]
  · rw [map_sub, map_mul, map_mul, ha, mul_one, ← map_mul, he, sub_self]

theorem reflect_corner {e w b : R} (he : e * e = e) (hn : cornerNil φ e)
    (hl : e * w = w) (hr : w * e = w)
    (hb : φ (b * (1 + w)) = 1) (hb' : φ ((1 + w) * b) = 1) :
    IsUnit (1 + w) := by
  apply repair (b := clip e b)
  · rw [clip_left hl hr]
    exact clipped_error he hn hb
  · rw [clip_right hl hr]
    exact clipped_error he hn hb'

end MiddleReturn
