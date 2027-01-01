import MiddleReturnMultiplication

namespace MiddleReturn

variable {R : Type*} [Ring R]

theorem exchange {x y : R} (h : IsUnit (1 + x * y)) : IsUnit (1 + y * x) :=
  invertible_of_sides (switch_left h.unit.inv_val) (switch_right h.unit.val_inv)

theorem repair {x b : R} (hl : IsNilpotent (1 - b * x))
    (hr : IsNilpotent (1 - x * b)) : IsUnit x := by
  have h₁ := hl.isUnit_one_sub
  have h₂ := hr.isUnit_one_sub
  rw [sub_sub_cancel] at h₁ h₂
  apply invertible_of_sides (z := ↑h₁.unit⁻¹ * b) (w := b * ↑h₂.unit⁻¹)
  · rw [mul_assoc]
    exact h₁.unit.inv_val
  · rw [← mul_assoc]
    exact h₂.unit.val_inv

def cornerNil {T : Type*} [Ring T] (φ : R →+* T) (e : R) : Prop :=
  ∀ a : R, e * a = a → a * e = a → φ a = 0 → IsNilpotent a

def clip (e b : R) := 1 - e + e * b * e

theorem clip_one {e : R} (he : e * e = e) : clip e 1 = 1 := by
  rw [clip,mul_one,he,sub_add_cancel]

end MiddleReturn
