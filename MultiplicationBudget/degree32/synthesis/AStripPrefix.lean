import Mathlib.Tactic

namespace MF25.AStripPrefix

variable {K : Type*} [Field K] [CharZero K]

/-- Recover the affine coordinates of the normalized octic representative. -/
theorem recover (n m l X Y H p q a b : K) (hn : n ≠ 0) (hm : m ≠ 0)
    (ha : a = p-X) (hb : b = q-Y) :
    let E := l - Y*n - X*m
    let V := 2*n*m/E
    let A := X + E/(2*m)
    let B := Y + E/(2*n)
    let chi := H - A*q - B*p + 2*A*B
    E ≠ 0 → V ≠ 0 ∧ V*(A-X) = n ∧ V*(B-Y) = m ∧ V*(chi + b*A + a*B - H) = l := by
  intro E V A B chi he
  have hv : V ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hn) hm) he
  have hA : V*(A-X) = n := by
    unfold V A
    rw [add_sub_cancel_left]
    field_simp
  have hB : V*(B-Y) = m := by
    unfold V B
    rw [add_sub_cancel_left]
    field_simp
  refine ⟨hv, hA, hB, ?_⟩
  have hs : n*B + m*A = l := by
    unfold A B
    rw [mul_add, mul_add, mul_div_assoc', mul_div_assoc']
    have hn' : n*E/(2*n) = E/2 := by field_simp
    have hm' : m*E/(2*m) = E/2 := by field_simp
    rw [hn', hm']
    unfold E
    ring
  unfold chi
  rw [ha, hb]
  linear_combination B*hA + A*hB + hs

/-- Restore the four polynomial coefficients by a common scale. -/
theorem coefficients (n m l X Y H p q a b : K) (hn : n ≠ 0) (hm : m ≠ 0)
    (ha : a = p-X) (hb : b = q-Y) :
    let E := l - Y*n - X*m
    let A := X + E/(2*m)
    let B := Y + E/(2*n)
    let chi := H - A*q - B*p + 2*A*B
    let P8 := 2*n*m
    let P6 := X*P8 + n*E
    let P5 := Y*P8 + m*E
    let P3 := H*P8 - b*P6 - a*P5 + E*l
    E ≠ 0 → P6 = P8*A ∧ P5 = P8*B ∧ P3 = P8*chi := by
  intro E A B chi P8 P6 P5 P3 he
  let V := P8/E
  obtain ⟨_, hA, hB, hc⟩ : V ≠ 0 ∧ V*(A-X) = n ∧ V*(B-Y) = m ∧
      V*(chi+b*A+a*B-H) = l := recover n m l X Y H p q a b hn hm ha hb he
  have hv : V*E = P8 := div_mul_cancel₀ _ he
  have h6 : P6 = P8*A := by
    unfold P6
    linear_combination -E*hA + (A-X)*hv
  have h5 : P5 = P8*B := by
    unfold P5
    linear_combination -E*hB + (B-Y)*hv
  refine ⟨h6, h5, ?_⟩
  unfold P3
  rw [h6, h5]
  linear_combination -E*hc + (chi+b*A+a*B-H)*hv

end MF25.AStripPrefix
