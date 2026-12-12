import Mathlib.Tactic

namespace MF25.AJoint211

theorem source_sign (t k Y s f j : ℝ) (hk : 0 < k)
    (ht : t ≠ 0) (hY : Y ≠ 0) (hs : s ≠ 0) :
    let D := -k^5/(t^79*Y^39)
    let M := t^344*Y^169/k^26
    let u := k*s/(t^14*Y^7)
    0 < (-58*f*j/t)/(D*M*u) ↔ 0 < f*j*s*Y := by
  intro D M u
  let C := 58*k^20/(t^252*Y^124*s^2)
  have hc : 0 < C := by
    unfold C
    positivity
  have he : (-58*f*j/t)/(D*M*u) = C*(f*j*s*Y) := by
    unfold D M u C
    field_simp
  rw [he, mul_pos_iff_of_pos_left hc]

theorem count_211 : (1716 - 1505 : ℕ) = 211 := by decide

theorem count_6119 : (211 * 29 : ℕ) = 6119 := by decide

theorem count_18766 : (2 * (1476 + 1788 + 6119) : ℕ) = 18766 := by decide

#print axioms source_sign
#print axioms count_211
#print axioms count_6119
#print axioms count_18766

end MF25.AJoint211
