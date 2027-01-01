import RibbonBand

namespace KSRibbon
variable {R : Type} [Ring R] {a b c : R}

theorem preserve_left (h : Table a b c) : b * a = a * (1-b) := by
  rw [mul_sub,mul_one,eq_sub_iff_add_eq, add_comm]
  exact h.first

theorem act_left (h : Table a b c) : (b * b - b) * a = -(a * (c * a)) := by
  have hm : b * b - b = -(a * c) - c * a := by
    have ht := h.middle
    rw [sub_eq_iff_eq_add]
    calc
      _ = b*b+(b-b) := by simp
      _ = _ := by nth_rw 5 [← ht]; abel
  rw [hm,sub_mul,neg_mul,mul_assoc,mul_assoc,h.left,mul_zero,sub_zero]

theorem reverse (h : Table a b c) : Table c b a := by
  refine ⟨h.right, ?_, ?_, ?_, h.left⟩
  · rw [add_comm]; exact h.last
  · calc
      _ = a*c+b*b+c*a := by abel
      _ = b := h.middle
  · rw [add_comm]; exact h.first
end KSRibbon