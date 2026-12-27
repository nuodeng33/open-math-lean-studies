import FirstPoleTiedScaling

/-! The calculation in ReflectionTenthCorner31 only requires the nonsquare obstruction for a single ratio. This version keeps it local to that element. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 8000000

variable {K : Type} [Field K] [CharP K 31]
theorem axis (f g r : K) (hfg : f*g = -1)
    (hs : 12*f - 8 = 0) (hr : 12*g - r - 8 = 0) :
    f = 11 ∧ g = 14 ∧ r = 5 := by
  have h31 : (31 : K) = 0 := by simpa using CharP.cast_eq_zero K 31
  have hf : f = 11 := by linear_combination 13 * hs - (5*f - 3) * h31
  rw [hf] at hfg
  have hg : g = 14 := by linear_combination 17 * hfg - (6*g + 1) * h31
  rw [hg] at hr
  exact ⟨hf, hg, by linear_combination -hr + 5 * h31⟩

theorem residue_split (f g u s r : K) (hns : (2*f+8)^2≠6)
    (hfg : f*g = -1) (hs : f*u + 12*f - s - 8 = 0) (hr : u*g + 12*g - r - 8 = 0)
    (he : 3*f*u + 22*f*g + 2*f + 3*u*g + 2*u + 5*s + 2*g + 5*r + 9 = 0)
    (hz : s*r = 0) :
    u = 0 ∧ ((f = 11 ∧ g = 14 ∧ s = 0 ∧ r = 5) ∨
      (f = 14 ∧ g = 11 ∧ s = 5 ∧ r = 0)) := by
  have h31 : (31 : K) = 0 := by simpa using CharP.cast_eq_zero K 31
  have h : u * ((2*f + 8)^2 - 6) = 0 := by
    have hlin : 8*f*u + 8*u*g + 2*u = 0 := by
      linear_combination he - 22 * hfg + 5 * hs + 5 * hr - (2*f + 2*g - 3) * h31
    have hquad : u * (8*f^2 + 2*f - 8) = 0 := by
      linear_combination f * hlin - 8*u * hfg
    linear_combination 16 * hquad + u * (-4*f^2 + 6) * h31
  have hu := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hns)
  simp only [hu, mul_zero, zero_mul, zero_add] at hs hr
  refine ⟨hu, ?_⟩
  rcases mul_eq_zero.mp hz with hsz | hrz
  · rw [hsz, sub_zero] at hs
    obtain ⟨hf, hg, hr5⟩ := axis f g r hfg hs hr
    exact Or.inl ⟨hf, hg, hsz, hr5⟩
  · rw [hrz, sub_zero] at hr
    obtain ⟨hg, hf, hs5⟩ := axis g f s (by rw [mul_comm, hfg]) hr hs
    exact Or.inr ⟨hf, hg, hs5, hrz⟩


#print axioms axis
#print axioms residue_split
end
end MultiplicationBudget.BReflection.Balanced.Blowup
