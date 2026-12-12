import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MF25.EighthRatio

variable {F : Type*} [Field F] {a b c d χ v s t : F}

/-- Clear the ratio v = c/d without dividing by b or c. -/
theorem ratio_eliminate (hd : d ≠ 0) (hc : c = v*d) :
    a = χ*v*b ↔ a*d = χ*b*c := by
  rw [hc, show χ*b*(v*d) = χ*v*b*d by ring]
  exact (mul_left_inj' hd).symm

/-- The two normalizations determine the two scales, and conversely. -/
theorem scale_formulas (hb : b ≠ 0) (hd : d ≠ 0) :
    s*d = 1 ∧ t*s*b = 1 ↔ s = 1/d ∧ t = d/b := by
  rw [← eq_div_iff hd]
  refine and_congr_right fun hs => ?_
  rw [hs, eq_div_iff hb]
  field_simp

theorem unique_scales (hb : b ≠ 0) (hd : d ≠ 0) :
    ∃! p : F × F, p.1*d = 1 ∧ p.2*p.1*b = 1 := by
  refine ⟨(1/d, d/b), (scale_formulas hb hd).mpr ⟨rfl, rfl⟩, ?_⟩
  intro p hp
  obtain ⟨hs, ht⟩ := (scale_formulas hb hd).mp hp
  exact Prod.ext hs ht

/-- For the normalized coefficients the cross-product equation is equivalent
to the scaled equation, even if a, c or χ vanishes. -/
theorem scaled_ratio (hb : b ≠ 0) (hd : d ≠ 0) (hs : s*d = 1) (ht : t*s*b = 1) :
    t*s*a = χ*(s*c) ↔ a*d = χ*b*c := by
  obtain ⟨rfl, rfl⟩ := (scale_formulas hb hd).mp ⟨hs, ht⟩
  field_simp

theorem recover_scales (hb : b ≠ 0) (hd : d ≠ 0) (h : a*d = χ*b*c) :
    ∃! p : F × F, p.1*d = 1 ∧ p.2*p.1*b = 1 ∧ p.2*p.1*a = χ*(p.1*c) := by
  obtain ⟨p, ⟨hs, ht⟩, hu⟩ := unique_scales hb hd
  exact ⟨p, ⟨hs, ht, (scaled_ratio hb hd hs ht).mpr h⟩,
    fun q hq => hu q ⟨hq.1, hq.2.1⟩⟩

/-- Partial fraction contributions for the weights j = 4, 6, 7. -/
theorem partial_fraction_sum :
    (3644 : ℚ)*3*5*6/(12*2) + 2487*2*4*5/(12*(-1)) + 1608*1*3*4/(12*2) = 6179 := by
  norm_num

theorem self_pair_sum :
    (444 : ℚ)*3*5*6/(12*2) + 240*2*4*5/(12*(-1)) + 140*1*3*4/(12*2) = 935 := by
  norm_num

theorem partial_fraction_sub_self_pair :
    ((3644 : ℚ)*3*5*6/(12*2) + 2487*2*4*5/(12*(-1)) + 1608*1*3*4/(12*2)) -
      (444*3*5*6/(12*2) + 240*2*4*5/(12*(-1)) + 140*1*3*4/(12*2)) = 5244 := by
  rw [partial_fraction_sum, self_pair_sum]
  norm_num

#print axioms ratio_eliminate
#print axioms scale_formulas
#print axioms unique_scales
#print axioms scaled_ratio
#print axioms recover_scales
#print axioms partial_fraction_sum
#print axioms self_pair_sum
#print axioms partial_fraction_sub_self_pair

end MF25.EighthRatio
