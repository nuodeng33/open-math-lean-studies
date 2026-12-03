import Mathlib.Tactic
namespace MF25.TiltedFiniteTail

theorem cone_has_no_real_point (z : ℝ) : 0 < 27*z^2-48*z+128 := by
  nlinarith [sq_nonneg (9*z-8)]

/-- The known endpoint and ordinary finite contributions before the three
even-residue cases (zero n, tilted denominator, and the double-gap cone). -/
theorem remaining_even (a b c : ℕ) (ha : Even a) (hb : Even b) (hc : Even c) :
    Even (278+318+36+8*2+2+a+b+c) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  obtain ⟨k,hk⟩ := hc
  exact ⟨325+i+j+k,by omega⟩

#print axioms cone_has_no_real_point
#print axioms remaining_even
end MF25.TiltedFiniteTail
