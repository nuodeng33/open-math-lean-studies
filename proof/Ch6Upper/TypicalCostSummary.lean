module
public import Ch6Upper.TypicalExtra
public import Ch6Upper.CubicLineTails
public import Ch6Upper.Seven42Universal
public import Ch6Upper.Eight55Analytic
public import Ch6Upper.SevenFlagDegree44Actual
public import Spectra.Small

@[expose] public section

/-! Proposition 6.7, with the three open gap indicators left unevaluated. -/

namespace Ch6Upper.TypicalCost
open MultiplicationBudget AlgebraicBoundary

theorem extra_product_six : ExtraProduct 6 32 (by decide) :=
  extra_product_of_boundary (by decide)
    (show D 5 < 32 by rw [OneHole.D_five]; decide)
    CubicLine.interior_E_6_32_nonempty Spectra.thirty_two

theorem extra_product_seven : ExtraProduct 7 44 (by decide) :=
  extra_product_of_boundary (by decide)
    (show D 6 < 44 by rw [D_six]; decide)
    CubicLine.interior_E_7_44_nonempty Seven42.universal_eight_44

theorem extra_product_eight : ExtraProduct 8 56 (by decide) :=
  extra_product_of_boundary (by decide)
    (show D 7 < 56 by rw [MF25.SevenFlag.D_seven_eq44_actual]; decide)
    CubicLine.interior_E_8_56_nonempty Eight55.universal_nine_56

theorem published_extra_product (m : ℕ) (hl : 6 ≤ m) (hu : m ≤ 8) :
    ExtraProduct m (12 * m - 40) (by omega) := by
  have hm : m = 6 ∨ m = 7 ∨ m = 8 := by omega
  rcases hm with rfl | rfl | rfl
  · exact extra_product_six
  · exact extra_product_seven
  · exact extra_product_eight

#print axioms extra_product_six
#print axioms extra_product_seven
#print axioms extra_product_eight
#print axioms published_extra_product
end Ch6Upper.TypicalCost
