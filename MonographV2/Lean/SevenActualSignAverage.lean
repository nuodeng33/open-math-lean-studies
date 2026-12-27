import SevenTTotalActual
import SevenTKBadIntegral
open MeasureTheory Set
open scoped BigOperators ENNReal Interval
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 1500000

/-- Because all three signs are genuinely averaged in the original
coefficient distribution, the eight actual conditional integrals keep
the SAME strict upper bound, not eight times it. -/
theorem actualSevenFailureUpper_average_strict :
    (1/8:ℝ)*∑ s:Fin 2,∑ g:Fin 2,∑ d:Fin 2,
      actualSevenFailureUpper (sevenSign s) (sevenSign g) (sevenSign d) <
        17278/1000000 := by
  have h:∀ s g d:Fin 2,
    actualSevenFailureUpper (sevenSign s) (sevenSign g) (sevenSign d) < (17278/1000000:ℝ) :=
    fun s g d=>actualSevenFailureUpper_strict _ _ _
      (sevenSign_abs s) (sevenSign_abs g) (sevenSign_abs d)
  simp only [Fin.sum_univ_two]
  linarith only [h 0 0 0,h 0 0 1,h 0 1 0,h 0 1 1,h 1 0 0,h 1 0 1,h 1 1 0,h 1 1 1]

#print axioms actualSevenFailureUpper_average_strict
end
end ChapterSixVolume
