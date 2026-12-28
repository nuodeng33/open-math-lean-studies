import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace StructureCompetition.PrefixFamilies
noncomputable section
def discQuad (c d x : ℝ) := 10*x^2+c*x+d
def discCubic (c e f x : ℝ) := -40*x^3-6*c*x^2+e*x+f
/-- The universal cancellation of degrees 6 and 5 is independent of the input data. -/
theorem discQuartic_cancel (c d e f x : ℝ) :
    8*(discQuad c d x)^3-5*(discCubic c e f x)^2 =
    (60*c^2+2400*d+400*e)*x^4+
    (8*c^3+480*c*d+60*c*e+400*f)*x^3+
    (24*c^2*d+240*d^2+60*c*f-5*e^2)*x^2+
    (24*c*d^2-10*e*f)*x+(8*d^3-5*f^2) := by
  unfold discQuad discCubic
  ring
def g0 (x : ℝ) := 10*x^2-(5/2)*x+7/12
def n0 (x : ℝ) := -40*x^3+15*x^2-3*x-1/12
theorem g0_pos (x : ℝ) : 0 < g0 x := by
  unfold g0
  nlinarith [sq_nonneg (x-1/8)]
theorem g0_n0_positive (x : ℝ) :
    0 < 8*(g0 x)^3-5*(n0 x)^2 := by
  let b := x-1/6
  have h1 : 0 < 9-80*b+260*b^2 := by
    nlinarith [sq_nonneg (b-2/13)]
  have h2 : 0 < 2800-2700*b+62100*b^2 := by
    nlinarith [sq_nonneg (b-1/46)]
  have eq : 108*(8*(g0 x)^3-5*(n0 x)^2)=
      (9-80*b+260*b^2)+b^2*(2800-2700*b+62100*b^2) := by
    unfold g0 n0 b
    ring
  have pos := add_pos_of_pos_of_nonneg h1 (mul_nonneg (sq_nonneg b) h2.le)
  linarith
#print axioms discQuartic_cancel
#print axioms g0_n0_positive
end
end StructureCompetition.PrefixFamilies
