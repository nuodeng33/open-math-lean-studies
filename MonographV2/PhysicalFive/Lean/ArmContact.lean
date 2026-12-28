import SevenArmFrame
import ArmRayDerivative
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! First jet of the thirteen original compensation-line coordinates
at a repeated mark. No restriction on y is needed at this point. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenActual
open Marks45
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem lineZ_diff (y : ℝ) : DifferentiableAt ℝ (lineZ y) 0 := by
  have hn : upperDen 0 (lineY y 0) ≠ 0 := by norm_num [upperDen]
  have hn₁ : DifferentiableAt ℝ (fun t => -upperOff t (lineY y t)) 0 := by
    unfold upperOff lineY
    fun_prop
  have hn₂ : DifferentiableAt ℝ (fun t => upperDen t (lineY y t)) 0 := by
    unfold upperDen lineY
    fun_prop
  exact hn₁.div hn₂ hn

private theorem armCore_diff (k n : ℝ) {Y Z : ℝ → ℝ}
    (hY : DifferentiableAt ℝ Y 0) (hZ : DifferentiableAt ℝ Z 0) :
    DifferentiableAt ℝ (fun v : ℝ => armCore k n v (Y v) (Z v)) 0 := by
  have hd : 1 - 4*(0:ℝ)*(-1-Y 0) ≠ 0 := by norm_num
  rw [differentiableAt_pi]
  intro i
  fin_cases i <;> simp [armCore,solveK,solveE]
    <;> fun_prop (disch := first | exact hd | norm_num)

theorem mark_diff (y : ℝ) : DifferentiableAt ℝ (mark y) 0 :=
  armCore_diff _ _ (Y := lineY y) (Z := lineZ y) (by unfold lineY; fun_prop) (lineZ_diff y)

theorem mark_contact (y : ℝ) : mark y 0 = (chart y 0 0).2.1 := by
  simpa only [interpolate,zero_smul,add_zero] using (mark_left y 0 0).symm

theorem mark_contact_derivative (y : ℝ) :
    HasDerivAt (mark y) (chart y 0 0).2.2.1 0 := by
  rw [hasDerivAt_pi]
  intro i
  by_cases hi : i = 0
  · subst i
    simp only [chart,markedChart,mark_x,Function.update_self]
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (tangentSlope y)).const_add (-1-y))
  simp only [chart,markedChart,Function.update_of_ne hi,markSlope,ite_true]
  exact (hasDerivAt_pi.mp (mark_diff y).hasDerivAt) i

theorem arm_contact (y : ℝ) (n : ℕ) :
    HasDerivAt (fun v => Radial.arm (frame y) (mark y v) v n)
      (Radial.hi (chart y 0 0) n + frame y 8 * Radial.lo (chart y 0 0) n) 0 :=
  Radial.arm_ray_derivative (chart y 0 0)
    (by change (0:ℝ)+0=0; exact zero_add _) (by change (0:ℝ)*0=0; exact zero_mul _)
    (mark y) (mark_contact_derivative y) (mark_contact y) n

#print axioms mark_diff
#print axioms mark_contact
#print axioms mark_contact_derivative
#print axioms arm_contact
end
end StructureCompetition.Physical45.CompensationRoots.SevenActual
