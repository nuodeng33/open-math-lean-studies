import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace KSSeed
open Complex MeasureTheory Filter
open scoped ContDiff
noncomputable section

def theta (z : ℂ) := jacobiTheta₂ z I
def phi (z : ℂ) := Complex.exp (-Real.pi * I * (I+2*z))

theorem thetaPeriod (z : ℂ) : theta (z+1) = theta z := jacobiTheta₂_add_left z I
theorem thetaShift (z : ℂ) : theta (z+I) = phi z * theta z := jacobiTheta₂_add_left' z I
theorem thetaEven (z : ℂ) : theta (-z) = theta z := jacobiTheta₂_neg_left z I
theorem thetaEntire : Differentiable ℂ theta :=
  fun z => (hasDerivAt_jacobiTheta₂_fst z (by simp : 0 < I.im)).differentiableAt

theorem phiUnit (z : ℂ) : phi z ≠ 0 := Complex.exp_ne_zero _
theorem phiPeriod (z : ℂ) : phi (z+1) = phi z := by
  rw [phi,phi,show -↑Real.pi * I * (I+2*(z+1)) =
    -↑Real.pi * I * (I+2*z) - 2*↑Real.pi*I by ring,Complex.exp_sub,exp_two_pi_mul_I,div_one]

theorem inversePhi (z : ℂ) : phi (-z-I) * phi z = 1 := by
  rw [phi,phi,←Complex.exp_add]
  ring_nf
  exact Complex.exp_zero

theorem meanTerm (n : ℤ) :
    (∫ x : ℝ in 0..1, jacobiTheta₂_term n x I) = if n = 0 then 1 else 0 := by
  by_cases e : n=0
  · subst n; simp [jacobiTheta₂_term]
  have h : (2:ℂ) * ↑Real.pi * I * n ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero) (by exact_mod_cast e)
  simp only [jacobiTheta₂_term,Complex.exp_add,intervalIntegral.integral_mul_const]
  rw [integral_exp_mul_complex h,Complex.ofReal_one,Complex.ofReal_zero,mul_zero,mul_one,
      mul_comm _ (n:ℂ),exp_int_mul_two_pi_mul_I,Complex.exp_zero,sub_self,zero_div,zero_mul,
      ite_eq_right e]

theorem thetaMean : (∫ x : ℝ in 0..1, theta x) = 1 := by
  let bound := fun (n : ℤ) (_ : ℝ) => ‖jacobiTheta₂_term n 0 I‖
  have m : HasSum (fun n => ∫ x : ℝ in 0..1, jacobiTheta₂_term n x I)
      (∫ x : ℝ in 0..1, theta x) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F:=fun n x => jacobiTheta₂_term n x I) bound ?_ ?_ ?_ ?_ ?_
    · intro n
      exact (show Continuous (fun x : ℝ => jacobiTheta₂_term n x I) from
        by unfold jacobiTheta₂_term; fun_prop).aestronglyMeasurable
    · intro n
      exact Eventually.of_forall fun t _ => by simp [bound,norm_jacobiTheta₂_term]
    · exact Eventually.of_forall fun _ _ =>
        (hasSum_jacobiTheta₂_term 0 (by simp : 0 < I.im)).summable.norm
    · exact intervalIntegrable_const (μ:=volume) (a:=0) (b:=1) (c:=∑' n, bound n 0)
    exact Eventually.of_forall fun t _ => hasSum_jacobiTheta₂_term t (by simp)
  rw [←m.tsum_eq]
  simp [meanTerm]

end
end KSSeed
