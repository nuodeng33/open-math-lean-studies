import ParitySameNearSpectrum
import Mathlib.Analysis.Complex.Norm

/-! Estimate the residual quadratic block by finite powers, with one proof
for distinct real roots, a repeated real root, and a complex conjugate pair. -/
noncomputable section
namespace MAIS.Cone
open Set Filter Complex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxRecDepth 4096

theorem real_quadratic_power_bound (T : E →L[ℝ] E) {a b : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hQ : ∀ v, T (T v) = (a+b) • T v - (a*b) • v) :
    ∃ C ≥ 0, ∀ n : ℕ, ∀ v : E, ‖(T^n) v‖ ≤ (1+(n:ℝ)*C)*‖v‖ := by
  let N := T - a • 1
  have hNT (v : E) : N (T v)=b • N v := by
    change T (T v)-a • T v=b • (T v-a • v)
    rw [hQ,add_smul,smul_sub,smul_smul,mul_comm b a]
    abel
  have hN (n : ℕ) (v : E) : N ((T^n) v)=b^n • N v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',ContinuousLinearMap.mul_apply,hNT,ih,smul_smul,←pow_succ']
  refine ⟨‖N‖,norm_nonneg _,fun n v => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply]
    let w := (T^n) v
    have htw : T w = a • w + N w := by
      change T w = a • w+(T w-a • w)
      abel
    change ‖T w‖ ≤ (1+(↑(n+1):ℝ)*‖N‖)*‖v‖
    rw [htw]
    apply (norm_add_le ..).trans
    rw [norm_smul,Real.norm_eq_abs,show N w=b^n • N v from hN n v,norm_smul,Real.norm_eq_abs,abs_pow]
    have hbn := pow_le_one₀ (abs_nonneg b) hb (n:=n)
    have h1 := mul_le_of_le_one_left (norm_nonneg w) ha
    have h2 := mul_le_of_le_one_left (norm_nonneg (N v)) hbn
    have h3 := N.le_opNorm v
    push_cast
    linarith only [h1,h2,h3,ih,show ‖w‖=‖(T^n) v‖ from rfl]

def realComplexAct (J : E →L[ℝ] E) (z : ℂ) : E →L[ℝ] E := z.re • 1+z.im • J

theorem realComplexAct_apply (J : E →L[ℝ] E) (z : ℂ) (v : E) :
    realComplexAct J z v = z.re • v+z.im • J v := rfl

theorem realComplexAct_mul (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v) (z w : ℂ) :
    realComplexAct J (z*w)=realComplexAct J z * realComplexAct J w := by
  ext v
  simp only [realComplexAct_apply,ContinuousLinearMap.mul_apply,mul_re,mul_im,map_add,map_smul,
    hJ,smul_add,smul_smul,add_smul,sub_smul,smul_neg]
  module

@[simp] theorem realComplexAct_one (J : E →L[ℝ] E) : realComplexAct J 1 = 1 := by
  ext v
  simp [realComplexAct_apply]

theorem realComplexAct_pow (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v) (z : ℂ) (n : ℕ) :
    (realComplexAct J z)^n = realComplexAct J (z^n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,←realComplexAct_mul J hJ,←pow_succ]

theorem realComplexAct_bound (J : E →L[ℝ] E) (z : ℂ) (v : E) :
    ‖realComplexAct J z v‖ ≤ ‖z‖*(1+‖J‖)*‖v‖ := by
  rw [realComplexAct_apply]
  apply (norm_add_le ..).trans
  simp only [norm_smul,Real.norm_eq_abs]
  have h1 := mul_le_mul_of_nonneg_right (abs_re_le_norm z) (norm_nonneg v)
  have h2 := mul_le_mul_of_nonneg_right (abs_im_le_norm z) (norm_nonneg (J v))
  have h3 := mul_le_mul_of_nonneg_left (J.le_opNorm v) (norm_nonneg z)
  nlinarith only [h1,h2,h3]

theorem complex_quadratic_power_bound (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v)
    (z : ℂ) (n : ℕ) (v : E) :
    ‖((realComplexAct J z)^n) v‖ ≤ ‖z‖^n * (1+‖J‖)*‖v‖ := by
  rw [realComplexAct_pow J hJ]
  simpa only [norm_pow] using realComplexAct_bound J (z^n) v

/-- An expanding complex pair is handled as an upper block, not declared
contracting merely because its roots are nonreal. -/
theorem complex_quadratic_power_lower (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v)
    {z : ℂ} (hz : z ≠ 0) (n : ℕ) (v : E) :
    (‖z‖^n/(1+‖J‖))*‖v‖ ≤ ‖((realComplexAct J z)^n) v‖ := by
  have hh := complex_quadratic_power_bound J hJ (z⁻¹) n (((realComplexAct J z)^n) v)
  rw [realComplexAct_pow J hJ,realComplexAct_pow J hJ,←ContinuousLinearMap.mul_apply,
    ←realComplexAct_mul J hJ,←mul_pow,inv_mul_cancel₀ hz,one_pow,realComplexAct_one,
    ContinuousLinearMap.one_apply,norm_inv,inv_pow] at hh
  have ha : 0 < ‖z‖^n := pow_pos (norm_pos_iff.mpr hz) _
  have hb : 0 < 1+‖J‖ := by positivity
  rw [div_mul_eq_mul_div,div_le_iff₀ hb]
  have hh' := mul_le_mul_of_nonneg_left hh ha.le
  rw [realComplexAct_pow J hJ]
  rwa [←mul_assoc,←mul_assoc,mul_inv_cancel₀ ha.ne',one_mul,mul_comm (1+‖J‖)] at hh'

#print axioms real_quadratic_power_bound
#print axioms complex_quadratic_power_bound
#print axioms complex_quadratic_power_lower
end MAIS.Cone
