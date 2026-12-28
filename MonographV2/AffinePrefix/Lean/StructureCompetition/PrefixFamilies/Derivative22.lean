module

public import StructureCompetition.PrefixFamilies.Chart22
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! PREFIX-CONTACT §5. Evaluate the differential in an arbitrary direction at the fixed-prefix point. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection
open scoped Polynomial
noncomputable section

variable (θ : Parameters)

theorem mean_scale (v : VectorAt 11) (t : ℝ) : polynomial (t • v) = C t * polynomial v := by
  simp only [polynomial,Pi.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum,mul_assoc]

theorem arm_scale (v : Arm5) (t : ℝ) : arm θ (t • v) = C t * arm θ v := by
  simp only [arm,Pi.smul_apply,smul_eq_mul,map_mul,mul_add,mul_assoc]

theorem tail_scale (v : ℝ × Arm5) (t : ℝ) : tail θ (t • v) = C t * tail θ v := by
  simp only [tail,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,arm_scale,map_mul,mul_add]

theorem chart_expansion (v : Input22) (t : ℝ) :
    chart22 θ (t • v) = (pivot11 θ)^2 - (S θ)^2 +
      C (2*t) * first22 θ v + C (t^2) * ((polynomial v.1)^2-(arm θ v.2.1)^2) := by
  simp only [chart22,first22,Prod.smul_fst,Prod.smul_snd,mean_scale,arm_scale,tail_scale,
    map_ofNat,map_mul,map_pow]
  ring

theorem chart_deriv (v : Input22) :
    HasDerivAt (fun t : ℝ => coeff22 θ (t • v)) ((2:ℝ) • vector 22 (first22 θ v)) 0 := by
  rw [hasDerivAt_pi]
  intro i
  simp only [coeff22,vector,chart_expansion,coeff_add,coeff_C_mul,Pi.smul_apply]
  have value (a b c : ℝ) :
      HasDerivAt (fun t : ℝ => a+2*t*b+t^2*c) ((2:ℝ) • b) 0 := by
    have h := ((hasDerivAt_const (0:ℝ) a).add (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const b)).add
      (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const c)
    simpa [Pi.add_def,smul_eq_mul] using h
  exact value _ _ _

set_option maxHeartbeats 1800000 in
theorem coeff22_analytic : AnalyticAt ℝ (coeff22 θ) 0 := by
  apply analyticAt_pi_iff.mpr
  intro i
  apply ContDiffAt.analyticAt
  simp only [coeff22,vector,chart22,coeff_add,coeff_sub,pow_two,coeff_mul]
  have coeffConst (a : ℝ) (i : ℕ) : (C a).coeff i = a*(1:ℝ[X]).coeff i := by
    simpa using coeff_C_mul (a:=a) (n:=i) (1:ℝ[X])
  simp only [coeff_add,polynomial,finsetSum_coeff,arm,tail,coeff_C_mul,coeffConst]
  fun_prop

theorem chart_regular : Function.Injective (fderiv ℝ (coeff22 θ) 0) := by
  let L := fderiv ℝ (coeff22 θ) 0
  have kernel (v : Input22) (hv : L v = 0) : v = 0 := by
    have hv' : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
    have hF := (coeff22_analytic θ).differentiableAt.hasFDerivAt
    have h : HasFDerivAt (coeff22 θ) L ((0:ℝ) • v) := by rw [zero_smul]; exact hF
    have slope : HasDerivAt (fun t : ℝ => coeff22 θ (t • v)) (L v) 0 :=
      h.comp_hasDerivAt (f := fun t : ℝ => t • v) 0 hv'
    have e := slope.unique (chart_deriv θ v)
    apply first22_injective θ
    funext i
    have hi := congrFun (e.symm.trans hv) i
    simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hi
    change _ = (0:ℝ)
    linarith only [hi]
  intro x y h
  exact sub_eq_zero.mp (kernel (x-y) (by rw [map_sub];exact sub_eq_zero.mpr h))

end
end StructureCompetition.PrefixFamilies
