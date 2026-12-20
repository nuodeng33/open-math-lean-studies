module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! A fixed training margin is homogeneous quadratic in all parameters.
Its gradient term is represented by a fixed linear map, with weights, labels
and step size included. A ray where the margin is positive suffices: the
whole derivative of the term tends to zero in operator norm. -/
noncomputable section
open Filter Set
open scoped Topology
namespace MAIS.Smooth

def residual (x : ℝ) : ℝ := (1 + Real.exp x)⁻¹
def slope (x : ℝ) : ℝ := -Real.exp x / (1 + Real.exp x)^2

theorem residual_analytic (x : ℝ) : AnalyticAt ℝ residual x :=
  (analyticAt_const.add (analyticAt_id.rexp')).inv
    (show (1:ℝ) + Real.exp x ≠ 0 by positivity)

theorem residual_hasDeriv (x : ℝ) : HasDerivAt residual (slope x) x :=
  ((Real.hasDerivAt_exp x).const_add 1).fun_inv (show (1:ℝ) + Real.exp x ≠ 0 by positivity)

theorem residual_decay {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => residual (t^2 * c)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => slope (t^2 * c) * t^2) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t^2 * c) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_mul_const hc
  have e := Real.tendsto_exp_neg_atTop_nhds_zero.comp h
  have p := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h
  have d := e.const_add 1
  refine ⟨?_,?_⟩
  · have w := e.div d (by norm_num)
    rw [zero_div] at w
    refine w.congr fun t => ?_
    simp only [Pi.div_apply, Function.comp_apply, residual, Real.exp_neg]
    have := Real.exp_pos (t^2*c)
    field_simp
    ring
  · have w := (p.neg.div (d.pow 2) (by norm_num)).div_const c
    rw [neg_zero, zero_div,zero_div] at w
    refine w.congr fun t => ?_
    simp only [Pi.div_apply, Function.comp_apply, slope, Real.exp_neg, pow_one]
    have := Real.exp_pos (t^2*c)
    field_simp
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {q : E → ℝ} {T : E →L[ℝ] E} {r : E}

def kick (q : E → ℝ) (T : E →L[ℝ] E) (x : E) : E := residual (q x) • T x

theorem kick_analytic (hq : AnalyticOnNhd ℝ q univ) (T : E →L[ℝ] E) :
    AnalyticOnNhd ℝ (kick q T) univ := fun x hx =>
  ((residual_analytic (q x)).comp (hq x hx)).smul (T.analyticAt x)

theorem kick_hasFDeriv (hq : DifferentiableAt ℝ q r) (T : E →L[ℝ] E) :
    HasFDerivAt (kick q T)
      (residual (q r) • T + (slope (q r) • fderiv ℝ q r).smulRight (T r)) r :=
  ((residual_hasDeriv (q r)).comp_hasFDerivAt r hq.hasFDerivAt).smul T.hasFDerivAt

theorem quad_deriv (hq : DifferentiableAt ℝ q r)
    (hh : ∀ (t : ℝ) (x : E), q (t • x) = t^2 * q x)
    {t : ℝ} (ht : t ≠ 0) : fderiv ℝ q (t • r) = t • fderiv ℝ q r := by
  apply smul_right_injective (E →L[ℝ] ℝ) ht
  change t • fderiv ℝ q (t • r) = t • (t • fderiv ℝ q r)
  rw [← fderiv_comp_smul]
  simp_rw [hh]
  rw [show (fun x => t^2 * q x) = (fun x => t^2 • q x) from rfl,
    fderiv_fun_const_smul hq,smul_smul, pow_two]

theorem kick_decay (hq : AnalyticOnNhd ℝ q univ)
    (hh : ∀ (t : ℝ) (x : E), q (t • x) = t^2 * q x)
    (hp : T = 0 ∨ 0 < q r) :
    Tendsto (fun t : ℝ => fderiv ℝ (kick q T) (t • r)) atTop (𝓝 0) := by
  rcases hp with rfl | hp
  · rw [show kick q 0 = (fun _ => (0:E)) by ext; simp [kick]]
    simp
  obtain ⟨h1,h2⟩ := residual_decay hp
  have h := (h1.smul_const T).add (h2.smul_const ((fderiv ℝ q r).smulRight (T r)))
  rw [zero_smul,zero_smul,zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [(kick_hasFDeriv (hq _ (mem_univ _)).differentiableAt T).fderiv,hh,
    quad_deriv (hq _ (mem_univ _)).differentiableAt hh ht.ne', T.map_smul]
  congr 1
  ext x
  simp [smul_smul,pow_two,mul_assoc,mul_left_comm,mul_comm]
variable {ι : Type*} [Fintype ι]
def batch (Q : ι → E → ℝ) (A : ι → E →L[ℝ] E) (x : E) : E :=
  x + ∑ i, kick (Q i) (A i) x

variable {Q : ι → E → ℝ} {A : ι → E →L[ℝ] E}
theorem batch_analytic (hq : ∀ i, AnalyticOnNhd ℝ (Q i) univ) (A : ι → E →L[ℝ] E) :
    AnalyticOnNhd ℝ (batch Q A) univ := fun x hx =>
  analyticAt_id.add (Finset.analyticAt_fun_sum _ fun i _ => kick_analytic (hq i) (A i) x hx)

theorem batch_deriv (hq : ∀ i, AnalyticOnNhd ℝ (Q i) univ)
    (A : ι → E →L[ℝ] E) (x : E) :
    fderiv ℝ (batch Q A) x = ContinuousLinearMap.id ℝ E +
      ∑ i, fderiv ℝ (kick (Q i) (A i)) x := by
  have h (i : ι) (_ : i ∈ Finset.univ) := (kick_analytic (hq i) (A i) x (mem_univ _)).differentiableAt
  exact ((hasFDerivAt_id x).add (HasFDerivAt.fun_sum fun i hi => (h i hi).hasFDerivAt)).fderiv

theorem batch_decay (hq : ∀ i, AnalyticOnNhd ℝ (Q i) univ)
    (hh : ∀ i (t : ℝ) (x : E), Q i (t • x) = t^2 * Q i x)
    (hp : ∀ i, A i = 0 ∨ 0 < Q i r) :
    Tendsto (fun t : ℝ => fderiv ℝ (batch Q A) (t • r)) atTop
      (𝓝 (ContinuousLinearMap.id ℝ E)) := by
  have he := tendsto_finsetSum Finset.univ (fun i _ => kick_decay (hq i) (hh i) (hp i))
  simpa only [batch_deriv hq,Finset.sum_const_zero,add_zero] using
    (he.const_add (ContinuousLinearMap.id ℝ E))

theorem batch_regular [FiniteDimensional ℝ E]
    (hq : ∀ i, AnalyticOnNhd ℝ (Q i) univ)
    (hh : ∀ i (t : ℝ) (x : E), Q i (t • x) = t^2 * Q i x)
    (hp : ∀ i, A i = 0 ∨ 0 < Q i r) :
    ∃ z, (fderiv ℝ (batch Q A) z).det ≠ 0 := by
  have he := ContinuousLinearMap.continuous_det.continuousAt.tendsto.comp (batch_decay hq hh hp)
  have hid : (ContinuousLinearMap.id ℝ E).det ≠ 0 := by
    change LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) ≠ (0 : ℝ)
    simp
  obtain ⟨t,ht⟩ := (he.eventually (isClosed_singleton.isOpen_compl.mem_nhds (show (ContinuousLinearMap.id ℝ E).det ∈ ({0} : Set ℝ)ᶜ from hid))).exists
  exact ⟨t • r,ht⟩

#print axioms kick_decay
#print axioms batch_regular
end MAIS.Smooth
