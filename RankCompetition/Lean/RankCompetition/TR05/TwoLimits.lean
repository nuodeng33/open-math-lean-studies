module

public import RankCompetition.TR05.ThirdLimit
public import RankCompetition.TR05.Confluent
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
Divided differences of the two actual affine tangents give the mixed
Hessian columns and the additional cubic column.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}


open Polynomial in
theorem polynomial_third (s : Finset K) (x v : Pt K) :
    Tendsto (difference (fun t => m s (x+t • v)) (fun t => d s (x+t • v) v))
      (𝓝[≠] 0) (𝓝 (third s x v v v)) := by
  let p : Polynomial ℝ := ∏ i ∈ s, (C (x i)+X*C (v i))
  have he (t : ℝ) : p.eval t = m s (x+t • v) := by
    simp only [p,m,eval_prod,eval_add,eval_C,eval_mul,eval_X,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul]
  have hd (t : ℝ) : p.derivative.eval t = d s (x+t • v) v := by
    have h := (p.hasDerivAt (t+0)).comp_const_add t 0
    simp only [he,add_smul,← add_assoc,add_zero] at h
    exact h.unique (m_line s _ _)
  have hdd (t : ℝ) : p.derivative.derivative.eval t = dd s (x+t • v) v v := by
    have h := (p.derivative.hasDerivAt (t+0)).comp_const_add t 0
    simp only [hd,add_smul,← add_assoc,add_zero] at h
    exact h.unique (first_line s _ _ _)
  have h := p.derivative.derivative.hasDerivAt 0
  simp only [hdd] at h
  have ht : p.derivative.derivative.derivative.eval 0 = third s x v v v := by
    apply h.unique
    simpa only [smul_zero,add_zero,dd_zero_velocity,zero_add] using
      second_line s x v v 0 v
  simpa only [defect,he,hd,ht] using defect_limit p

variable (C : Chart K Q)

theorem polar_limit (x v w : Pt K) :
    Tendsto (fun t : ℝ => t⁻¹ • (C.der (x+t • v) w - C.der x w))
      (𝓝[≠] 0) (𝓝 (C.hess x v w)) := by
  apply tendsto_pi_nhds.mpr
  intro q
  simpa only [Pi.smul_apply,Pi.sub_apply,der_apply,hess,zero_add,zero_smul,add_zero,
    second_swap (C.mask q) x w] using (first_line (C.mask q) x v w).tendsto_slope_zero

theorem cubic_limit (x v : Pt K) :
    Tendsto (fun t : ℝ => (6/t^3) • (t • (C.der (x+t • v) v + C.der x v) -
      (2:ℝ) • (C.val (x+t • v) - C.val x))) (𝓝[≠] 0) (𝓝 (cubic C (x,v))) := by
  apply tendsto_pi_nhds.mpr
  intro q
  have h := polynomial_third (C.mask q) x v
  unfold difference at h
  simpa only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,der_apply,Chart.val,
    cubic,zero_smul,add_zero] using h

end RankCompetition.TR05.Confluence
