module

public import ARealIndex.SphereAxial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

/- New reconstruction, not recovered old source. No compile since reset. -/
namespace MultiplicationBudget.ARealIndex
open Filter Topology
noncomputable section

theorem dx_fderiv_at (f : ℝ → ℝ → ℝ) (x z : ℝ)
    (h : DifferentiableAt ℝ (fun p : ℝ × ℝ => f p.1 p.2) (x,z)) :
    dx f x z = fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (x,z) (1,0) := by
  have H := h.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x z))
  simpa [dx,Function.comp_def] using H.deriv

theorem dz_fderiv_at (f : ℝ → ℝ → ℝ) (x z : ℝ)
    (h : DifferentiableAt ℝ (fun p : ℝ × ℝ => f p.1 p.2) (x,z)) :
    dz f x z = fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (x,z) (0,1) := by
  have H := h.hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_const z x).prodMk (hasDerivAt_id z))
  simpa [dz,Function.comp_def] using H.deriv

theorem smooth_partials_at (f : ℝ → ℝ → ℝ) (p : ℝ × ℝ)
    (h : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => f q.1 q.2) p) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ => dx f q.1 q.2) p ∧
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ => dz f q.1 q.2) p := by
  have H := h.fderiv_right (m:=1) (by norm_num)
  have he := h.eventually (by norm_num)
  constructor
  · apply (H.clm_apply (contDiffAt_const (c := ((1,0):ℝ × ℝ)))).congr_of_eventuallyEq
    filter_upwards [he] with q hq
    exact dx_fderiv_at f q.1 q.2 (hq.differentiableAt (by norm_num))
  · apply (H.clm_apply (contDiffAt_const (c := ((0,1):ℝ × ℝ)))).congr_of_eventuallyEq
    filter_upwards [he] with q hq
    exact dz_fderiv_at f q.1 q.2 (hq.differentiableAt (by norm_num))

theorem smooth_radial_at (f : ℝ → ℝ → ℝ) (p : ℝ × ℝ)
    (h : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => f q.1 q.2) p) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ => radial f q.1 q.2) p := by
  obtain ⟨_,hz⟩ := smooth_partials_at f p h
  have hf : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => f q.1 q.2) p := h.of_le (by norm_num)
  unfold radial
  fun_prop

namespace Sphere
open AQuadric
variable (d : Input ℝ)

theorem sphereF_smooth (σ : ℝ) (p : ℝ × ℝ) (hz : near d p.2) :
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ => sphereF d σ q.1 q.2) p := by
  obtain ⟨ha,hb⟩ := near_pos d p.2 hz
  have ha' : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => alpha d q.2) p := by
    unfold alpha
    exact (by fun_prop : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => (1-eta d*q.2^2)/2) p).sqrt ha.ne'
  have hb' : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => beta0 d q.2) p := by
    unfold beta0
    exact (by fun_prop : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => (1+eta d*q.2^2)/2) p).sqrt hb.ne'
  have hu : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => normU d σ (Real.cos q.1) q.2) p := by
    unfold normU invU
    fun_prop
  have hw : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => normW d σ (Real.cos q.1) q.2) p := by
    unfold normW invW
    split <;> fun_prop
  have hl : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => normL d (Real.sin q.1) q.2) p := by
    unfold normL beta
    fun_prop
  unfold sphereF Input.homogeneous Input.quart Input.cubic Input.quadratic Input.linear
  fun_prop

end Sphere
end
end MultiplicationBudget.ARealIndex
