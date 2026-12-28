module

public import ARealIndex.AxialRadial
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

namespace MultiplicationBudget.ARealIndex
open AQuadric
noncomputable section

theorem dx_fderiv (f : ℝ → ℝ → ℝ)
    (h : Differentiable ℝ (fun p : ℝ × ℝ => f p.1 p.2)) (x z : ℝ) :
    dx f x z = fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (x,z) (1,0) := by
  have H := (h (x,z)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x z))
  simpa [dx, Function.comp_def] using H.deriv

theorem dz_fderiv (f : ℝ → ℝ → ℝ)
    (h : Differentiable ℝ (fun p : ℝ × ℝ => f p.1 p.2)) (x z : ℝ) :
    dz f x z = fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (x,z) (0,1) := by
  have H := (h (x,z)).hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_const z x).prodMk (hasDerivAt_id z))
  simpa [dz, Function.comp_def] using H.deriv

theorem smooth_partials (f : ℝ → ℝ → ℝ)
    (h : ContDiff ℝ 2 (fun p : ℝ × ℝ => f p.1 p.2)) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => dx f p.1 p.2) ∧
    ContDiff ℝ 1 (fun p : ℝ × ℝ => dz f p.1 p.2) := by
  have hd := h.differentiable (by norm_num)
  have H : ContDiff ℝ 1 (fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2)) :=
    h.fderiv_right (by norm_num)
  constructor
  · convert H.clm_apply (contDiff_const (c := ((1,0) : ℝ × ℝ))) using 1
    ext p; exact dx_fderiv f hd _ _
  · convert H.clm_apply (contDiff_const (c := ((0,1) : ℝ × ℝ))) using 1
    ext p; exact dz_fderiv f hd _ _

theorem smooth_radial (f : ℝ → ℝ → ℝ)
    (h : ContDiff ℝ 2 (fun p : ℝ × ℝ => f p.1 p.2)) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => radialScaled f p.1 p.2) := by
  obtain ⟨hx,hz⟩ := smooth_partials f h
  have hf : ContDiff ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2) := h.of_le (by norm_num)
  unfold radialScaled
  fun_prop

variable (d : Input ℝ)

set_option maxRecDepth 4096 in
theorem smooth_scaledU : ContDiff ℝ 2 (fun p : ℝ × ℝ => scaledU d p.1 p.2) := by
  unfold scaledU scaledOther Input.cubic Input.quadratic Input.linear
  fun_prop

set_option maxRecDepth 4096 in
theorem smooth_scaledW : ContDiff ℝ 2 (fun p : ℝ × ℝ => scaledW d p.1 p.2) := by
  unfold scaledW scaledOther Input.cubic Input.quadratic Input.linear
  fun_prop

theorem smooth_radialU : ContDiff ℝ 1 (fun p : ℝ × ℝ => radialScaled (scaledU d) p.1 p.2) :=
  smooth_radial _ (smooth_scaledU d)

theorem smooth_radialW : ContDiff ℝ 1 (fun p : ℝ × ℝ => radialScaled (scaledW d) p.1 p.2) :=
  smooth_radial _ (smooth_scaledW d)

end
end MultiplicationBudget.ARealIndex
