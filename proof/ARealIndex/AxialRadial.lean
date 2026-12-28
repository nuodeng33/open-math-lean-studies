module

public import ARealIndex.ScaleDeriv

@[expose] public section

namespace MultiplicationBudget.ARealIndex
open AQuadric
noncomputable section

variable (d : Input ℝ)

set_option maxRecDepth 4096 in
theorem diff_chartU : Differentiable ℝ (fun r : ℝ × ℝ => chartU d r.1 r.2) := by
  unfold chartU other Input.homogeneous Input.quart Input.cubic Input.quadratic Input.linear
  fun_prop

set_option maxRecDepth 4096 in
theorem diff_chartW : Differentiable ℝ (fun r : ℝ × ℝ => chartW d r.1 r.2) := by
  unfold chartW other Input.homogeneous Input.quart Input.cubic Input.quadratic Input.linear
  fun_prop

set_option maxRecDepth 4096 in
theorem diff_scaledU : Differentiable ℝ (fun r : ℝ × ℝ => scaledU d r.1 r.2) := by
  unfold scaledU scaledOther Input.cubic Input.quadratic Input.linear
  fun_prop

set_option maxRecDepth 4096 in
theorem diff_scaledW : Differentiable ℝ (fun r : ℝ × ℝ => scaledW d r.1 r.2) := by
  unfold scaledW scaledOther Input.cubic Input.quadratic Input.linear
  fun_prop

theorem radial_scale_U (t y : ℝ) (ht : t ≠ 0) :
    radial (chartU d) (t*y) (t^3) = t^3*radialScaled (scaledU d) t y ∧
    dx (chartU d) (t*y) (t^3) = t^2*dz (scaledU d) t y :=
  scale_derivatives _ _ (diff_chartU d) (diff_scaledU d) (scaledU_eq d) t y ht

theorem radial_scale_W (t y : ℝ) (ht : t ≠ 0) :
    radial (chartW d) (t*y) (t^3) = t^3*radialScaled (scaledW d) t y ∧
    dx (chartW d) (t*y) (t^3) = t^2*dz (scaledW d) t y :=
  scale_derivatives _ _ (diff_chartW d) (diff_scaledW d) (scaledW_eq d) t y ht

theorem derivative_zero_U (y : ℝ) : dz (scaledU d) 0 y = 3*d.q*y^2 := by
  unfold dz
  rw [show scaledU d 0 = fun y => d.q*y^3+d.axis/3 from funext (scaledU_zero d)]
  have H := (((hasDerivAt_id y).pow 3).const_mul d.q).add_const (d.axis/3)
  convert HasDerivAt.deriv H using 1
  all_goals simp [mul_comm, mul_assoc, mul_left_comm]

theorem derivative_zero_W (y : ℝ) : dz (scaledW d) 0 y = 3*d.p*y^2 := by
  unfold dz
  rw [show scaledW d 0 = fun y => d.p*y^3+d.κ/3 from funext (scaledW_zero d)]
  have H := (((hasDerivAt_id y).pow 3).const_mul d.p).add_const (d.κ/3)
  convert HasDerivAt.deriv H using 1
  all_goals simp [mul_comm, mul_assoc, mul_left_comm]

theorem radial_zero_U (y : ℝ) :
    radialScaled (scaledU d) 0 y = 4*d.q*y^3+d.axis := by
  rw [radialScaled, derivative_zero_U, scaledU_zero]
  ring

theorem radial_zero_W (y : ℝ) :
    radialScaled (scaledW d) 0 y = 4*d.p*y^3+d.κ := by
  rw [radialScaled, derivative_zero_W, scaledW_zero]
  ring

end
end MultiplicationBudget.ARealIndex
