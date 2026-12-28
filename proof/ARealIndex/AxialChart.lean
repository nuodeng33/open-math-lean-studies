module

public import AQuadric.Projective
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Tactic.FunProp

@[expose] public section

/-! The two actual affine projective charts at the axial triple zeros.
The scaling parameter t is signed: z=t^3, x=t*y. -/
namespace MultiplicationBudget.ARealIndex
open AQuadric
noncomputable section

variable (d : Input ℝ)

def other (x z : ℝ) : ℝ := (d.T*x^2-d.middle*x*z+d.offset*z^2)/2

def chartU (x z : ℝ) : ℝ := d.homogeneous 1 (other d x z) x z
def chartW (x z : ℝ) : ℝ := d.homogeneous (other d x z) 1 x z

theorem on_chart (x z : ℝ) :
    d.projective 1 (other d x z) x z = 0 ∧
    d.projective (other d x z) 1 x z = 0 := by
  constructor <;> unfold Input.projective other <;> ring

theorem affine_chart (x z : ℝ) (hz : z ≠ 0) :
    chartU d x z = z^4*d.potential (1/z) (other d x z/z) (x/z) ∧
    chartW d x z = z^4*d.potential (other d x z/z) (1/z) (x/z) := by
  exact ⟨(d.homogenizes 1 (other d x z) x z hz).1,
    (d.homogenizes (other d x z) 1 x z hz).1⟩

def scaledOther (t y : ℝ) : ℝ :=
  (d.T*y^2-d.middle*t^2*y+d.offset*t^4)/2

theorem other_scale (t y : ℝ) :
    other d (t*y) (t^3) = t^2*scaledOther d t y := by
  unfold other scaledOther
  ring

-- Explicit polynomial extensions of f(t*y,t^3)/t^3 across t=0.
def scaledU (t y : ℝ) : ℝ :=
  let v := scaledOther d t y
  y^3*(d.p*t^2*v+d.q) - d.p*d.q*t*y^4/2 - 2*t*y^2*v +
    d.cubic 1 (t^2*v) (t*y) +
    t^3*d.quadratic 1 (t^2*v) (t*y) +
    t^6*d.linear 1 (t^2*v) (t*y)

def scaledW (t y : ℝ) : ℝ :=
  let v := scaledOther d t y
  y^3*(d.p+d.q*t^2*v) - d.p*d.q*t*y^4/2 - 2*t*y^2*v +
    d.cubic (t^2*v) 1 (t*y) +
    t^3*d.quadratic (t^2*v) 1 (t*y) +
    t^6*d.linear (t^2*v) 1 (t*y)

theorem scaledU_eq (t y : ℝ) : chartU d (t*y) (t^3) = t^3*scaledU d t y := by
  unfold chartU scaledU
  rw [other_scale]
  unfold Input.homogeneous Input.quart
  ring

theorem scaledW_eq (t y : ℝ) : chartW d (t*y) (t^3) = t^3*scaledW d t y := by
  unfold chartW scaledW
  rw [other_scale]
  unfold Input.homogeneous Input.quart
  ring

theorem scaledU_zero (y : ℝ) : scaledU d 0 y = d.q*y^3 + d.axis/3 := by
  simp [scaledU, Input.cubic]
  ring

theorem scaledW_zero (y : ℝ) : scaledW d 0 y = d.p*y^3 + d.κ/3 := by
  simp [scaledW, Input.cubic]
  ring

theorem nondegenerate_coefficients (h : d.General) :
    d.q ≠ 0 ∧ d.axis/3 ≠ 0 ∧ d.p ≠ 0 ∧ d.κ/3 ≠ 0 :=
  ⟨h.q, div_ne_zero (mul_ne_zero h.k h.axis) (by norm_num), h.p,
    div_ne_zero h.k (by norm_num)⟩

theorem continuous_scaledU : Continuous (fun r : ℝ × ℝ => scaledU d r.1 r.2) := by
  unfold scaledU scaledOther Input.cubic Input.quadratic Input.linear
  set_option maxRecDepth 4096 in
    fun_prop

theorem continuous_scaledW : Continuous (fun r : ℝ × ℝ => scaledW d r.1 r.2) := by
  unfold scaledW scaledOther Input.cubic Input.quadratic Input.linear
  set_option maxRecDepth 4096 in
    fun_prop

end
end MultiplicationBudget.ARealIndex
