module

public import ARealIndexFrame.SphereFrame

@[expose] public section

namespace MultiplicationBudget.ARealIndex.Sphere
open AQuadric
noncomputable section

-- Reconstructed definitions/elementary calculations; must be rechecked.
def len3 (v : ℝ × ℝ × ℝ) := Real.sqrt (dot3 v v)
def scale3 (a : ℝ) (v : ℝ × ℝ × ℝ) := (a*v.1,a*v.2.1,a*v.2.2)
def add3 (v w : ℝ × ℝ × ℝ) := (v.1+w.1,v.2.1+w.2.1,v.2.2+w.2.2)
def unit3 (v : ℝ × ℝ × ℝ) := scale3 (1/len3 v) v

theorem dot_comm (v w : ℝ × ℝ × ℝ) : dot3 v w=dot3 w v := by unfold dot3; ring
theorem dot_add_left (v w q : ℝ × ℝ × ℝ) : dot3 (add3 v w) q=dot3 v q+dot3 w q := by unfold add3 dot3; dsimp; ring
theorem dot_scale_left (a : ℝ) (v w : ℝ × ℝ × ℝ) : dot3 (scale3 a v) w=a*dot3 v w := by unfold scale3 dot3; dsimp; ring
theorem dot_scale_right (a : ℝ) (v w : ℝ × ℝ × ℝ) : dot3 v (scale3 a w)=a*dot3 v w := by unfold scale3 dot3; dsimp; ring
theorem len3_pos (v : ℝ × ℝ × ℝ) (h : 0<dot3 v v) : 0<len3 v := Real.sqrt_pos.mpr h
theorem len3_sq (v : ℝ × ℝ × ℝ) : len3 v^2=dot3 v v := by
  unfold len3 dot3
  exact Real.sq_sqrt (by nlinarith [sq_nonneg v.1,sq_nonneg v.2.1,sq_nonneg v.2.2])

variable (d : Input ℝ)

theorem tangentR_norm_pos (σ R θ : ℝ) (hσ : σ^2=1) (hR : 0<R) (hb : |eta d|<R^2) :
    0<dot3 (tangentR d σ R θ) (tangentR d σ R θ) := by
  have h := frame_radial_outward d σ R θ hσ hR hb
  unfold dot3 at *
  by_contra hh
  push Not at hh
  have h1 : (tangentR d σ R θ).1=0 := by nlinarith [sq_nonneg (tangentR d σ R θ).1,sq_nonneg (tangentR d σ R θ).2.1,sq_nonneg (tangentR d σ R θ).2.2]
  have h2 : (tangentR d σ R θ).2.1=0 := by nlinarith [sq_nonneg (tangentR d σ R θ).1,sq_nonneg (tangentR d σ R θ).2.1,sq_nonneg (tangentR d σ R θ).2.2]
  have h3 : (tangentR d σ R θ).2.2=0 := by nlinarith [sq_nonneg (tangentR d σ R θ).1,sq_nonneg (tangentR d σ R θ).2.1,sq_nonneg (tangentR d σ R θ).2.2]
  rw [h1,h2,h3] at h
  simp at h
  linarith

def tangentGradient (σ R θ : ℝ) :=
  add3 (scale3 (deriv (fun r => endPotential d σ r θ) R/dot3 (tangentR d σ R θ) (tangentR d σ R θ)) (tangentR d σ R θ))
    (scale3 (deriv (endPotential d σ R) θ/dot3 (tangentTheta d σ R θ) (tangentTheta d σ R θ)) (tangentTheta d σ R θ))

theorem tangentGradient_components (σ R θ : ℝ) (hσ : σ^2=1) (hR : 0 < R) (hb : |eta d| < R^2) :
    dot3 (tangentGradient d σ R θ) (unit3 (tangentR d σ R θ)) =
      (R^3/len3 (tangentR d σ R θ))*radial (sphereF d σ) θ (1/R) ∧
    dot3 (tangentGradient d σ R θ) (unit3 (tangentTheta d σ R θ)) =
      (R^4/len3 (tangentTheta d σ R θ))*dx (sphereF d σ) θ (1/R) := by
  let v := tangentR d σ R θ
  let w := tangentTheta d σ R θ
  have hv : 0 < dot3 v v := tangentR_norm_pos d σ R θ hσ hR hb
  have hw : 0 < dot3 w w := frame_theta_nonzero d σ R θ hb
  have hvw : dot3 v w=0 := frame_orthogonal d σ R θ hR hb
  have hwv : dot3 w v=0 := (dot_comm w v).trans hvw
  change dot3 (tangentGradient d σ R θ) (unit3 v)=_ ∧
    dot3 (tangentGradient d σ R θ) (unit3 w)=_
  unfold tangentGradient
  change dot3 (add3 (scale3 (deriv (fun r => endPotential d σ r θ) R/dot3 v v) v)
    (scale3 (deriv (endPotential d σ R) θ/dot3 w w) w)) (unit3 v)=_ ∧
    dot3 (add3 (scale3 (deriv (fun r => endPotential d σ r θ) R/dot3 v v) v)
    (scale3 (deriv (endPotential d σ R) θ/dot3 w w) w)) (unit3 w)=_
  constructor
  · rw [dot_add_left,dot_scale_left,dot_scale_left,unit3,dot_scale_right,dot_scale_right,hwv,mul_zero,mul_zero,add_zero,true_radial d σ R θ hR hb]
    field_simp [hv.ne',(len3_pos _ hv).ne']
    change _ = _ * len3 v / len3 v
    field_simp [(len3_pos _ hv).ne']
  · rw [dot_add_left,dot_scale_left,dot_scale_left,unit3,dot_scale_right,dot_scale_right,hvw,mul_zero,mul_zero,zero_add,true_tangent d σ R θ hR hb]
    field_simp [hw.ne',(len3_pos _ hw).ne']
    change _ = _ * len3 w / len3 w
    field_simp [(len3_pos _ hw).ne']

theorem tangentGradient_scale_pos (σ R θ : ℝ) (hσ : σ^2=1) (hR : 0 < R) (hb : |eta d| < R^2) :
    0 < R^3/len3 (tangentR d σ R θ) ∧ 0 < R^4/len3 (tangentTheta d σ R θ) :=
  ⟨div_pos (pow_pos hR _) (len3_pos _ (tangentR_norm_pos d σ R θ hσ hR hb)),
    div_pos (pow_pos hR _) (len3_pos _ (frame_theta_nonzero d σ R θ hb))⟩

end
end MultiplicationBudget.ARealIndex.Sphere
