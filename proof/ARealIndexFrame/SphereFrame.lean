module

public import ARealIndex.SphereRadial

@[expose] public section

namespace MultiplicationBudget.ARealIndex.Sphere
open AQuadric
noncomputable section

variable (d : Input ℝ)

def tangentR (σ R θ : ℝ) : ℝ × ℝ × ℝ :=
  (deriv (endX d σ) R,deriv (fun r => endY d r θ) R,deriv (fun r => endZ d r θ) R)

def tangentTheta (σ R θ : ℝ) : ℝ × ℝ × ℝ :=
  (deriv (fun _ : ℝ => endX d σ R) θ,deriv (endY d R) θ,deriv (endZ d R) θ)

def dot3 (x y : ℝ × ℝ × ℝ) : ℝ := x.1*y.1+x.2.1*y.2.1+x.2.2*y.2.2

theorem endR_derivs (σ R θ : ℝ) (_hR : 0 < R) (hb : |eta d| < R^2) :
    tangentR d σ R θ =
      (σ*R/(2*Real.sqrt ((R^2-eta d)/2)),
        (R/(2*endρ d R))*Real.cos θ,(R/(2*endρ d R))*Real.sin θ) := by
  have hp : 0 < (R^2-eta d)/2 := by linarith [le_abs_self (eta d)]
  have hq : 0 < (R^2+eta d)/2 := by linarith [neg_abs_le (eta d)]
  have hpD : HasDerivAt (fun r : ℝ => (r^2-eta d)/2) R R := by
    have H := (((hasDerivAt_id R).pow 2).sub_const (eta d)).div_const 2
    convert H using 1
    all_goals norm_num [id_eq]
  have hqD : HasDerivAt (fun r : ℝ => (r^2+eta d)/2) R R := by
    have H := (((hasDerivAt_id R).pow 2).add_const (eta d)).div_const 2
    convert H using 1
    all_goals norm_num [id_eq]
  have hx : HasDerivAt (endX d σ) (σ*R/(2*Real.sqrt ((R^2-eta d)/2))) R := by
    have H := (hpD.sqrt hp.ne').const_mul σ
    unfold endX
    convert H using 1
    ring
  have hρ : HasDerivAt (endρ d) (R/(2*endρ d R)) R := by
    exact hqD.sqrt hq.ne'
  unfold tangentR
  rw [hx.deriv]
  have hy := hρ.mul_const (Real.cos θ)
  have hz := hρ.mul_const (Real.sin θ)
  rw [show (fun r => endY d r θ) = (fun r => endρ d r*Real.cos θ) by rfl,
      show (fun r => endZ d r θ) = (fun r => endρ d r*Real.sin θ) by rfl,hy.deriv,hz.deriv]

theorem endTheta_derivs (σ R θ : ℝ) :
    tangentTheta d σ R θ = (0,-endρ d R*Real.sin θ,endρ d R*Real.cos θ) := by
  unfold tangentTheta endY endZ
  rw [deriv_const]
  have hy := (Real.hasDerivAt_cos θ).const_mul (endρ d R)
  have hz := (Real.hasDerivAt_sin θ).const_mul (endρ d R)
  rw [hy.deriv,hz.deriv]
  simp [mul_neg,neg_mul]

theorem frame_orthogonal (σ R θ : ℝ) (hR : 0 < R) (hb : |eta d| < R^2) :
    dot3 (tangentR d σ R θ) (tangentTheta d σ R θ)=0 := by
  rw [endR_derivs d σ R θ hR hb,endTheta_derivs]
  unfold dot3
  ring

theorem frame_theta_nonzero (σ R θ : ℝ) (hb : |eta d| < R^2) :
    0 < dot3 (tangentTheta d σ R θ) (tangentTheta d σ R θ) := by
  rw [endTheta_derivs]
  unfold dot3
  have H : 0 < endρ d R := Real.sqrt_pos.2 (by linarith [neg_abs_le (eta d)])
  have he : 0*0+(-endρ d R*Real.sin θ)*(-endρ d R*Real.sin θ)+
      (endρ d R*Real.cos θ)*(endρ d R*Real.cos θ)=(endρ d R)^2 := by
    linear_combination (endρ d R)^2*Real.sin_sq_add_cos_sq θ
  change 0 < 0*0+(-endρ d R*Real.sin θ)*(-endρ d R*Real.sin θ)+
      (endρ d R*Real.cos θ)*(endρ d R*Real.cos θ)
  rw [he]
  positivity

theorem frame_radial_outward (σ R θ : ℝ) (hσ : σ^2=1) (hR : 0 < R) (hb : |eta d| < R^2) :
    dot3 (endX d σ R,endY d R θ,endZ d R θ) (tangentR d σ R θ)=R := by
  rw [endR_derivs d σ R θ hR hb]
  unfold dot3 endX endY endZ
  have hp : 0 < Real.sqrt ((R^2-eta d)/2) :=
    Real.sqrt_pos.2 (by linarith [le_abs_self (eta d)])
  have hq : 0 < endρ d R := Real.sqrt_pos.2 (by linarith [neg_abs_le (eta d)])
  field_simp [hp.ne',hq.ne']
  rw [hσ]
  linarith [Real.sin_sq_add_cos_sq θ]

end
end MultiplicationBudget.ARealIndex.Sphere
