module

public import ARealIndex.SphereCoords

@[expose] public section

namespace MultiplicationBudget.ARealIndex.Sphere
open AQuadric
noncomputable section

variable (d : Input ℝ)

def alpha (z : ℝ) : ℝ := Real.sqrt ((1-eta d*z^2)/2)
def beta0 (z : ℝ) : ℝ := Real.sqrt ((1+eta d*z^2)/2)
def beta (z : ℝ) : ℝ := beta0 d z/Real.sqrt |d.T|

def normU (σ c z : ℝ) : ℝ := invU (σ*alpha d z) (beta0 d z*c)
def normW (σ c z : ℝ) : ℝ := invW d (σ*alpha d z) (beta0 d z*c)
def normL (s z : ℝ) : ℝ := beta d z*s+center d*z

def sphereF (σ θ z : ℝ) : ℝ :=
  d.homogeneous (normU d σ (Real.cos θ) z) (normW d σ (Real.cos θ) z) (normL d (Real.sin θ) z) z

def endPotential (σ R θ : ℝ) : ℝ :=
  d.potential (invU (endX d σ R) (endY d R θ))
    (invW d (endX d σ R) (endY d R θ)) (invL d (endZ d R θ))

theorem alpha_inv (R : ℝ) (hR : 0 < R) (h : |eta d| < R^2) :
    alpha d (1/R) = Real.sqrt ((R^2-eta d)/2)/R := by
  unfold alpha
  rw [show (1-eta d*(1/R)^2)/2 = ((R^2-eta d)/2)/R^2 by field_simp]
  rw [Real.sqrt_div (by linarith [le_abs_self (eta d)]) _,Real.sqrt_sq hR.le]

theorem beta_inv (R : ℝ) (hR : 0 < R) (h : |eta d| < R^2) :
    beta0 d (1/R) = endρ d R/R := by
  unfold beta0 endρ
  rw [show (1+eta d*(1/R)^2)/2 = ((R^2+eta d)/2)/R^2 by field_simp]
  rw [Real.sqrt_div (by linarith [neg_abs_le (eta d)]) _,Real.sqrt_sq hR.le]

theorem normalized_coordinates (σ R θ : ℝ) (hR : 0 < R) (h : |eta d| < R^2) :
    normU d σ (Real.cos θ) (1/R) = invU (endX d σ R) (endY d R θ)/R ∧
    normW d σ (Real.cos θ) (1/R) = invW d (endX d σ R) (endY d R θ)/R ∧
    normL d (Real.sin θ) (1/R) = invL d (endZ d R θ)/R := by
  have ha := alpha_inv d R hR h
  have hb := beta_inv d R hR h
  constructor
  · unfold normU invU endX endY
    rw [ha,hb]
    ring
  constructor
  · unfold normW invW endX endY
    rw [ha,hb]
    split <;> ring
  · unfold normL beta invL endZ
    rw [hb]
    ring

theorem normalized_potential (σ R θ : ℝ) (hR : 0 < R) (h : |eta d| < R^2) :
    sphereF d σ θ (1/R) = (1/R)^4*endPotential d σ R θ := by
  obtain ⟨hu,hw,hl⟩ := normalized_coordinates d σ R θ hR h
  unfold sphereF endPotential
  rw [hu,hw,hl]
  convert (d.homogenizes _ _ _ (1/R) (div_ne_zero one_ne_zero hR.ne')).1 using 1
 
  field_simp

theorem normalized_projective (ht : d.T ≠ 0) (σ R θ : ℝ) (hσ : σ^2=1)
    (hR : 0 < R) (h : |eta d| < R^2) :
    d.projective (normU d σ (Real.cos θ) (1/R)) (normW d σ (Real.cos θ) (1/R))
      (normL d (Real.sin θ) (1/R)) (1/R)=0 := by
  obtain ⟨hu,hw,hl⟩ := normalized_coordinates d σ R θ hR h
  rw [hu,hw,hl]
  have hh := (d.homogenizes (invU (endX d σ R) (endY d R θ)/R)
    (invW d (endX d σ R) (endY d R θ)/R) (invL d (endZ d R θ)/R)
    (1/R) (div_ne_zero one_ne_zero hR.ne')).2
  rw [hh]
  have H := end_on_surface d ht σ R θ hσ h
  have hcancel (a : ℝ) : a/R/(1/R)=a := by field_simp
  rw [hcancel,hcancel,hcancel,H,mul_zero]

end
end MultiplicationBudget.ARealIndex.Sphere
