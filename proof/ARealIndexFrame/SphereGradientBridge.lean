module

public import ARealIndexFrame.SphereUnitFrame
public import ARealIndexFrame.SphereSeam

@[expose] public section

namespace MultiplicationBudget.ARealIndex.Sphere
open AQuadric Set
noncomputable section

variable (d : Input ℝ)

-- The orthogonal coordinate basis has circlewise constant Euclidean lengths.
theorem frame_lengths_const (σ R θ : ℝ) (hR : 0 < R) (hb : |eta d| < R^2) :
    len3 (tangentR d σ R θ)=len3 (tangentR d σ R 0) ∧
    len3 (tangentTheta d σ R θ)=len3 (tangentTheta d σ R 0) := by
  constructor
  · unfold len3
    apply congrArg Real.sqrt
    rw [endR_derivs d σ R θ hR hb,endR_derivs d σ R 0 hR hb]
    unfold dot3
    simp only [Real.cos_zero,Real.sin_zero,mul_zero,mul_one,add_zero]
    linear_combination (R/(2*endρ d R))^2*Real.sin_sq_add_cos_sq θ
  · unfold len3
    apply congrArg Real.sqrt
    rw [endTheta_derivs,endTheta_derivs]
    unfold dot3
    simp only [Real.cos_zero,Real.sin_zero,mul_zero,mul_one,zero_add,add_zero]
    linear_combination (endρ d R)^2*Real.sin_sq_add_cos_sq θ

def radialScale (σ R : ℝ) : ℝ := R^3/len3 (tangentR d σ R 0)
def tangentScale (σ R : ℝ) : ℝ := R^4/len3 (tangentTheta d σ R 0)

theorem circle_scale_pos (σ R : ℝ) (hσ : σ^2=1) (hR : 0 < R) (hb : |eta d| < R^2) :
    0 < radialScale d σ R ∧ 0 < tangentScale d σ R :=
  tangentGradient_scale_pos d σ R 0 hσ hR hb

theorem gradient_pairings (σ R θ : ℝ) (hσ : σ^2=1) (hR : 0 < R) (hb : |eta d| < R^2) :
    dot3 (tangentGradient d σ R θ) (tangentR d σ R θ)=deriv (fun r => endPotential d σ r θ) R ∧
    dot3 (tangentGradient d σ R θ) (tangentTheta d σ R θ)=deriv (endPotential d σ R) θ := by
  have hv := tangentR_norm_pos d σ R θ hσ hR hb
  have hw := frame_theta_nonzero d σ R θ hb
  have hvw := frame_orthogonal d σ R θ hR hb
  have hwv := (dot_comm (tangentTheta d σ R θ) (tangentR d σ R θ)).trans hvw
  unfold tangentGradient
  constructor
  · rw [dot_add_left,dot_scale_left,dot_scale_left,hwv,mul_zero,add_zero,div_mul_cancel₀ _ hv.ne']
  · rw [dot_add_left,dot_scale_left,dot_scale_left,hvw,mul_zero,zero_add,div_mul_cancel₀ _ hw.ne']

theorem unique_gradient_in_span (σ R θ a b : ℝ) (hσ : σ^2=1) (hR : 0 < R) (hb : |eta d| < R^2)
    (ha : dot3 (add3 (scale3 a (tangentR d σ R θ)) (scale3 b (tangentTheta d σ R θ)))
      (tangentR d σ R θ)=deriv (fun r => endPotential d σ r θ) R)
    (hbb : dot3 (add3 (scale3 a (tangentR d σ R θ)) (scale3 b (tangentTheta d σ R θ)))
      (tangentTheta d σ R θ)=deriv (endPotential d σ R) θ) :
    add3 (scale3 a (tangentR d σ R θ)) (scale3 b (tangentTheta d σ R θ))=tangentGradient d σ R θ := by
  have hv := tangentR_norm_pos d σ R θ hσ hR hb
  have hw := frame_theta_nonzero d σ R θ hb
  have hvw := frame_orthogonal d σ R θ hR hb
  have hwv := (dot_comm (tangentTheta d σ R θ) (tangentR d σ R θ)).trans hvw
  rw [dot_add_left,dot_scale_left,dot_scale_left,hwv,mul_zero,add_zero] at ha
  rw [dot_add_left,dot_scale_left,dot_scale_left,hvw,mul_zero,zero_add] at hbb
  have ha' := (eq_div_iff hv.ne').2 ha
  have hb' := (eq_div_iff hw.ne').2 hbb
  rw [ha',hb']
  rfl

def gradientDirection (σ R θ : ℝ) : ℝ × ℝ :=
  (dot3 (tangentGradient d σ R θ) (unit3 (tangentR d σ R θ)),
    dot3 (tangentGradient d σ R θ) (unit3 (tangentTheta d σ R θ)))

def normalizedDirection (σ R θ : ℝ) : ℝ × ℝ :=
  (radial (sphereF d σ) θ (1/R),dx (sphereF d σ) θ (1/R))

theorem gradientDirection_eq (σ R θ : ℝ) (hσ : σ^2=1) (hR : 0 < R) (hb : |eta d| < R^2) :
    gradientDirection d σ R θ =
      (radialScale d σ R*(normalizedDirection d σ R θ).1,
        tangentScale d σ R*(normalizedDirection d σ R θ).2) := by
  obtain ⟨h1,h2⟩ := tangentGradient_components d σ R θ hσ hR hb
  obtain ⟨l1,l2⟩ := frame_lengths_const d σ R θ hR hb
  unfold gradientDirection normalizedDirection radialScale tangentScale
  rw [h1,h2,l1,l2]

def positiveMix (p s : ℝ) : ℝ := (1-s)+s*p

theorem positiveMix_pos (p s : ℝ) (hp : 0 < p) (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    0 < positiveMix p s := by
  unfold positiveMix
  by_cases h : s=1
  · rw [h]; linarith
  · exact add_pos_of_pos_of_nonneg (sub_pos.mpr (lt_of_le_of_ne h₁ h)) (mul_nonneg h₀ hp.le)

def scaleHomotopy (σ R s θ : ℝ) : ℝ × ℝ :=
  (positiveMix (radialScale d σ R) s*(normalizedDirection d σ R θ).1,
    positiveMix (tangentScale d σ R) s*(normalizedDirection d σ R θ).2)

theorem scaleHomotopy_zero (σ R θ : ℝ) :
    scaleHomotopy d σ R 0 θ=normalizedDirection d σ R θ := by
  unfold scaleHomotopy positiveMix
  simp

theorem scaleHomotopy_one (σ R θ : ℝ) (hσ : σ^2=1) (hR : 0 < R) (hb : |eta d| < R^2) :
    scaleHomotopy d σ R 1 θ=gradientDirection d σ R θ := by
  rw [gradientDirection_eq d σ R θ hσ hR hb]
  unfold scaleHomotopy positiveMix
  simp

theorem scaleHomotopy_nonzero (σ R s θ : ℝ) (hσ : σ^2=1) (hR : 0 < R) (hb : |eta d| < R^2)
    (h₀ : 0 ≤ s) (h₁ : s ≤ 1) (hn : normalizedDirection d σ R θ ≠ (0,0)) :
    scaleHomotopy d σ R s θ ≠ (0,0) := by
  obtain ⟨hp,hq⟩ := circle_scale_pos d σ R hσ hR hb
  intro h
  have hfirst := congrArg Prod.fst h
  have hsecond := congrArg Prod.snd h
  change positiveMix (radialScale d σ R) s*(normalizedDirection d σ R θ).1=0 at hfirst
  change positiveMix (tangentScale d σ R) s*(normalizedDirection d σ R θ).2=0 at hsecond
  exact hn (Prod.ext ((mul_eq_zero.mp hfirst).resolve_left (positiveMix_pos _ _ hp h₀ h₁).ne')
    ((mul_eq_zero.mp hsecond).resolve_left (positiveMix_pos _ _ hq h₀ h₁).ne'))

-- Remaining former file statements reconstructed from their observed interfaces.
theorem scaleHomotopy_periodic (σ R s : ℝ) :
    Function.Periodic (scaleHomotopy d σ R s) (2*Real.pi) := by
  intro θ
  unfold scaleHomotopy normalizedDirection
  have ha := radial_periodic d σ (1/R) θ
  have hb := tangent_periodic d σ (1/R) θ
  dsimp only at ha hb ⊢
  rw [ha,hb]

end
end MultiplicationBudget.ARealIndex.Sphere
