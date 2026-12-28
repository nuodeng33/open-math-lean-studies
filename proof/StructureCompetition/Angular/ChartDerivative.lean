module

public import StructureCompetition.Angular.SixSurjective
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! The determinant formula for the derivative of an angle, obtained by differentiating a vanishing cross product. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {w : ℝ → ℂ} {a b t c : ℝ} {φ : ℝ → ℝ}

theorem phase_derivative (h : ∀ t, directed (w t) (φ t))
    (hr : HasDerivAt (fun s => (w s).re) a t)
    (hi : HasDerivAt (fun s => (w s).im) b t) (hp : HasDerivAt φ c t) :
    ‖w t‖^2*c=(w t).re*b-(w t).im*a := by
  have hz (s : ℝ) : (w s).re*sin (φ s)-(w s).im*cos (φ s)=0 := by
    rw [(h s).re,(h s).im]
    ring
  have hd := (hr.fun_mul hp.sin).sub (hi.fun_mul hp.cos)
  have hh := hd.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall hz))
  rw [(h t).re,(h t).im] at hh ⊢
  linear_combination ‖w t‖*hh-‖w t‖^2*c*(sin_sq_add_cos_sq (φ t))

def chartPoint (t : ℝ) : ℂ := 1+t*Complex.I

theorem chart_ray (t : ℝ) :
    chartPoint t=Real.sqrt (1+t^2) • ray (arctan t) := by
  have hp : Real.sqrt (1+t^2)≠0 := ne_of_gt (by positivity)
  apply Complex.ext
  · simp only [chartPoint,Complex.add_re,Complex.one_re,Complex.re_ofReal_mul,
      Complex.I_re,mul_zero,add_zero,Complex.real_smul,ray_re,cos_arctan]
    exact (mul_div_cancel₀ _ hp).symm
  simp only [chartPoint,Complex.add_im,Complex.one_im,Complex.im_ofReal_mul,
    Complex.I_im,mul_one,zero_add,Complex.real_smul,ray_im,sin_arctan]
  exact (mul_div_cancel₀ _ hp).symm

theorem chart_ne (t : ℝ) : chartPoint t≠0 := by
  rw [chart_ray]
  exact ray_scale_ne (by positivity) _

theorem chart_directed {f : ℂ → ℂ} {ν : ℤ} {d : ℕ} (h : Lift f φ ν) (hf : Planar d f)
    (t : ℝ) : directed (f (chartPoint t)) (φ (arctan t)) := by
  rw [chart_ray,hf.scale]
  exact (h.value _).scale (by positivity)

end
end StructureCompetition.Angular
