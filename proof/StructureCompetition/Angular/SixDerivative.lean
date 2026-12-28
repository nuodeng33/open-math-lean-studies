module

public import StructureCompetition.Angular.ChartDerivative

/-! Differentiating both coordinates in the affine chart yields the exact sextic determinant. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

def sixP (t : ℝ) := t^6+10*t^5-2*t^4-2*t^2-10*t+1
def sixV (t : ℝ) := t^2*(1-t^2)
def sixDP (t : ℝ) := 6*t^5+50*t^4-8*t^3-4*t-10
def sixDV (t : ℝ) := 2*t-4*t^3
def sixDet (t : ℝ) := sixP t*sixDV t-sixDP t*sixV t

theorem chart_re (η t : ℝ) : (sextic η (chartPoint t)).re=sixP t := by
  simp [sextic_real,chartPoint,sixReal,sixP]

theorem chart_im (η t : ℝ) : (sextic η (chartPoint t)).im=η*sixV t := by
  simp [sextic_imag,chartPoint,sixImag,sixV]

theorem chart_dP (η t : ℝ) :
    HasDerivAt (fun s => (sextic η (chartPoint s)).re) (sixDP t) t := by
  simp only [chart_re,sixP]
  have hd := hasDerivAt_id' t
  have hh := (((((hd.fun_pow 6).add ((hd.fun_pow 5).const_mul 10)).sub
    ((hd.fun_pow 4).const_mul 2)).sub ((hd.fun_pow 2).const_mul 2)).sub
      (hd.const_mul 10)).add_const 1
  convert hh using 1
  simp only [sixDP]
  norm_num
  ring

theorem chart_dV (η t : ℝ) :
    HasDerivAt (fun s => (sextic η (chartPoint s)).im) (η*sixDV t) t := by
  simp only [chart_im,sixV]
  have hd := (hasDerivAt_id' t).fun_pow 2
  convert (hd.fun_mul (hd.const_sub 1)).const_mul η using 1
  simp only [sixDV]
  norm_num
  left
  ring

theorem SixLift.determinant {φ : ℝ → ℝ} {η : ℝ} (h : SixLift η φ) (t : ℝ) :
    ‖sextic η (chartPoint t)‖^2*(deriv φ (arctan t)*(1/(1+t^2)))=η*sixDet t := by
  have he := ((h.analytic (arctan t)).differentiableAt.hasDerivAt).comp t
    (hasDerivAt_arctan t)
  have hh := phase_derivative (w := fun s => sextic η (chartPoint s))
    (φ := φ ∘ arctan) (chart_directed h.toLift (sextic_planar η))
    (chart_dP η t) (chart_dV η t) he
  rw [chart_re,chart_im] at hh
  rw [hh,sixDet]
  ring

def ratioDiff (t : ℝ) := t-1/t
def turnCubic (u : ℝ) := u^3+4*u^2-2*u+2

theorem determinant_identity {t : ℝ} (ht : t≠0) :
    sixDet t=2*t^5*(ratioDiff t+1)*turnCubic (ratioDiff t) := by
  unfold sixDet sixP sixV sixDP sixDV turnCubic ratioDiff
  field_simp
  ring

end
end StructureCompetition.Angular
