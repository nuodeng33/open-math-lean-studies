module

public import StructureCompetition.BinaryForms.LogChord

/-! A unit-circle root contributes a positive quadratic after the Cayley change of radial variable. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {z w : ℂ} {s b : ℝ}

def tiltRadius (s : ℝ) := (1-s)/(1+s)

theorem tilt_radius (hs : s∈Ioc (0:ℝ) 1) : tiltRadius s∈Ico (0:ℝ) 1 := by
  obtain ⟨hp,hl⟩ := hs
  unfold tiltRadius
  exact ⟨div_nonneg (sub_nonneg.mpr hl) (by positivity),
    (div_lt_one (by positivity)).mpr (by linarith only [hp])⟩

theorem scaled_distance (hz : ‖z‖=1) (hw : ‖w‖=1) (hs : 0<s) :
    ((1+s)*‖radiusPoint z (tiltRadius s)-w‖)^2=‖z-w‖^2+‖z+w‖^2*s^2 := by
  have h (v : ℂ) (hv : ‖v‖=1) : v.re*v.re+v.im*v.im=1 := by
    rw [←Complex.normSq_apply,←Complex.sq_norm,hv,one_pow]
  rw [mul_pow,radiusPoint,tiltRadius]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,
    Complex.add_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  field_simp
  linear_combination -2*s*(h z hz)+2*s*(h w hw)

theorem tilt_away (hz : ‖z‖=1) (hw : ‖w‖=1) (hs : s∈Ioc (0:ℝ) 1) :
    0<‖radiusPoint z (tiltRadius s)-w‖ := by
  apply norm_pos_iff.mpr
  rw [sub_ne_zero]
  intro he
  have ht := tilt_radius hs
  have hn := congrArg norm he
  rw [radiusPoint,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1,hz,hw,mul_one] at hn
  exact ht.2.ne hn

def rootLog (z w : ℂ) (s : ℝ) := log (1+s)+log ‖radiusPoint z (tiltRadius s)-w‖

theorem root_log_twice (hz : ‖z‖=1) (hw : ‖w‖=1) (hs : s∈Ioc (0:ℝ) 1) :
    log (‖z-w‖^2+‖z+w‖^2*s^2)=2*rootLog z w s := by
  have hp := hs.1
  rw [←scaled_distance hz hw hp,Real.log_pow,Real.log_mul (by positivity)
    (tilt_away hz hw hs).ne',rootLog]
  push_cast
  rfl

theorem root_chord (hz : ‖z‖=1) (hw : ‖w‖=1) (hb : b∈Ioo (0:ℝ) 1) :
    logChord b (rootLog z w) := by
  have hi : b∈Ioc (0:ℝ) 1 := ⟨hb.1,hb.2.le⟩
  have hl : b/4∈Ioc (0:ℝ) 1 :=
    ⟨by linarith only [hb.1],by linarith only [hb.2]⟩
  have hh := quadratic_chord (sq_nonneg ‖z-w‖) (sq_nonneg ‖z+w‖) hb
    (by rw [←scaled_distance hz hw hb.1];have := tilt_away hz hw hi; have := hb.1;positivity)
  simp only [logChord] at hh ⊢
  rw [root_log_twice hz hw hi,root_log_twice hz hw hl,
    root_log_twice hz hw (show (1:ℝ)∈Ioc 0 1 from ⟨zero_lt_one,le_rfl⟩)] at hh
  linarith only [hh]

end
end StructureCompetition.BinaryForms
