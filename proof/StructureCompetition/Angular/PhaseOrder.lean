module

public import StructureCompetition.Angular.LinearLift

/-! An oriented real-linear factor turns strictly in its assigned direction on every half-circle. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {a : ℂ} {s t u : ℝ}

def cross (z w : ℂ) := z.re*w.im-z.im*w.re

theorem cross_ray (s t : ℝ) : cross (ray s) (ray t)=sin (t-s) := by
  rw [cross,ray_re,ray_im,ray_im,ray_re,sin_sub]
  ring

theorem cross_factor (a z w : ℂ) :
    cross (factor a z) (factor a w)=a.im*cross z w := by
  rw [cross,cross,factor_real,factor_imag,factor_imag,factor_real]
  ring

theorem cross_scale (r s : ℝ) (z w : ℂ) : cross (r • z) (s • w)=r*s*cross z w := by
  rw [cross,cross,Complex.real_smul,Complex.real_smul,Complex.re_ofReal_mul,
    Complex.im_ofReal_mul,Complex.im_ofReal_mul,Complex.re_ofReal_mul]
  ring

theorem cross_directed {z w : ℂ} (hz : directed z s) (hw : directed w t) :
    cross z w=‖z‖*‖w‖*sin (t-s) := by
  conv_lhs => rw [show z=‖z‖ • ray s from hz,show w=‖w‖ • ray t from hw]
  rw [cross_scale,cross_ray]

theorem linear_separate (ha : a.im≠0) (hs : s<t) (ht : t≤s+π) :
    linearPhase a s≠linearPhase a t := by
  rcases ht.eq_or_lt with rfl|ht
  · rw [linear_half]
    exact fun he => (mul_ne_zero (show (orientation a:ℝ)≠0 from by
      rcases orientation_sign a with h|h <;> simp [h]) pi_pos.ne') (by linarith only [he])
  intro he
  have hh := cross_directed (linear_directed a s) (linear_directed a t)
  rw [cross_factor,cross_ray,he,sub_self,sin_zero,mul_zero] at hh
  exact mul_ne_zero ha (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hs) (by linarith only [ht])).ne' hh

theorem linear_injective (ha : a.im≠0) (s : ℝ) :
    InjOn (linearPhase a) (Icc s (s+π)) := by
  intro x hx y hy he
  rcases lt_trichotomy x y with h|h|h
  · exact (linear_separate ha h (by linarith only [hx.1,hy.2]) he).elim
  · exact h
  exact (linear_separate ha h (by linarith only [hy.1,hx.2]) he.symm).elim

theorem linear_movement (ha : a.im≠0) (hs : s<t) (ht : t<s+π) :
    (orientation a=1 ∧ linearPhase a t-linearPhase a s∈Ioo 0 π) ∨
    (orientation a= -1 ∧ linearPhase a t-linearPhase a s∈Ioo (-π) 0) := by
  have h : Continuous (linearPhase a) := continuous_iff_continuousAt.mpr
    (fun u => (linear_analytic ha u).continuousAt)
  have hi := linear_injective ha s
  have hl := hs.trans ht
  have hm : t∈Icc s (s+π) := ⟨hs.le,ht.le⟩
  have hh := linear_half a s
  rcases orientation_sign a with he|he
  · rw [he,Int.cast_one,one_mul] at hh
    have hv := ContinuousOn.strictMonoOn_of_injOn_Icc hl.le
      (by linarith only [hh,pi_pos]) h.continuousOn hi
    exact Or.inl ⟨he,sub_pos.mpr (hv (left_mem_Icc.mpr hl.le) hm hs),
      by linarith only [hh,hv hm (right_mem_Icc.mpr hl.le) ht]⟩
  rw [he,Int.cast_neg,Int.cast_one,neg_one_mul] at hh
  have hv := ContinuousOn.strictAntiOn_of_injOn_Icc hl.le
    (by linarith only [hh,pi_pos]) h.continuousOn hi
  exact Or.inr ⟨he,by linarith only [hh,hv hm (right_mem_Icc.mpr hl.le) ht],
    sub_neg.mpr (hv (left_mem_Icc.mpr hl.le) hm hs)⟩

end
end StructureCompetition.Angular
