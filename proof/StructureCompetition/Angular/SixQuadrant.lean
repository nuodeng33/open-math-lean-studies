module

public import StructureCompetition.Angular.HalfArc

/-! The sextic traverses both half-circle interiors without leaving them and reaches angle 2π at the vertical axis. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

structure SixLift (η : ℝ) (φ : ℝ → ℝ) : Prop extends Lift (sextic η) φ 0 where
  positive : 0<η
  start : φ 0=0

variable {φ : ℝ → ℝ} {η t : ℝ}

theorem six_exists (hη : 0<η) : ∃ φ, SixLift η φ := by
  obtain ⟨φ,ν,hv,h₀⟩ := sextic_lift hη
  obtain rfl := sextic_winding hv h₀
  exact ⟨φ,hv,hη,h₀⟩

theorem SixLift.upper (h : SixLift η φ) (t : ℝ) (ht : t∈Ioo 0 (π/4)) :
    0<sin (φ t) :=
  (six_signs h.positive h.toLift ⟨ht.1,by linarith only [ht.2,pi_pos]⟩).1 ht.2

theorem SixLift.lower (h : SixLift η φ) (t : ℝ) (ht : t∈Ioo (π/4) (π/2)) :
    0<sin (φ t-π) := by
  rw [sin_sub_pi,neg_pos]
  exact (six_signs h.positive h.toLift ⟨by linarith only [ht.1,pi_pos],ht.2⟩).2 ht.1

theorem SixLift.first (h : SixLift η φ) (ht : t∈Ioo 0 (π/4)) : φ t∈Ioo 0 π :=
  half_arc h.continuous h.start h.upper ht

theorem SixLift.diagonal (h : SixLift η φ) : φ (π/4)=π := by
  have hp := norm_pos_iff.mpr (h.regular (π/4))
  obtain ⟨hi,hr⟩ := six_diagonal η
  rw [(h.value _).im] at hi
  rw [(h.value _).re] at hr
  exact half_endpoint h.continuous h.start (by positivity) h.upper
    ((mul_eq_zero.mp hi).resolve_left hp.ne') (neg_of_mul_neg_right hr hp.le)

theorem SixLift.second (h : SixLift η φ) (ht : t∈Ioo (π/4) (π/2)) :
    φ t∈Ioo π (2*π) := by
  have hs := half_arc (h.continuous.sub continuous_const) (sub_eq_zero.mpr h.diagonal)
    h.lower ht
  exact ⟨sub_pos.mp hs.1,by linarith only [show φ t-π<π from hs.2]⟩

theorem SixLift.vertical (h : SixLift η φ) : φ (π/2)=2*π := by
  have he : sextic η (ray (π/2))=1 := by
    simpa only [zero_add,sextic_horizontal,map_one] using sextic_symmetry η 0
  have hi := (h.value (π/2)).im
  have hr := (h.value (π/2)).re
  rw [he,Complex.one_im,norm_one,one_mul] at hi
  rw [he,Complex.one_re,norm_one,one_mul] at hr
  have ht := half_endpoint (h.continuous.sub continuous_const) (sub_eq_zero.mpr h.diagonal)
    (by linarith only [pi_pos] : π/4<π/2) h.lower (by
      change sin (φ (π/2)-π)=0
      rw [sin_sub_pi,←hi,neg_zero]) (by
      change cos (φ (π/2)-π)<0
      rw [cos_sub_pi,←hr];norm_num)
  change φ (π/2)-π=π at ht
  linarith only [ht]

theorem SixLift.reflect (h : SixLift η φ) (t : ℝ) : φ (t+π/2)=2*π-φ t := by
  rw [sextic_reflect h.toLift h.start,h.vertical]

end
end StructureCompetition.Angular
