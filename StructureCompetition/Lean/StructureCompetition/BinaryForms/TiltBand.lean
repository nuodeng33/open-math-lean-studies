module

public import StructureCompetition.BinaryForms.TiltTerm

/-! Two-sided estimates on the entire tilted band via a maximum point and one extracted coefficient. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d j k : ℕ} {A : ℕ → ℂ} {P : ℝ[X]} {s : ℝ} {z : ℂ}

theorem Dominant.band_upper (g : Dominant d A k) (ha : FourierData d P A)
    (hd : 0<d) (hb : Balanced d P) (hs : s∈Ioo (0:ℝ) 1)
    (hu : s≤relativeMode d k) (hz : ‖z‖=1) :
    ‖(criticalModes d A).eval (radiusPoint z (tiltRadius s))‖≤
      (d+1:ℝ)^2*tiltRadius s^k := by
  rw [criticalModes_value]
  refine (norm_sum_le _ _).trans ?_
  have hw := radius_norm z hz (tilt_positive hs)
  refine le_trans (b := ∑ _j∈Finset.range (d+1), (d+1:ℝ)*tiltRadius s^k) ?_ ?_
  · exact Finset.sum_le_sum (fun _ hj => g.tilt_term ha hd hb hs hu hw
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,sq,mul_assoc]

theorem extract_at_peak {r : ℝ} (hr : 0<r) (hj : j≤d) (A : ℕ → ℂ) :
    ∃ z : ℂ, ‖z‖=1 ∧ ‖circleProfile d A r j‖≤
      ‖(criticalModes d A).eval (radiusPoint z r)‖ := by
  have ne : (Metric.sphere (0:ℂ) r).Nonempty :=
    ⟨radiusPoint 1 r,by rw [Metric.mem_sphere,dist_zero_right,radius_norm 1 norm_one hr]⟩
  obtain ⟨w,hw,hmax⟩ := (isCompact_sphere (0:ℂ) r).exists_isMaxOn ne
    (criticalModes d A).continuous.norm.continuousOn
  rw [Metric.mem_sphere,dist_zero_right] at hw
  refine ⟨cis w.arg,circle_norm _,?_⟩
  rw [radiusPoint,←hw,show ↑‖w‖*cis w.arg=w from Complex.norm_mul_exp_arg_mul_I _]
  apply radial_extract A hj
  · intro u hu
    exact hmax (show u∈Metric.sphere (0:ℂ) r by rw [Metric.mem_sphere,dist_zero_right,hu,hw])
  exact hw.symm ▸ hr

theorem Dominant.band_lower (g : Dominant d A k) (ha : FourierData d P A)
    (hd : 0<d) (hb : Balanced d P) (hs : s∈Ioo (0:ℝ) 1)
    (hp : 0<relativeMode d k) :
    ∃ z : ℂ, ‖z‖=1 ∧ relativeMode d k/(2*(d+1))*tiltRadius s^k≤
      ‖(criticalModes d A).eval (radiusPoint z (tiltRadius s))‖ := by
  have hk : 2*k<d := by
    rw [relativeMode,mode,lt_div_iff₀ (by positivity),zero_mul] at hp
    exact_mod_cast sub_pos.mp hp
  obtain ⟨w,hw,he⟩ := extract_at_peak (tilt_positive hs) (show d-k≤d by omega) A
  rw [ha.circle_size hk (tilt_positive hs)] at he
  refine ⟨w,hw,le_trans ?_ he⟩
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (tilt_positive hs).le _)
  have hh := mul_le_mul_of_nonneg_right (g.amplitude_lower ha hd hb) hp.le
  rw [relativeMode] at hh ⊢
  field_simp at hh ⊢
  linarith only [hh]

end
end StructureCompetition.BinaryForms
