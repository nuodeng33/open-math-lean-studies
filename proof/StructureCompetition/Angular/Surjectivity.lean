module

public import StructureCompetition.Angular.Sweep

/-! Surjectivity is an angular condition, forcing degree at least six when the winding number is zero. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {f : ℂ → ℂ} {φ : ℝ → ℝ} {ν : ℤ} {d : ℕ} {z : ℂ} {r t : ℝ}

theorem directed.scale (h : directed z t) (hr : 0≤r) : directed (r • z) t := by
  rw [directed,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,mul_smul]
  exact congrArg (fun w => r • w) h

theorem Lift.at_angle (h : Lift f φ ν) (hf : Planar d f) (z : ℂ) :
    directed (f z) (φ z.arg) := by
  rw [hf.polar]
  exact (h.value z.arg).scale (by positivity)

def liftRadius (d : ℕ) (f : ℂ → ℂ) (t : ℝ) (r : ℝ) :=
  (r/‖f (ray t)‖)^((d:ℝ)⁻¹)

theorem Lift.realize (h : Lift f φ ν) (hf : Planar d f) (hd : 0<d)
    (t : ℝ) (hr : 0≤r) :
    f (liftRadius d f t r • ray t)=r • ray (φ t) := by
  have hp := norm_pos_iff.mpr (h.regular t)
  rw [hf.scale,liftRadius,Real.rpow_inv_natCast_pow (by positivity) hd.ne']
  conv_lhs => rhs;rw [show f (ray t)=‖f (ray t)‖ • ray (φ t) from h.value t]
  rw [←mul_smul,div_mul_cancel₀ _ hp.ne']

theorem Lift.surjective_iff (h : Lift f φ ν) (hf : Planar d f) (hd : 0<d) :
    Function.Surjective f ↔ ∀ t, ray t∈ray '' Set.range φ := by
  constructor
  · intro hs t
    obtain ⟨z,hz⟩ := hs (ray t)
    have hv := h.at_angle hf z
    rw [hz] at hv
    exact ⟨_,Set.mem_range_self _,hv.eq (directed_ray t) (ray_ne _)⟩
  intro hs z
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := hs z.arg
  exact ⟨_,(h.realize hf hd t (norm_nonneg z)).trans (by rw [ht,ray_arg])⟩

theorem Lift.zero_winding_iff (h : Lift f φ 0) (hf : Planar d f) (hd : 0<d) :
    Function.Surjective f ↔ 2*π≤amplitude φ := by
  rw [h.surjective_iff hf hd,h.range,arc_closed_iff,amplitude]

theorem Lift.six_le (h : Lift f φ 0) (hf : Planar d f) (hd : 0<d)
    (hs : Function.Surjective f) : 6≤d ∧ Even d := by
  obtain ⟨m,rfl,hm⟩ := h.even_bound hf hd
  have he := ((h.zero_winding_iff hf hd).mp hs).trans_lt hm
  have hh : 2<m := by exact_mod_cast (mul_lt_mul_iff_left₀ pi_pos).mp he
  exact ⟨by omega,m,by omega⟩

end
end StructureCompetition.Angular
