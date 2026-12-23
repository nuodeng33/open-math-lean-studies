module

public import StructureCompetition.Angular.Sextic

/-! Normalize the sextic lift at the horizontal ray and exploit its reflection symmetry. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

open scoped ComplexConjugate
variable {η : ℝ} {f : ℂ → ℂ} {φ : ℝ → ℝ} {ν : ℤ} {z : ℂ} {t : ℝ}

theorem ray_opposite (t : ℝ) : ray (-t)=conj (ray t) := by
  apply Complex.ext
  · rw [Complex.conj_re,ray_re,ray_re,cos_neg]
  rw [Complex.conj_im,ray_im,ray_im,sin_neg]

theorem directed.conjugate (h : directed z t) : directed (conj z) (-t) := by
  rw [directed,RCLike.norm_conj,ray_opposite,Complex.real_smul]
  rw [directed,Complex.real_smul] at h
  exact (congrArg (starRingEnd ℂ) h).trans (by rw [map_mul,Complex.conj_ofReal])

theorem directed.shift {s : ℝ} (h : directed z t) (he : ray s=ray t) : directed z s := by
  rw [directed,he]
  exact h

theorem Lift.normalized (h : Lift f φ ν) (hv : f (ray 0)=1) :
    Lift f (fun t => φ t-φ 0) ν := by
  have hh := h.value 0
  rw [hv] at hh
  have he : ray (φ 0)=1 := hh.eq (by rw [←ray_zero];exact directed_ray 0) one_ne_zero |>.trans
    ray_zero
  refine ⟨h.regular,fun t => (h.analytic t).fun_sub analyticAt_const,?_,?_⟩
  · intro t
    apply (h.value t).shift
    apply mul_right_cancel₀ (ray_ne (φ 0))
    rw [←ray_add,sub_add_cancel,he,mul_one]
  intro t
  rw [h.half]
  ring

theorem sextic_horizontal (η : ℝ) : sextic η (ray 0)=1 := by
  simp [ray_zero,sextic,sixReal,sixImag]

theorem sextic_lift (hη : 0<η) :
    ∃ φ ν, Lift (sextic η) φ ν ∧ φ 0=0 := by
  obtain ⟨φ,p,q,_,hv⟩ := (sextic_planar η).lift (sextic_regular hη)
  exact ⟨_,_,hv.normalized (sextic_horizontal η),sub_self _⟩

theorem sextic_reflect (h : Lift (sextic η) φ ν) (h₀ : φ 0=0) (t : ℝ) :
    φ (t+π/2)=φ (π/2)-φ t := by
  have he : IsLocallyConstant (fun t => φ (t+π/2)+φ t) := by
    apply constant_ray (Continuous.add (h.continuous.comp
      (continuous_id.add continuous_const)) h.continuous)
    intro s
    have hh := h.value (s+π/2)
    rw [sextic_symmetry] at hh
    have hn : conj (sextic η (ray s))≠0 := by rw [map_ne_zero_iff _ (starRingEnd ℂ).injective];exact h.regular s
    have hr := hh.eq (h.value s).conjugate hn
    change ray (φ (s+π/2)+φ s)=1
    rw [ray_add,hr,←ray_add,neg_add_cancel,ray_zero]
  have hh := he.apply_eq_of_preconnectedSpace t 0
  rw [zero_add,h₀] at hh
  linarith only [hh]

theorem sextic_winding (h : Lift (sextic η) φ ν) (h₀ : φ 0=0) : ν=0 := by
  have hh := sextic_reflect h h₀ (π/2)
  rw [show π/2+π/2=0+π by ring,h.half,h₀,zero_add,sub_self] at hh
  exact_mod_cast (mul_eq_zero.mp hh).resolve_right pi_pos.ne'

end
end StructureCompetition.Angular
