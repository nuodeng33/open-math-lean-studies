module

public import StructureCompetition.Angular.Planar

/-! Properness is equivalent to nonvanishing on every direction, with a uniform radial lower bound. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {d : ℕ} {f : ℂ → ℂ}

def RegularRays (f : ℂ → ℂ) := ∀ t, f (ray t)≠0

theorem Planar.origin (h : Planar d f) (hd : 0<d) : f 0=0 := (h.homogeneous hd).vertex

theorem Planar.polar (h : Planar d f) (z : ℂ) :
    f z=‖z‖^d • f (ray z.arg) := by rw [←h.scale,ray_arg]

theorem Planar.polar_norm (h : Planar d f) (z : ℂ) :
    ‖f z‖=‖z‖^d*‖f (ray z.arg)‖ := by
  conv_lhs => rw [h.polar z]
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤‖z‖^d)]

theorem Planar.uniform_radius (h : Planar d f) (hr : RegularRays f) :
    ∃ a : ℝ, 0<a ∧ ∀ z, ‖z‖^d*a≤‖f z‖ := by
  have hn (z : ℂ) (hz : z∈Metric.sphere 0 1) : 0<‖f z‖ := by
    rw [Metric.mem_sphere,dist_zero_right] at hz
    exact norm_pos_iff.mpr (by simpa only [ray_unit hz] using hr z.arg)
  obtain ⟨a,ha,hb⟩ := (isCompact_sphere (0:ℂ) 1).exists_forall_le'
    h.continuous.norm.continuousOn hn
  refine ⟨a,ha,fun z => ?_⟩
  rw [h.polar_norm]
  exact mul_le_mul_of_nonneg_left (hb _ (by rw [Metric.mem_sphere,dist_zero_right,ray_norm]))
    (by positivity)

theorem Planar.nonzero (h : Planar d f) (hr : RegularRays f) {z : ℂ} (hz : z≠0) :
    f z≠0 := by
  rw [h.polar]
  exact smul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hz)) (hr z.arg)

theorem Planar.proper_iff (h : Planar d f) (hd : 0<d) :
    IsProperMap f ↔ RegularRays f := by
  constructor
  · intro hp t ht
    obtain ⟨M,hm⟩ := (hp.isCompact_preimage (isCompact_singleton (x := (0:ℂ)))).isBounded.exists_norm_le
    have hv : |M|+1>M := by linarith only [le_abs_self M]
    have hx : (|M|+1) • ray t∈f ⁻¹' {(0:ℂ)} := by
      rw [mem_preimage,mem_singleton_iff,h.scale,ht,smul_zero]
    have hh := hm _ hx
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0< |M|+1),ray_norm,mul_one] at hh
    exact hv.not_ge hh
  intro hr
  obtain ⟨a,ha,hb⟩ := h.uniform_radius hr
  refine isProperMap_iff_tendsto_cocompact.mpr ⟨h.continuous,?_⟩
  rw [←Metric.cobounded_eq_cocompact (α := ℂ),←tendsto_norm_atTop_iff_cobounded]
  exact tendsto_atTop_mono hb (((tendsto_pow_atTop hd.ne').comp
    tendsto_norm_cobounded_atTop).atTop_mul_const ha)

end
end StructureCompetition.Angular
