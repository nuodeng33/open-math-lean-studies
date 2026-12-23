module

public import StructureCompetition.Angular.PolarOpen

/-! Local openness at the origin and the precise nonzero image of both restrictions. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {d : ℕ} {f : ℂ → ℂ} {φ : ℝ → ℝ} {ν : ℤ} {t s : ℝ}

variable {z : ℂ} {r : ℝ}

def excluded (φ : ℝ → ℝ) := {z : ℂ | ∃ t, StrictTurn φ t ∧ ∃ r : ℝ, 0<r ∧ z=r • ray t}

theorem MapData.origin_open (h : MapData d f φ ν) : (0:ℂ)∈openLocus f := by
  rw [h.open_iff,h.form.origin h.degree]
  intro U hu
  obtain ⟨a,ha,hb⟩ := h.form.uniform_radius h.regular
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hu
  refine Metric.mem_nhds_iff.mpr ⟨ε^d*a,by positivity,?_⟩
  intro y hy
  rw [Metric.mem_ball,dist_zero_right] at hy
  obtain ⟨p,rfl⟩ := h.onto y
  refine ⟨p,he ?_,rfl⟩
  rw [Metric.mem_ball,dist_zero_right]
  exact lt_of_pow_lt_pow_left₀ d hε.le ((mul_lt_mul_iff_left₀ ha).mp ((hb p).trans_lt hy))

theorem MapData.open_locus (h : MapData d f φ ν) : openLocus f=(excluded φ)ᶜ := by
  ext z
  constructor
  · rintro hz ⟨t,ht,r,hr,rfl⟩
    exact (h.positive_ray hr t).mp hz ht
  intro hx
  by_cases hz : z=0
  · rw [hz];exact h.origin_open
  have hn := norm_pos_iff.mpr hz
  rw [←ray_arg z,h.positive_ray hn]
  exact fun ht => hx ⟨_,ht,_,hn,(ray_arg _).symm⟩

theorem MapData.off_vertex (h : MapData d f φ ν) (hz : z≠0) :
    (z∈stableCore f ↔ z∈openLocus f) ∧ (z∈robustLocus f ↔ z∈openLocus f) :=
  ⟨⟨fun hs => stableCore_subset_openLocus _ hs,
     fun ho => robustLocus_subset_stableCore _ (h.regular_open hz ho)⟩,
   ⟨fun hr => robustLocus_subset_openLocus _ hr,h.regular_open hz⟩⟩

theorem MapData.hit_direction (h : MapData d f φ ν) (hz : z≠0) (hv : directed z t) :
    z∈f '' stableCore f ↔ ray t∈openDirections φ := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    have hn : p≠0 := fun he => hz (he.symm ▸ h.form.origin h.degree)
    have he := h.open_lift hn (show directed p p.arg from (ray_arg _).symm)
      (stableCore_subset_openLocus _ hp)
    exact ⟨_,⟨_,he,rfl⟩,(h.at_angle h.form p).eq hv hz⟩
  rintro ⟨_,⟨s,hs,rfl⟩,he⟩
  have hr : 0<liftRadius d f s ‖z‖ := by
    have := norm_pos_iff.mpr hz
    have := norm_pos_iff.mpr (h.regular s)
    unfold liftRadius
    positivity
  have hv' := (h.off_vertex (ray_scale_ne hr s)).1.mpr
    (h.lift_open (ray_scale_ne hr s) (positive_directed hr s) hs)
  exact ⟨_,hv',(h.realize h.form h.degree s (norm_nonneg z)).trans (by rw [he];exact Eq.symm hv)⟩

end
end StructureCompetition.Angular
