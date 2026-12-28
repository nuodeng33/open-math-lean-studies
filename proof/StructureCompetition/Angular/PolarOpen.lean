module

public import StructureCompetition.Angular.PolarLift

/-! Exact local-openness criterion off the origin, expressed by either crossings or strict local extrema. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {d : ℕ} {f : ℂ → ℂ} {φ : ℝ → ℝ} {ν : ℤ} {t s : ℝ}

variable {z : ℂ}

theorem MapData.open_lift (h : MapData d f φ ν) (hz : z≠0) (hv : directed z t)
    (ho : z∈openLocus f) : Crossing φ t := by
  intro V hV
  let J := Metric.ball (φ t) π
  let U := angleAt t ⁻¹' (V∩φ ⁻¹' J)
  have hU : U∈𝓝 z := by
    apply (hv.angle_at hz).preimage_mem_nhds
    rw [hv.angle_eq hz]
    exact inter_mem hV (h.continuous.continuousAt (Metric.ball_mem_nhds _ pi_pos))
  have hh := (h.open_iff z).mp ho U hU
  let w := fun s => ‖f z‖ • ray s
  have hw : Continuous w := (continuous_const (y := ‖f z‖)).smul ray_continuous
  have he : w (φ t)=f z := Eq.symm (h.output hv)
  have hi : w ⁻¹' (f '' U)∈𝓝 (φ t) :=
    hw.continuousAt.preimage_mem_nhds (by rw [he];exact hh)
  apply Filter.mem_of_superset (inter_mem hi (Metric.ball_mem_nhds (φ t) pi_pos))
  rintro s ⟨⟨p,⟨hp,hp'⟩,eq⟩,hs⟩
  have hq := h.output (angle_directed t p)
  rw [eq] at hq
  have hn := norm_pos_iff.mpr (h.nonzero hz)
  refine ⟨angleAt t p,hp,ray_period_inj (hq.eq (positive_directed hn s) (ray_scale_ne hn s)) ?_⟩
  have hh : dist (φ (angleAt t p)) (φ t)<π := hp'
  rw [Metric.mem_ball] at hs
  rw [←Real.dist_eq]
  linarith only [hh,hs,dist_triangle_right (φ (angleAt t p)) s (φ t)]

theorem MapData.nonzero_open (h : MapData d f φ ν) (hz : z≠0) (hv : directed z t) :
    z∈openLocus f ↔ Crossing φ t := ⟨h.open_lift hz hv,h.lift_open hz hv⟩

theorem MapData.regular_open (h : MapData d f φ ν) (hz : z≠0) :
    z∈openLocus f → z∈robustLocus f := by
  have hv : directed z z.arg := (ray_arg z).symm
  intro ho
  have hh := (h.nonzero_open hz hv).mp ho
  have he : angleAt z.arg ⁻¹' {t | Crossing φ t}∈𝓝 z :=
    (hv.angle_at hz).preimage_mem_nhds (by rw [hv.angle_eq hz];exact h.crossing_open.mem_nhds hh)
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (inter_mem he (isOpen_ne_fun continuous_id
    (continuous_const (y := (0:ℂ))) |>.mem_nhds hz))
  rintro p ⟨hp,hn⟩
  exact h.lift_open hn (angle_directed _ _) hp

theorem MapData.positive_ray (h : MapData d f φ ν) {r : ℝ} (hr : 0<r) (t : ℝ) :
    r • ray t∈openLocus f ↔ ¬StrictTurn φ t := by
  rw [h.nonzero_open (ray_scale_ne hr t) (positive_directed hr t),crossing_iff h.continuous,h.turns]

end
end StructureCompetition.Angular
