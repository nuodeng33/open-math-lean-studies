module

public import StructureCompetition.Angular.TurnRoots

/-! The three maximal monotonicity intervals on the first quadrant, with an exact common minimum angle. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {φ : ℝ → ℝ} {η t : ℝ}

def bend := arctan golden

theorem bend_pos : 0<bend := arctan_pos.mpr golden_pos

theorem bend_lt : bend<π/4 := (arctan_lt_arctan_iff.mpr golden_bounds.2).trans_eq arctan_one

theorem bend_half : bend<π/2 := arctan_lt_pi_div_two _

theorem tan_chart (ht : t∈Ioo (0:ℝ) (π/2)) :
    arctan (tan t)=t ∧ 0<tan t := by
  have hh := arctan_tan (by linarith only [ht.1,pi_pos]) ht.2
  exact ⟨hh,arctan_pos.mp (ht.1.trans_eq hh.symm)⟩

theorem SixLift.intervals (h : SixLift η φ) :
    ∃ a∈Ioo (0:ℝ) bend, StrictMonoOn φ (Icc 0 a) ∧ StrictAntiOn φ (Icc a bend) ∧
      StrictMonoOn φ (Icc bend (π/2)) := by
  obtain ⟨w,hw⟩ := turn_roots
  have hp := arctan_pos.mpr hw.left
  have hu : arctan w<bend := arctan_lt_arctan_iff.mpr hw.right
  refine ⟨arctan w,⟨hp,hu⟩,?_,?_,?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Icc ..) h.continuous.continuousOn
    rw [interior_Icc]
    intro x hx
    obtain ⟨he,hl⟩ := tan_chart (show x∈Ioo 0 (π/2) from
      ⟨hx.1,hx.2.trans (arctan_lt_pi_div_two _)⟩)
    exact he ▸ (h.derivative_sign (tan x)).1.mpr
      (hw.rising _ ⟨hl,arctan_lt_arctan_iff.mp (he.trans_lt hx.2)⟩)
  · apply strictAntiOn_of_deriv_neg (convex_Icc ..) h.continuous.continuousOn
    rw [interior_Icc]
    intro x hx
    obtain ⟨he,_⟩ := tan_chart (show x∈Ioo 0 (π/2) from
      ⟨hp.trans hx.1,hx.2.trans bend_half⟩)
    exact he ▸ (h.derivative_sign (tan x)).2.mpr (hw.falling _
      ⟨arctan_lt_arctan_iff.mp (hx.1.trans_eq he.symm),arctan_lt_arctan_iff.mp (he.trans_lt hx.2)⟩)
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) h.continuous.continuousOn
  rw [interior_Icc]
  intro x hx
  obtain ⟨he,_⟩ := tan_chart (show x∈Ioo 0 (π/2) from ⟨bend_pos.trans hx.1,hx.2⟩)
  exact he ▸ (h.derivative_sign (tan x)).1.mpr
    (hw.rising_again _ (arctan_lt_arctan_iff.mp (hx.1.trans_eq he.symm)))

theorem SixLift.final_ascent (h : SixLift η φ) : StrictMonoOn φ (Icc bend (π/2)) := by
  obtain ⟨_,_,_,_,hv⟩ := h.intervals
  exact hv

theorem SixLift.local_min (h : SixLift η φ) : IsLocalMin φ bend := by
  obtain ⟨a,⟨_,hv⟩,_,hl,hr⟩ := h.intervals
  filter_upwards [Icc_mem_nhds hv bend_half] with t ht
  rcases le_total t bend with hx|hx
  · exact hl.antitoneOn ⟨ht.1,hx⟩ (right_mem_Icc.mpr hv.le) hx
  exact hr.monotoneOn (left_mem_Icc.mpr bend_half.le) ⟨hx,ht.2⟩ hx

end
end StructureCompetition.Angular
