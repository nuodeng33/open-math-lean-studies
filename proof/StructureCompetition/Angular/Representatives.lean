module

public import StructureCompetition.Angular.LiftUniqueness

/-! Equivalent angles, canonical half-open representatives and the missing direction of every short arc. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {s t a b r : ℝ} {φ : ℝ → ℝ}

theorem wrap_preserves (hr : 0<r) (hf : Function.Periodic φ r) (a t : ℝ) :
    φ (toIcoMod hr a t)=φ t := by
  rw [← sub_sub_cancel t (toIcoMod hr a t),self_sub_toIcoMod,hf.sub_zsmul_eq]

theorem ray_wrap (a t : ℝ) : ray (toIcoMod two_pi_pos a t)=ray t := by
  rw [←sub_sub_cancel t (toIcoMod two_pi_pos a t),self_sub_toIcoMod,ray_period.sub_zsmul_eq]

theorem turn_gap (he : ray s=ray t) (hl : s<t) : s+2*π≤t := by
  by_contra! h
  exact hl.ne (ray_period_inj he (by rw [abs_sub_comm,abs_of_pos (sub_pos.mpr hl)];linarith))

theorem within_turn (he : ray s=ray t) (hl : t<s) (hu : s≤t+2*π) : s=t+2*π :=
  le_antisymm hu (turn_gap he.symm hl)

theorem outside_arc (ht : b<t) (hu : t<a+2*π) : ray t∉ray '' Icc a b := by
  rintro ⟨s,⟨hs,hs'⟩,he⟩
  linarith only [hs,hu,turn_gap he (hs'.trans_lt ht)]

theorem omitted_midpoint (h : b-a<2*π) : ray ((a+b)/2+π)∉ray '' Icc a b :=
  outside_arc (by linarith only [h]) (by linarith only [h])

theorem arc_full (h : 2*π≤b-a) (t : ℝ) : ray t∈ray '' Icc a b := by
  obtain ⟨hl,hu⟩ := toIcoMod_mem_Ico two_pi_pos a t
  exact ⟨_,⟨hl,by linarith only [h,hu]⟩,ray_wrap a t⟩

theorem arc_interior (h : 2*π<b-a) (t : ℝ) : ray t∈ray '' Ioo a b := by
  let x := (a+b)/2-π
  obtain ⟨hl,hu⟩ := toIcoMod_mem_Ico two_pi_pos x t
  exact ⟨_,⟨by unfold x at *;linarith only [h,hl],by unfold x at *;linarith only [h,hu]⟩,ray_wrap x t⟩

theorem arc_closed_iff : (∀ t, ray t∈ray '' Icc a b) ↔ 2*π≤b-a :=
  ⟨fun h => le_of_not_gt (fun hs => omitted_midpoint hs (h _)),arc_full⟩

end
end StructureCompetition.Angular
