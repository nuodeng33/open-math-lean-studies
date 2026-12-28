module

public import StructureCompetition.Angular.SixQuadrant

/-! Every positive parameter yields a proper surjective sextic exactly at the angular threshold. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {φ : ℝ → ℝ} {η t : ℝ}

theorem SixLift.quadrant (h : SixLift η φ) (ht : t∈Icc 0 (π/2)) :
    φ t∈Icc 0 (2*π) := by
  rcases ht.1.eq_or_lt with ht₁|ht₁
  · rw [←ht₁,h.start]
    exact ⟨le_rfl,two_pi_pos.le⟩
  rcases ht.2.eq_or_lt with ht₂|ht₂
  · rw [ht₂,h.vertical]
    exact ⟨two_pi_pos.le,le_rfl⟩
  rcases lt_trichotomy t (π/4) with hl|rfl|hl
  · obtain ⟨a,b⟩ := h.first ⟨ht₁,hl⟩
    exact ⟨a.le,by linarith only [b,pi_pos]⟩
  · rw [h.diagonal]
    exact ⟨pi_pos.le,by linarith only [pi_pos]⟩
  obtain ⟨a,b⟩ := h.second ⟨hl,ht₂⟩
  exact ⟨by linarith only [a,pi_pos],b.le⟩

theorem SixLift.sweep (h : SixLift η φ) (t : ℝ) : φ t∈Icc 0 (2*π) := by
  rw [←wrap_preserves pi_pos h.periodic 0 t]
  let x := toIcoMod pi_pos 0 t
  obtain ⟨hx,hy⟩ := toIcoMod_mem_Ico pi_pos 0 t
  rcases le_or_gt x (π/2) with hl|hl
  · exact h.quadrant ⟨hx,hl⟩
  have hh : x-π/2∈Icc 0 (π/2) :=
    ⟨sub_nonneg.mpr hl.le,by unfold x;linarith only [hy]⟩
  obtain ⟨a,b⟩ := h.quadrant hh
  have he := h.reflect (x-π/2)
  rw [sub_add_cancel] at he
  change φ x∈_
  rw [he]
  exact ⟨by linarith only [b],by linarith only [a]⟩

theorem SixLift.ends (h : SixLift η φ) : bottom φ=0 ∧ top φ=2*π := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h.extremes
  exact ⟨le_antisymm ((h.bounds 0).1.trans_eq h.start) ((h.sweep a).1.trans_eq ha),
    le_antisymm (hb.symm.trans_le (h.sweep b).2) (h.vertical.symm.trans_le (h.bounds _).2)⟩

theorem SixLift.threshold (h : SixLift η φ) : AtThreshold φ 0 :=
  ⟨rfl,by rw [amplitude,h.ends.1,h.ends.2,sub_zero]⟩

theorem SixLift.onto (h : SixLift η φ) : Function.Surjective (sextic η) :=
  (h.zero_winding_iff (sextic_planar η) (by decide)).mpr h.threshold.2.ge

theorem SixLift.data (h : SixLift η φ) : MapData 6 (sextic η) φ 0 :=
  ⟨h.toLift,sextic_planar η,by decide,h.onto⟩

theorem six_surjective (hη : 0<η) : Function.Surjective (sextic η) := by
  obtain ⟨_,h⟩ := six_exists hη
  exact h.onto

end
end StructureCompetition.Angular
