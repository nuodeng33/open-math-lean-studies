module

public import StructureCompetition.Angular.LocalTurns

/-! Every strictly interior level is crossed at a locally open point. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {d : ℕ} {f : ℂ → ℂ} {φ : ℝ → ℝ} {ν : ℤ} {t s : ℝ}

theorem MapData.crosses (h : MapData d f φ ν) {x y a : ℝ} (hx : φ x<a) (hy : a<φ y) :
    ∃ t, φ t=a ∧ Crossing φ t := by
  let U := interior {z | φ z≤a}
  let V := interior {z | a≤φ z}
  have hu (z) (hz : φ z<a) : z∈U :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (h.continuous.continuousAt (Iio_mem_nhds hz)) (fun _ h => le_of_lt h))
  have hv (z) (hz : a<φ z) : z∈V :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (h.continuous.continuousAt (Ioi_mem_nhds hz)) (fun _ h => le_of_lt h))
  by_contra! bad
  have hs : (univ : Set ℝ)⊆U∪V := by
    intro z _
    rcases lt_trichotomy (φ z) a with hl|he|hl
    · exact .inl (hu z hl)
    · have hm := not_not.mp (mt (crossing_iff h.continuous).mpr (bad z he))
      subst a
      exact hm.elim (fun hm => Or.inr (mem_interior_iff_mem_nhds.mpr hm))
        (fun hm => Or.inl (mem_interior_iff_mem_nhds.mpr hm))
    exact .inr (hv z hl)
  obtain ⟨z,_,hz,hz'⟩ := isPreconnected_univ U V isOpen_interior isOpen_interior hs
    ⟨x,mem_univ _,hu x hx⟩ ⟨y,mem_univ _,hv y hy⟩
  have he : ∀ᶠ s in 𝓝 z, φ s=a :=
    (Filter.Eventually.and (mem_interior_iff_mem_nhds.mp hz : ∀ᶠ s in 𝓝 z, φ s≤a)
      (mem_interior_iff_mem_nhds.mp hz' : ∀ᶠ s in 𝓝 z, a≤φ s)).mono
        (fun _ h => le_antisymm h.1 h.2)
  obtain ⟨s,hs,hn⟩ := ((eventually_nhdsWithin_of_eventually_nhds he).and
    (h.level_isolated z a)).exists
  exact hn hs

def openDirections (φ : ℝ → ℝ) := ray '' (φ '' {t | Crossing φ t})

theorem MapData.zero_directions (h : MapData d f φ 0) :
    openDirections φ=ray '' Ioo (bottom φ) (top φ) := by
  unfold openDirections
  congr 1
  ext a
  constructor
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨⟨x,_,hx⟩,y,_,hy⟩ := crossing_nearby hs (univ_mem : (univ : Set ℝ)∈𝓝 s)
    exact ⟨(h.bounds x).1.trans_lt hx,hy.trans_le (h.bounds y).2⟩
  intro ha
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := h.extremes
  obtain ⟨s,hs,hh⟩ := h.crosses (hx.trans_lt ha.1) (ha.2.trans_eq hy.symm)
  exact ⟨s,hh,hs⟩

end
end StructureCompetition.Angular
