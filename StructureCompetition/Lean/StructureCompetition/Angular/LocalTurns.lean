module

public import StructureCompetition.Angular.AnalyticAngles

/-! The open angles are exactly the non-extrema, so stationary inflections remain open. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {d : ℕ} {f : ℂ → ℂ} {φ : ℝ → ℝ} {ν : ℤ} {t s : ℝ}

def Crossing (φ : ℝ → ℝ) (t : ℝ) := ∀ U∈𝓝 t, φ '' U∈𝓝 (φ t)

theorem crossing_nearby (h : Crossing φ t) {U : Set ℝ} (hu : U∈𝓝 t) :
    (∃ s∈U, φ s<φ t) ∧ ∃ s∈U, φ t<φ s := by
  obtain ⟨a,b,⟨ha,hb⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h U hu)
  obtain ⟨x,hx,hx'⟩ := exists_between ha
  obtain ⟨y,hy,hy'⟩ := exists_between hb
  obtain ⟨u,hu',rfl⟩ := hs (show x∈Ioo a b from ⟨hx,hx'.trans hb⟩)
  obtain ⟨v,hv',rfl⟩ := hs (show y∈Ioo a b from ⟨ha.trans hy,hy'⟩)
  exact ⟨⟨u,hu',hx'⟩,v,hv',hy⟩

theorem crossing_iff (hc : Continuous φ) : Crossing φ t ↔ ¬IsLocalExtr φ t := by
  constructor
  · rintro h (hm|hm)
    · obtain ⟨s,hs,hl⟩ := (crossing_nearby h (U := {s | φ t≤φ s}) hm).1
      exact hl.not_ge hs
    obtain ⟨s,hs,hl⟩ := (crossing_nearby h (U := {s | φ s≤φ t}) hm).2
    exact hl.not_ge hs
  intro he U hu
  have hm : ¬∀ᶠ s in 𝓝 t, φ t≤φ s := fun h => he (Or.inl h)
  have hn : ¬∀ᶠ s in 𝓝 t, φ s≤φ t := fun h => he (Or.inr h)
  obtain ⟨a,b,⟨ha,hb⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  obtain ⟨x,hx,hx'⟩ := frequently_iff.mp (not_eventually.mp hm) (Ioo_mem_nhds ha hb)
  obtain ⟨y,hy,hy'⟩ := frequently_iff.mp (not_eventually.mp hn) (Ioo_mem_nhds ha hb)
  exact Filter.mem_of_superset
    (Icc_mem_nhds (lt_of_not_ge hx') (lt_of_not_ge hy'))
    ((isPreconnected_Ioo.intermediate_value hx hy hc.continuousOn).trans (image_mono hs))

def StrictTurn (φ : ℝ → ℝ) (t : ℝ) :=
  (∀ᶠ s in 𝓝[≠] t, φ t<φ s) ∨ (∀ᶠ s in 𝓝[≠] t, φ s<φ t)

theorem MapData.turns (h : MapData d f φ ν) (t : ℝ) :
    IsLocalExtr φ t ↔ StrictTurn φ t := by
  have hi := h.level_isolated t (φ t)
  constructor
  · rintro (hm|hm)
    · exact .inl ((eventually_nhdsWithin_of_eventually_nhds hm).and hi |>.mono
        (fun _ h => lt_of_le_of_ne h.1 (Ne.symm h.2)))
    exact .inr ((eventually_nhdsWithin_of_eventually_nhds hm).and hi |>.mono
      (fun _ h => lt_of_le_of_ne h.1 h.2))
  rintro (hm|hm)
  · left
    filter_upwards [eventually_nhdsWithin_iff.mp hm] with s hs
    rcases eq_or_ne s t with rfl|hne
    · exact le_rfl
    exact (hs hne).le
  right
  filter_upwards [eventually_nhdsWithin_iff.mp hm] with s hs
  rcases eq_or_ne s t with rfl|hne
  · exact le_rfl
  exact (hs hne).le

theorem MapData.crossing_open (h : MapData d f φ ν) : IsOpen {t | Crossing φ t} := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  have he := eventually_codiscrete_iff_forall_eventually_nhdsNE.mp h.deriv_isolated t
  filter_upwards [eventually_nhdsWithin_iff.mp he] with s hs
  rcases eq_or_ne s t with rfl|hn
  · exact ht
  exact (crossing_iff h.continuous).mpr (fun h => hs hn h.deriv_eq_zero)

end
end StructureCompetition.Angular
