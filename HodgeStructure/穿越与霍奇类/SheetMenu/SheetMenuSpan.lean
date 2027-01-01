import SheetMenuCompact

namespace SheetMenu

open Set StructureCompetition

variable {X V I : Type*} [MetricSpace X] {S : I → Set X} {p : V → X}
    {R : Set (X × X)} {G : SimpleGraph V}

theorem closed_adaptive {K : Set X} (hk : IsCompact K) (hne : K.Nonempty)
    (hd : K ⊆ globalClosure S) : W_inf S K = 0 := by
  obtain ⟨x,hx,e,_⟩ := exists_max_infDist_globalClosure S hk hne
  rw [← e]
  exact le_antisymm ((Metric.infDist_le_dist_of_mem (hd hx)).trans_eq (dist_self _))
    Metric.infDist_nonneg

theorem limit_law [Nonempty I] {K : Set X} (hk : IsCompact K) (hne : K.Nonempty)
    (hd : K ⊆ globalClosure S) (hs : ∀ h, (S h).Nonempty) :
    Filter.Tendsto (W S K) Filter.atTop (nhds 0) := by
  rw [← closed_adaptive hk hne hd]
  exact tendsto_W_atTop S hk hne hs

end SheetMenu
