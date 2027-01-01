import SheetMenuThreshold

namespace SheetMenu

open Set StructureCompetition

variable {X V I : Type*} [MetricSpace X] {S : I → Set X} {p : V → X}
    {R : Set (X × X)} {G : SimpleGraph V}

omit [MetricSpace X] in
theorem all_on_list (ha : Arranged S p G) (v : V) : p v ∈ ⋃ h, S h := by
  have ind : G.IsIndepSet {v} := by
    rintro a ha' b hb hne
    exact (hne ((Set.mem_singleton_iff.mp ha').trans (Set.mem_singleton_iff.mp hb).symm)).elim
  obtain ⟨i,hi⟩ := ha {v} ind
  exact mem_iUnion.mpr ⟨i,hi v (mem_singleton v)⟩

theorem adaptive [Finite V] [Nonempty V] (ha : Arranged S p G) : W_inf S (range p) = 0 := by
  obtain ⟨x,⟨v,rfl⟩,e,_⟩ := exists_max_infDist_globalClosure S (tests_compact p) (tests_nonempty p)
  have hm : p v ∈ globalClosure S := subset_closure (all_on_list ha v)
  rw [← e]
  exact le_antisymm ((Metric.infDist_le_dist_of_mem hm).trans_eq (dist_self _)) Metric.infDist_nonneg

end SheetMenu
