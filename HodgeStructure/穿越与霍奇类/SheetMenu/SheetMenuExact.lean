import SheetMenuLimit

namespace SheetMenu

open Set StructureCompetition

variable {X V I : Type*} [MetricSpace X] {S : I → Set X} {p : V → X}
    {R : Set (X × X)} {G : SimpleGraph V}

omit [MetricSpace X] in
theorem classes {j : ℕ} (hj : 1 ≤ j) (ha : Arranged S p G) (c : G.Coloring (Fin j)) :
    ∃ T : Finset I, T.Nonempty ∧ T.card ≤ j ∧ ∀ v, ∃ i ∈ T, p v ∈ S i := by
  classical
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice
    (fun i => ha (c.colorClass i) (c.isIndepSet_colorClass i))
  refine ⟨Finset.univ.image g,?_,?_,?_⟩
  · exact ⟨g ⟨0,hj⟩, Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
  · exact Finset.card_image_le.trans (by simp)
  intro v
  exact ⟨g (c v),Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩,
    hg (c v) v (c.mem_colorClass v)⟩

end SheetMenu
