import SheetMenuGap

namespace SheetMenu

open Set StructureCompetition

variable {X V I : Type*} [MetricSpace X] {S : I → Set X} {p : V → X}
    {R : Set (X × X)} {G : SimpleGraph V}

theorem gap_exists [Finite V] (hR : IsClosed R) (h0 : R.Nonempty)
    (bad : ∀ x y, G.Adj x y → (p x,p y) ∉ R) :
    ∃ δ : ℝ, 0 < δ ∧ Separated p G R δ := by
  let D : Set (X × X) := (fun xy : V × V => (p xy.1,p xy.2)) ''
      {xy | G.Adj xy.1 xy.2}
  by_cases hn : D.Nonempty
  · have fin : D.Finite := Set.toFinite _ |>.image _
    obtain ⟨z,hz,he⟩ := fin.isCompact.exists_isMinOn hn (Metric.lipschitz_infDist_pt R).continuous.continuousOn
    refine ⟨Metric.infDist z R,(hR.notMem_iff_infDist_pos h0).mp ?_,?_⟩
    · obtain ⟨⟨x,y⟩,hl,rfl⟩ := hz
      exact bad x y hl
    intro x y e
    exact he (show (p x,p y) ∈ D from ⟨(x,y),e,rfl⟩)
  exact ⟨1,one_pos,fun x y e => (hn ⟨_,(x,y),e,rfl⟩).elim⟩

end SheetMenu
