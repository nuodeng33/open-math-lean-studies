import SheetMenuFinite

namespace SheetMenu

open Set StructureCompetition

variable {X V I : Type*} [MetricSpace X] {S : I → Set X} {p : V → X}
    {R : Set (X × X)} {G : SimpleGraph V}

theorem menu_law [Finite V] [Nonempty V] [Nonempty I]
    (hs : ∀ h, (S h).Nonempty) (hc : Compatible S R) (ha : Arranged S p G)
    (hR : IsClosed R) (h0 : R.Nonempty) (bad : ∀ x y, G.Adj x y → (p x,p y) ∉ R) :
    (∀ j, 1 ≤ j → (W S (range p) j = 0 ↔ G.Colorable j)) ∧
      W_inf S (range p) = 0 ∧
      Filter.Tendsto (W S (range p)) Filter.atTop (nhds 0) := by
  refine ⟨fun _ hj => iff_zero hj hs hc ha hR h0 bad,adaptive ha,?_⟩
  rw [← adaptive ha]
  exact tendsto_W_atTop S (tests_compact p) (tests_nonempty p) hs

end SheetMenu
