import SheetMenuTogether

namespace SheetMenu

open Set StructureCompetition

variable {X V I : Type*} [MetricSpace X] {S : I → Set X} {p : V → X}
    {R : Set (X × X)} {G : SimpleGraph V}

theorem iff_zero [Finite V] [Nonempty V] [Nonempty I] {j : ℕ} (hj : 1 ≤ j)
    (hs : ∀ h, (S h).Nonempty) (hc : Compatible S R) (ha : Arranged S p G)
    (hR : IsClosed R) (h0 : R.Nonempty) (bad : ∀ x y, G.Adj x y → (p x,p y) ∉ R) :
    W S (range p) j = 0 ↔ G.Colorable j := by
  refine ⟨?_,upper hs hj ha⟩
  intro hz
  by_contra hnot
  obtain ⟨δ,hd,hδ⟩ := gap_exists hR h0 bad
  have hle := gap hj hc hs hδ hnot
  exact hd.not_ge (hle.trans_eq hz)

end SheetMenu
