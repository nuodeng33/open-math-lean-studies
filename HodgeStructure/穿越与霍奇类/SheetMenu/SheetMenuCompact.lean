import SheetMenuMonograph

namespace SheetMenu

open Set StructureCompetition

variable {X V I : Type*} [MetricSpace X] {S : I → Set X} {p : V → X}
    {R : Set (X × X)} {G : SimpleGraph V}

theorem enlarge [Nonempty I] [Nonempty V] [Finite V] {K : Set X} (hk : IsCompact K)
    (hin : range p ⊆ K) {j : ℕ} (hj : 1 ≤ j) :
    W S (range p) j ≤ W S K j := by
  apply le_csInf (W_set_nonempty S _ hj)
  rintro _ ⟨T,hn,hj',rfl⟩
  have hc := tests_compact p
  have he := tests_nonempty p
  refine (W_le_menuErr S hc he T hn hj').trans ?_
  rw [menuErr_le_iff S he T hn _ hc]
  exact fun x hx => menuPointErr_le_menuErr S hk T hn (hin hx)

theorem compact_gap [Nonempty I] [Nonempty V] [Finite V] {K : Set X} (hk : IsCompact K)
    (hin : range p ⊆ K) {j : ℕ} (hj : 1 ≤ j) (hs : ∀ h, (S h).Nonempty)
    (hc : Compatible S R) (hR : IsClosed R) (h0 : R.Nonempty)
    (bad : ∀ x y, G.Adj x y → (p x,p y) ∉ R) (nc : ¬G.Colorable j) :
    0 < W S K j := by
  obtain ⟨δ,hd,hδ⟩ := gap_exists hR h0 bad
  exact hd.trans_le ((gap hj hc hs hδ nc).trans (enlarge hk hin hj))

end SheetMenu
