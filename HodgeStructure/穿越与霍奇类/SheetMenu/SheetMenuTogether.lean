import SheetMenuUpper

namespace SheetMenu

open Set StructureCompetition

variable {X V I : Type*} [MetricSpace X] {S : I → Set X} {p : V → X}
    {R : Set (X × X)} {G : SimpleGraph V}

theorem upper [Finite V] [Nonempty V] [Nonempty I] (hs : ∀ h, (S h).Nonempty)
    {j : ℕ} (hj : 1 ≤ j) (ha : Arranged S p G) (c : G.Colorable j) : W S (range p) j = 0 := by
  obtain ⟨col⟩ := c
  obtain ⟨T,hn,hj',ht⟩ := classes hj ha col
  have hk := tests_compact p
  have he := tests_nonempty p
  refine le_antisymm ?_ ((W_inf_nonneg S hk he).trans (W_inf_le_W S hk he hs hj))
  exact (W_le_menuErr S hk he T hn hj').trans_eq (zero_menu hn ht)

end SheetMenu
