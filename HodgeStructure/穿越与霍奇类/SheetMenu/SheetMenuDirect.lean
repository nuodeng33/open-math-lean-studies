import SheetMenuForm

namespace SheetMenu

open Set StructureCompetition

variable {n j : ℕ} [NeZero n] {I : Type*} [Nonempty I]
    {S : I → Set (H n)} {G : SimpleGraph (Fin n)}

theorem universal_graph (hs : ∀ h, (S h).Nonempty)
    (hc : Compatible S (nullPairs n)) (ha : Arranged S (row G) G) (hj : 1 ≤ j) :
    W S (range (row G)) j = 0 ↔ G.Colorable j :=
  (menu_law hs hc ha form_closed form_nonempty (conflict G)).1 j hj

theorem genuine_gap (hs : ∀ h, (S h).Nonempty)
    (hc : Compatible S (nullPairs n)) (ha : Arranged S (row G) G)
    (h : ¬G.Colorable 1) : 0 < Gamma S (range (row G)) := by
  obtain ⟨δ,hδ,he⟩ := gap_exists form_closed form_nonempty (conflict G)
  unfold Gamma E_fixed
  rw [adaptive ha,sub_zero]
  exact hδ.trans_le (gap le_rfl hc hs he h)

end SheetMenu
