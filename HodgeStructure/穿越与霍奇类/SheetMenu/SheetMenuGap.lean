import SheetMenuColored

namespace SheetMenu

open Set StructureCompetition

variable {X V I : Type*} [MetricSpace X] {S : I → Set X} {p : V → X}
    {R : Set (X × X)} {G : SimpleGraph V}

theorem gap [Finite V] [Nonempty I] {δ : ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hc : Compatible S R) (hs : ∀ h, (S h).Nonempty)
    (hd : Separated p G R δ) (bad : ¬ G.Colorable j) :
    δ ≤ W S (range p) j := by
  apply le_csInf (W_set_nonempty S _ hj)
  rintro _ ⟨T,hn,hj',rfl⟩
  exact le_of_not_gt (fun h => bad (color hc hs hd hn hj' h))

end SheetMenu
