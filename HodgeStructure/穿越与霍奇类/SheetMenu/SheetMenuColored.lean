import SheetMenuChoice

namespace SheetMenu

open Set StructureCompetition

variable {X V I : Type*} [MetricSpace X] {S : I → Set X} {p : V → X}
    {R : Set (X × X)} {G : SimpleGraph V}

theorem color [Finite V] {δ : ℝ} {j : ℕ} {T : Finset I}
    (hc : Compatible S R) (hs : ∀ h, (S h).Nonempty) (hd : Separated p G R δ)
    (hn : T.Nonempty) (hj : T.card ≤ j)
    (h : menuErr S (range p) T hn < δ) : G.Colorable j := by
  obtain ⟨c,hc'⟩ := selected hn h
  have el : Nonempty (↥T ↪ Fin j) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Fintype.card_coe,Fintype.card_fin] using hj
  obtain ⟨e⟩ := el
  refine ⟨SimpleGraph.Coloring.mk (fun v => e (c v)) ?_⟩
  intro u v he heq
  have ht : c u = c v := e.injective heq
  exact split hc hs hd he (c v) (ht ▸ hc' u) (hc' v)

end SheetMenu
