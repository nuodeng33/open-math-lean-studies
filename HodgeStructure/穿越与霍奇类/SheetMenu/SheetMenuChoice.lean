import SheetMenuLowerPair

namespace SheetMenu

open Set StructureCompetition

variable {X V I : Type*} [MetricSpace X] {S : I → Set X} {p : V → X}
    {R : Set (X × X)} {G : SimpleGraph V}

theorem selected [Finite V] {δ : ℝ} {T : Finset I} (hn : T.Nonempty)
    (h : menuErr S (range p) T hn < δ) :
    ∃ c : V → ↥T, ∀ v, strategyErr S (c v) (p v) < δ := by
  have hpt (v : V) : ∃ i : ↥T, strategyErr S i (p v) < δ := by
    have hw := (menuPointErr_le_menuErr S (tests_compact p) T hn (mem_range_self v)).trans_lt h
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' hn (fun i => strategyErr S i (p v))
    exact ⟨⟨i,hi⟩, he ▸ hw⟩
  exact Classical.axiomOfChoice hpt

end SheetMenu
