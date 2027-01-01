import SheetMenuExact

namespace SheetMenu

open Set StructureCompetition

variable {X V I : Type*} [MetricSpace X] {S : I → Set X} {p : V → X}
    {R : Set (X × X)} {G : SimpleGraph V}

theorem zero_menu [Finite V] [Nonempty V] {T : Finset I} (hn : T.Nonempty)
    (h : ∀ v, ∃ i ∈ T, p v ∈ S i) : menuErr S (range p) T hn = 0 := by
  apply le_antisymm _ (menuErr_nonneg S (tests_compact p) (tests_nonempty p) T hn)
  rw [menuErr_le_iff S (tests_nonempty p) T hn 0 (tests_compact p)]
  rintro x ⟨v,rfl⟩
  obtain ⟨i,hi,hx⟩ := h v
  exact (Finset.inf'_le (f := fun j => strategyErr S j (p v)) hi).trans_eq (row_zero hx)

end SheetMenu
