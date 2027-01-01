import SheetMenuGraph

namespace SheetMenu

open Set StructureCompetition

variable {n : ℕ}

theorem row_ordered (G : SimpleGraph (Fin n)) {i j : Fin n} (h : i < j) :
    symp (row G i) (row G j) ≠ 0 ↔ G.Adj i j := by
  classical
  rw [row_value]
  by_cases e : G.Adj i j <;> simp [row, h, not_lt_of_ge h.le,e]

theorem represented (G : SimpleGraph (Fin n)) (i j : Fin n) :
    symp (row G i) (row G j) ≠ 0 ↔ G.Adj i j := by
  rcases lt_trichotomy i j with h|h|h
  · exact row_ordered G h
  · subst j
    simp [row_value]
  rw [skew,neg_ne_zero,row_ordered G h]
  exact ⟨SimpleGraph.Adj.symm,SimpleGraph.Adj.symm⟩

theorem distinct (G : SimpleGraph (Fin n)) : Function.Injective (row G) := by
  intro i j h
  have m := congrArg (fun p => p.1 i) h
  by_contra e
  simp [row,Ne.symm e] at m

end SheetMenu
