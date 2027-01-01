import SheetMenuSpan

namespace SheetMenu

open Set StructureCompetition

variable {n : ℕ}

noncomputable def row (G : SimpleGraph (Fin n)) (i : Fin n) : (Fin n → ℝ) × (Fin n → ℝ) :=
  open Classical in (fun j => if i = j then 1 else 0, fun j => if i < j ∧ G.Adj i j then 1 else 0)

noncomputable def symp (a b : (Fin n → ℝ) × (Fin n → ℝ)) :=
  (∑ i, a.1 i * b.2 i) - ∑ i, b.1 i * a.2 i

theorem point (G : SimpleGraph (Fin n)) (i : Fin n) (w : Fin n → ℝ) :
    (∑ j, (row G i).1 j * w j) = w i := by
  classical
  change (∑ j, (if i = j then (1 : ℝ) else 0) * w j) = _
  simp [ite_mul]

theorem row_value (G : SimpleGraph (Fin n)) (i j : Fin n) :
    symp (row G i) (row G j) = (row G j).2 i - (row G i).2 j := by
  classical
  exact congrArg₂ (· - ·) (point G i _) (point G j _)

theorem skew (a b : (Fin n → ℝ) × (Fin n → ℝ)) : symp b a = -symp a b := by
  exact (neg_sub _ _).symm

end SheetMenu
