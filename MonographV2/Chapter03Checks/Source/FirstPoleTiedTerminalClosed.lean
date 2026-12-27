import FirstPoleTiedTerminalVanish
import FirstPoleTiedTerminalPoints

/-! The chosen scale always has a unit pivot, so there is no reduced solution. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 8000000

variable {K : Type} [Field K] [CharP K 31]

theorem no_terminal (k : Fin 9) (w : Fin 11 → K)
    (h : Reduced endW endRows endL endIdx endFixed k w) : False := by
  have s : Nine w := nine w h.eq
  by_cases e : k=0
  · subst k
    exact s.exclude h.chosen
  have a : w 0=0 := h.before 0 (by omega)
  exact zero_ne_one ((s.vanish a k).symm.trans h.chosen)

#print axioms no_terminal
end
end MultiplicationBudget.BReflection.Balanced.Blowup
