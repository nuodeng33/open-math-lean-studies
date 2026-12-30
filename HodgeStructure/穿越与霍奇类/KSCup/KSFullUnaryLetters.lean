import KSFullUnaryHomogeneous

namespace KSUnary
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
open KSKoszul
variable {M : Type} [AddCommGroup M]

def horizontal : Fin 4 → ℕ := ![2,1,1,0]

theorem sumTwo (i : Fin 4) : horizontal i + wt i = 2 := by fin_cases i <;> rfl

namespace Arrow
variable {E : Pair M} (x : Arrow E)

def letter : Fin 4 → Word → M :=
  ![E.toAction.low x.d,E.toAction.middle x.b,E.toAction.middle x.c,
    E.toAction.high x.a]

theorem focus (i : Fin 4) : order (horizontal i) (x.letter i) := by
  intro s t h
  fin_cases i
  · change E.toAction.low _ _ = E.toAction.low _ _
    rw [Action.low,Action.low,h 0 (by decide),h 1 (by decide),h 2 (by decide)]
  · change E.toAction.middle _ _ = E.toAction.middle _ _
    rw [Action.middle,Action.middle,h 0 (by decide),h 1 (by decide)]
  · change E.toAction.middle _ _ = E.toAction.middle _ _
    rw [Action.middle,Action.middle,h 0 (by decide),h 1 (by decide)]
  change E.toAction.high _ _ = E.toAction.high _ _
  rw [Action.high,Action.high,h 0 (by decide)]

theorem equivariance (i : Fin 4) : E.toAction.equivariant (x.letter i) := by
  fin_cases i
  · exact E.toAction.lowEq _
  · exact E.toAction.midEq _
  · exact E.toAction.midEq _
  exact E.toAction.highEq _

theorem low (s : Word) : delta (horizontal 0) (x.letter 0) s = 0 := by
  change delta 2 (E.toAction.low x.d) s = 0
  rw [Action.lowD,x.four,map_zero]

theorem left (s : Word) : delta (horizontal 1) (x.letter 1) s = -E.r (x.letter 0 s) := by
  change delta 1 (E.toAction.middle x.b) s = _
  rw [Action.midD,←x.two,map_neg,E.right]
  rfl

theorem right (s : Word) : delta (horizontal 2) (x.letter 2) s = E.l (x.letter 0 s) := by
  change delta 1 (E.toAction.middle x.c) s = _
  rw [Action.midD,←x.three,E.left]
  rfl

theorem high (s : Word) :
    delta (horizontal 3) (x.letter 3) s = -(E.l (x.letter 1 s) + E.r (x.letter 2 s)) := by
  change delta 0 (E.toAction.high x.a) s = _
  rw [Action.highD,←x.one,map_add,E.left,E.right]
  rfl

end Arrow

end
end KSUnary