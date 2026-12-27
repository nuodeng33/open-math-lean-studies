import Levels481
import Inputs481
import MarkedPair481

/-! The filtration of the compact union, obtained from the actual
semialgebraic triangulation of the marked pair. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set Filter Topology
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V]

open StructureCompetition.Triangulation

def markOfFlag481 [PartialOrder V] (h : FlagRealization markedSets V) : Mark481 V where
  K := h.K
  compact := h.compact
  simplex := h.simplex
  faces := h.faces
  g := h.g
  continuous := h.continuous
  graph := h.graph
  inj := h.inj
  cover := by
    intro i
    cases i
    · exact h.cover false
    exact h.cover true
  same := by
    intro x hx y hy he i
    cases i
    · exact h.same x hx y hy he false
    exact h.same x hx y hy he true

theorem actual_levels481 :
    ∃ Y T : ℕ → Set Plane,
      Filtration481 {P : Plane | P.val ∈ DropLocusUnion} 25 Y T ∧
      ∀ P ∈ T 25, P.val ∉ actualFrontierUnion ∧
        ∃ p : E32, 0 < p (Fin.last 32) ∧ AlgebraicIndependent ℚ p ∧ matVec33 P.val p = p := by
  obtain ⟨W,f,o,⟨h⟩⟩ := actualPair_has_marking
  obtain ⟨T,t,_,g⟩ := levels481 (markOfFlag481 h)
  exact ⟨_,T,t,g⟩

#print axioms markOfFlag481
#print axioms actual_levels481
end
end MultiplicationBudget.DropUnion.Twisted481
