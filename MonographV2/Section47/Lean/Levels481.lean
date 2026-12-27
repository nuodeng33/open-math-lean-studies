import Choice481
import Charts481
import Retract481

namespace MultiplicationBudget.DropUnion.Twisted481
open Set Filter Topology
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V]

theorem levels481 (r : Mark481 V) :
    ∃ T : ℕ → Set Plane, Filtration481 drop481 25 (level481 r) T ∧
      (∀ k, Centers481 r k (T k)) ∧ ∀ c ∈ T 25, Generic481 c := by
  choose T h using centers_exist481 r
  refine ⟨T,⟨level_zero481 r,level_top481 r,?_⟩,fun k => (h k).1,(h 25).2 rfl⟩
  intro k _
  have C := (h k).1
  exact ⟨C.finite,C.below,C.points,C.charts,⟨C.collapse⟩⟩

#print axioms levels481
end
end MultiplicationBudget.DropUnion.Twisted481
