import StructureCompetition.MenuError
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Topology.MetricSpace.Pseudo.Pi

namespace SheetMenu

open Set StructureCompetition

variable {X V I : Type*} [MetricSpace X] {S : I → Set X} {p : V → X}
    {R : Set (X × X)} {G : SimpleGraph V}

def Compatible (S : I → Set X) (R : Set (X × X)) : Prop :=
  ∀ h x y, x ∈ S h → y ∈ S h → (x,y) ∈ R

def Arranged (S : I → Set X) (p : V → X) (G : SimpleGraph V) : Prop :=
  ∀ D : Set V, G.IsIndepSet D → ∃ h : I, ∀ v ∈ D, p v ∈ S h

def Separated (p : V → X) (G : SimpleGraph V) (R : Set (X × X)) (δ : ℝ) : Prop :=
  ∀ x y, G.Adj x y → δ ≤ Metric.infDist (p x,p y) R

theorem tests_compact (p : V → X) [Finite V] : IsCompact (range p) :=
  (finite_range p).isCompact

omit [MetricSpace X] in
theorem tests_nonempty (p : V → X) [Nonempty V] : (range p).Nonempty :=
  range_nonempty _

end SheetMenu
