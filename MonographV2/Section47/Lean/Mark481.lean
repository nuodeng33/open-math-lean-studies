import TwistedTarget481
import Ch4Geom.M005

/-! A projection of the finite triangulation interface keeping exactly
the fields used for the marked pair. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set Filter Topology
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V]

def normalized481 (x : V → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1
def support481 (x : V → ℝ) : Set V := {i | 0 < x i}

def side481 : Bool → Set Mat33
  | false => OmegaUnion
  | true => DropLocusUnion

structure Mark481 (V : Type) [Fintype V] where
  K : Set (V → ℝ)
  compact : IsCompact K
  simplex : ∀ x ∈ K, normalized481 x
  faces : ∀ x ∈ K, ∀ y, normalized481 y → support481 y ⊆ support481 x → y ∈ K
  g : (V → ℝ) → Mat33
  continuous : ContinuousOn g K
  graph : Semi (fun z : (V → ℝ) × Mat33 => z.1 ∈ K ∧ g z.1 = z.2)
  inj : InjOn g K
  cover : ∀ i, side481 i ⊆ g '' K
  same : ∀ x ∈ K, ∀ y ∈ K, support481 x = support481 y → ∀ i, g x ∈ side481 i ↔ g y ∈ side481 i

#print axioms normalized481
#print axioms Mark481
end
end MultiplicationBudget.DropUnion.Twisted481
