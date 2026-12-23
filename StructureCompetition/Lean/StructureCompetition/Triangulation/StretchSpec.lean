module

public import StructureCompetition.Triangulation.Definitions

/-! Reparametrizing each vertical segment preserves comparison with every wall. -/
@[expose] public section
namespace StructureCompetition.Triangulation
open Set Filter Topology RealProjection SemiGeometry Intrinsic.Marked
noncomputable section
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

structure Walls (K : Set E) (u : Fin (n+1) → E → ℝ) : Prop where
  continuous : ∀ i, ContinuousOn (u i) K
  graph : ∀ i, Semi (fun z : E × ℝ => z.1 ∈ K ∧ u i z.1 = z.2)
  ordered : ∀ x ∈ K, Monotone (fun i => u i x)

def region (K : Set E) (u : Fin (n+1) → E → ℝ) : Set (E × ℝ) :=
  {z | z.1 ∈ K ∧ u 0 z.1 ≤ z.2 ∧ z.2 ≤ u (Fin.last n) z.1}

structure StretchSpec (K : Set E) (u v : Fin (n+1) → E → ℝ) where
  s : E × ℝ → ℝ
  continuous : ContinuousOn s (region K u)
  graph : Semi (fun z : (E × ℝ) × ℝ => z.1 ∈ region K u ∧ s z.1 = z.2)
  onto : ∀ x t, (x,t) ∈ region K v → ∃ r, (x,r) ∈ region K u ∧ s (x,r) = t
  inj : ∀ x t r, (x,t) ∈ region K u → (x,r) ∈ region K u → s (x,t) = s (x,r) → t = r
  below : ∀ z ∈ region K u, ∀ i, z.2 < u i z.1 ↔ s z < v i z.1
  above : ∀ z ∈ region K u, ∀ i, u i z.1 < z.2 ↔ v i z.1 < s z

end
end StructureCompetition.Triangulation
