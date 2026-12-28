module

public import StructureCompetition.Intrinsic.BalancedChart

/-! Finite base tests and ordered continuous walls for a bounded family of sets. -/
@[expose] public section
namespace StructureCompetition.Triangulation
open Set Filter Topology RealProjection
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type}

def SameTests (T : Finset (Set E)) (x y : E) := ∀ t ∈ T, x ∈ t ↔ y ∈ t

structure Bands (D : I → Set (E × ℝ)) (n : ℕ) where
  base : Set E
  compact : IsCompact base
  definable : Semi (fun x => x ∈ base)
  wall : Fin (n+1) → E → ℝ
  continuous : ∀ i, Continuous (wall i)
  graph : ∀ i, Semi (fun z : E × ℝ => wall i z.1 = z.2)
  ordered : ∀ x, Monotone (fun i => wall i x)
  cover : ∀ i x t, (x,t) ∈ D i → x ∈ base ∧ wall 0 x ≤ t ∧ t ≤ wall (Fin.last n) x
  tests : Finset (Set E)
  test_semi : ∀ s ∈ tests, Semi (fun x => x ∈ s)
  equal : ∀ x ∈ base, ∀ y ∈ base, SameTests tests x y → ∀ i j,
    wall i x = wall j x ↔ wall i y = wall j y
  decide : ∀ x ∈ base, ∀ y ∈ base, SameTests tests x y → ∀ t u,
    wall 0 x ≤ t → t ≤ wall (Fin.last n) x → wall 0 y ≤ u → u ≤ wall (Fin.last n) y →
    (∀ j, t < wall j x ↔ u < wall j y) → (∀ j, wall j x < t ↔ wall j y < u) →
    ∀ i, (x,t) ∈ D i ↔ (y,u) ∈ D i

end
end StructureCompetition.Triangulation
