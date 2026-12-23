module

public import StructureCompetition.Intrinsic.TurnTrace

/-! Admissible heights remain admissible throughout the turn and reach height one at its endpoint. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace BalancedChart
open Marked RealProjection SemiGeometry Geometric
open scoped Classical
variable {P E V : Type} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype V] [PartialOrder V] {e : P → E} {M R : Set P} (d : BalancedChart e M R V)

variable {ι : Type} {c : HeightRule P ι} {k : ℕ}

def Compatible (c : HeightRule P ι) (k : ℕ) :=
  ∀ x : M, 1 ∈ c.vertical k (d.turn 1 x).val ∧
    ∀ t : I, c.vertical k x.val ⊆ c.vertical k (d.turn t x).val

def heightRule (g : Guard d.K) := restrict (rule g d.good) d.embedding.continuous

theorem compatible (g : Guard d.K) (hk : 0 < k) :
    d.Compatible (d.heightRule g) k := by
  intro x
  have hx := (d.original x).1
  constructor
  · change 1 ∈ (rule g d.good).vertical k (d.b (d.turn 1 x).val)
    rw [d.turn_eq]
    exact one_height g (d.inside 1 x) (d.simplex _ (d.inside 1 x)) hk
  intro t s hs
  change s ∈ (rule g d.good).vertical k (d.b (d.turn t x).val)
  rw [d.turn_eq]
  exact move_height g hx (d.inside t x) (d.simplex _ hx) t.property
    (d.positive_mass t x) hk hs

def Preserves (S : Set P) := ∀ (t : I) (x : M), x.val ∈ S → (d.turn t x).val ∈ S

lemma preserves_empty : d.Preserves ∅ := fun _ _ h => h.elim

lemma preserves_robust : d.Preserves R := d.turn_robust

lemma preserves_full : d.Preserves M := fun t x _ => (d.turn t x).property

end BalancedChart

end
end StructureCompetition.Intrinsic
