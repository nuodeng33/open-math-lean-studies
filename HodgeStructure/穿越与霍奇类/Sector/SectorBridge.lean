import SectorGate

open Profiles StructureCompetition
open scoped Classical Topology
noncomputable section
namespace Sector

variable {n : ℕ} {U : Type} {S : U → Set (Fin n)} {phase fee : U → ℕ}
variable [TopologicalSpace U] [TotallyDisconnectedSpace U] [Nonempty U] [NeZero n]

theorem joint (hn : n=8 ∨ n=9) (h : compatible S phase)
    (lo : ∀ u, ∀ a ∈ S u, price a ≤ fee u)
    (hi : ∀ a, ∃ u, a ∈ S u ∧ fee u = price a) (M : ℕ) :
    let A := allowed S fee M
    let f := out A
    let K := tests (Fin n)
    (∀ j ≥ 1, W_M f K j = err n M j) ∧
    (∀ (Q : Type) [TopologicalSpace Q] (q : Q → Data A),
      Continuous q → Function.Surjective q →
        ∀ [Nonempty (ConnectedComponents (robustLocus (f ∘ q)))],
        ∀ j ≥ 1, err n M j ≤ W_R (f ∘ q) K j) ∧
    (∀ (Q : Type) [TopologicalSpace Q] (q : Q → Data A),
      Continuous q → Function.Surjective q →
        ∀ [Nonempty (ConnectedComponents (stableCore (f ∘ q)))],
        ∀ j ≥ 1, err n M j ≤ W_M (f ∘ q) K j) ∧
    (Continuous (universalProj f) ∧ Function.Surjective (universalProj f) ∧
      (∀ j ≥ 1, W_R (f ∘ universalProj f) K j = err n M j) ∧
      (∀ j ≥ 1, W_M (f ∘ universalProj f) K j = err n M j)) := by
  dsimp only
  have z := exactCost hn h lo hi M
  have e := intrinsic (allowed S fee M)
  simp only [z] at e
  exact ⟨fun j hj => (binary _ hj).trans (z j),e⟩

end Sector
