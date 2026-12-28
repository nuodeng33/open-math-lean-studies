module

public import StructureCompetition.PencilSelection.MarkedClosure

/-!
# The marked-chart comparison and the weak-pair penalty

PAIR-OBSTRUCTION.md (8) and the lower inequality of (10).
The infimum is over all guarded raw weak pairs, common shifts,
scales and terminal readouts. The two approximating readouts
always come from a single six-gate program.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def markedCost (v : Ambient) := Metric.infDist v (closure markedImage)

def pairPenalty (Q : RawPencil) (z : ℝ[X]) :=
  comparisonFactor (packed Q.f Q.g)*(1+‖coefficients z‖)*rho24 Q.f Q.g

def weakCosts (v : Ambient) : Set ℝ :=
  {c | ∃ Q : RawPencil, ∃ z ∈ Q.old,
    dist v (coefficients (Q.f*Q.g+z)) + pairPenalty Q z = c}

def weakPrice (v : Ambient) := sInf (weakCosts v)

variable {z : ℝ[X]} {v : Ambient}

theorem RawPencil.marked_comparison (Q : RawPencil) (hz : z ∈ Q.old) :
    markedCost (coefficients (Q.f*Q.g+z)) ≤ pairPenalty Q z :=
  (Metric.infDist_le_infDist_of_subset ordinary_in_marked_closure ordinary_nonempty).trans
    (Q.comparison hz)

theorem weakCosts_nonempty (v : Ambient) : (weakCosts v).Nonempty :=
  ⟨_,genuineRaw,0,genuineRaw.old.zero_mem,rfl⟩

theorem weakCosts_lower (v : Ambient) : markedCost v ∈ lowerBounds (weakCosts v) := by
  rintro _ ⟨Q,z,hz,rfl⟩
  refine (Metric.infDist_le_infDist_add_dist (s := closure markedImage)
    (x := v) (y := coefficients (Q.f*Q.g+z))).trans ?_
  rw [add_comm]
  exact add_le_add le_rfl (Q.marked_comparison hz)

theorem marked_le_weak (v : Ambient) : markedCost v ≤ weakPrice v :=
  le_csInf (weakCosts_nonempty v) (weakCosts_lower v)

theorem weakPrice_le (v : Ambient) (Q : RawPencil) (hz : z ∈ Q.old) :
    weakPrice v ≤ dist v (coefficients (Q.f*Q.g+z)) + pairPenalty Q z :=
  csInf_le (show BddBelow (weakCosts v) from ⟨_,weakCosts_lower v⟩) ⟨Q,z,hz,rfl⟩

theorem marked_comparison :
    SMap comparisonFactor ∧
    (∀ Q : RawPencil, 0 < comparisonFactor (packed Q.f Q.g) ∧ ∀ z ∈ Q.old,
      markedCost (coefficients (Q.f*Q.g+z)) ≤
      comparisonFactor (packed Q.f Q.g)*(1+‖coefficients z‖)*rho24 Q.f Q.g) ∧
    (∀ S : Set TrialSpace, IsCompact S → (∀ x ∈ S, GuardedTrial x) →
      ∃ C : ℝ, ∀ x ∈ S, 0 < comparisonFactor x ∧ comparisonFactor x ≤ C) :=
  ⟨smap_comparison_factor,fun Q => ⟨Q.guarded.price_pos,fun _ => Q.marked_comparison⟩,
    fun _ => comparison_compact⟩

end
end StructureCompetition.PencilSelection
