module

public import StructureCompetition.PencilSelection.SharedGuard
public import StructureCompetition.PencilSelection.PairDichotomy
public import StructureCompetition.ThreeShared.Nested

/-!
# An explicit guarded plane with strict two-output separation

THREE-SHARED.md §1. The sixty-five coefficient window agrees
with the variable-window construction at d = 64 for six gates.
The common flag is impossible there. This supplies a concrete
instance of the exact two-output dichotomy.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open SharedReadout ThreeShared

theorem six_window : programs 6 = family 64 6 := by
  ext S
  exact six_iff S

theorem shared_no_grass : image ThreeShared.W ∉ grass (programs 6) := by
  rw [six_window]
  intro h
  have hb := bounded_mono W_bound (by decide : 24 ≤ 64)
  exact no_flag (tower_admissible 0) 0
    (extract_flag (by decide : 2^6 ≤ 64) hb W_rank h)

theorem shared_pair_dichotomy {f g : ℝ[X]} (hf : f ∈ ThreeShared.W) (hg : g ∈ ThreeShared.W) :
    (0 < rho24 f g ↔ IndependentMod V f g) ∧
    (rho24 f g = 0 ↔ Joint24 f g) :=
  pair_dichotomy (P := ThreeShared.P) shared_standard ThreeShared.Q.residual
    A_square G_square shared_guards shared_no_grass hf hg

theorem shared_pair_positive : 0 < rho24 A G :=
  (shared_pair_dichotomy (plane_left ThreeShared.P A G) (plane_right ThreeShared.P A G)).1.mpr
    (shared_standard.independent ThreeShared.P)

end
end StructureCompetition.PencilSelection
