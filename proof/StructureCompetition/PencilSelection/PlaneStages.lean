module

public import StructureCompetition.PencilSelection.MovingSixth

/-!
# Lower stages of any limiting flag for a standard plane

ONE-DIRECTION-SHARED.md §1. The degree bounds together with rank
preservation force the first four subspaces. No residue or
factorization hypothesis is needed for this step.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open ThreeShared

variable {P : Prefix} {A G f : ℝ[X]}

theorem StandardPair.low_plane (h : StandardPair A G) (hf : f ∈ P.plane A G)
    (hd : f.natDegree < 20) : f ∈ P.V := by
  have hg : bounded (augment P.V G) 20 :=
    bounded_augment (bounded_mono (bounded_V P) (by decide)) h.deg2.le
  have hg' := drop_top hg (by rw [h.deg1];decide) hf (by rw [h.deg1];omega)
  exact drop_top (bounded_V P) (by rw [h.deg2];decide) hg' (by rwa [h.deg2])

theorem StandardPair.low_octic (h : StandardPair A G) (hf : f ∈ P.plane A G)
    (hd : f.natDegree < 12) : f ∈ P.U :=
  drop_top (bounded_U P) (by rw [degree_T];decide) (h.low_plane hf (by omega)) (by rwa [degree_T])

theorem StandardPair.low_start (h : StandardPair A G) (hf : f ∈ P.plane A G)
    (hd : f.natDegree < 8) : f ∈ early :=
  drop_top (program_degree program_early) (by rw [degree_H];decide)
    (h.low_octic hf (by omega)) (by rwa [degree_H])

variable (D : MovingFlag 6 (P.plane A G))

theorem plane_limit_degree (i : ℕ) (hi : i ≤ 6) : bounded (limits (D.layer i)) (2^i) :=
  limits_bound (fun n => program_degree (D.runs i hi n))

theorem StandardPair.limit_E (h : StandardPair A G) : limits (D.layer 2) = early := by
  apply eq_of_le_of_finrank_le
  · intro p hp
    exact h.low_start (D.inside 2 (by decide) hp)
      ((plane_limit_degree D 2 (by decide) _ hp).trans_lt (by decide))
  rw [rank_early]
  exact D.large 2 (by decide)

theorem StandardPair.limit_U (h : StandardPair A G) : limits (D.layer 3) = P.U := by
  apply eq_of_le_of_finrank_le
  · intro p hp
    exact h.low_octic (D.inside 3 (by decide) hp)
      ((plane_limit_degree D 3 (by decide) _ hp).trans_lt (by decide))
  rw [rank_U]
  exact D.large 3 (by decide)

theorem StandardPair.limit_V (h : StandardPair A G) : limits (D.layer 4) = P.V := by
  apply eq_of_le_of_finrank_le
  · intro p hp
    exact h.low_plane (D.inside 4 (by decide) hp)
      ((plane_limit_degree D 4 (by decide) _ hp).trans_lt (by decide))
  rw [rank_V]
  exact D.large 4 (by decide)

theorem StandardPair.limit_W (h : StandardPair A G) : limits (D.layer 6) = P.plane A G := by
  apply eq_of_le_of_finrank_le (D.inside 6 (by decide))
  rw [rank_plane P h.deg1 h.deg2]
  exact D.large 6 (by decide)

end
end StructureCompetition.PencilSelection
