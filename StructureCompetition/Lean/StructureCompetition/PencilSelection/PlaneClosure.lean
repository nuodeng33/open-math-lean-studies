module

public import StructureCompetition.PencilSelection.PlaneNormal

/-!
# Excluding arbitrary six-gate limits for every normalized seed

ONE-DIRECTION-SHARED.md §§1–4. Compactness gives a single flag. Its
fifth limit must be the old space plus the first member, forcing the
second member into the impossible projected sixth gate.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open ThreeShared SharedReadout

variable {P : Prefix} {A G : ℝ[X]}

theorem IsolatedPair.limit_fifth (h : IsolatedPair P A G) (D : MovingFlag 6 (P.plane A G)) :
    limits (D.layer 5) = augment P.V A := by
  have hn := h.standard.normal D
  have ht := Eventually.of_forall (f := atTop) (D.next 4 (by decide))
  apply eq_of_le_of_finrank_le
  · exact fun _ hf => h.fifth_subset hn ht (D.inside 5 (by decide) hf) hf
  have ha : A ∉ P.V := above_bound (bounded_V P) (by rw [h.standard.deg1];decide)
  rw [rank_augment ha,rank_V]
  exact D.large 5 (by decide)

theorem IsolatedPair.no_flag (h : IsolatedPair P A G) :
    ¬Nonempty (MovingFlag 6 (P.plane A G)) := by
  rintro ⟨D⟩
  have ha : A ∈ limits (D.layer 5) := by rw [h.limit_fifth D];exact new_mem _ _
  have hg : G ∈ limits (D.layer 6) := by rw [h.standard.limit_W D];exact plane_right _ _ _
  exact h.sixth_impossible (h.standard.normal D) (Eventually.of_forall (D.next 4 (by decide)))
    (Eventually.of_forall (D.next 5 (by decide))) ha hg

theorem IsolatedPair.no_grass (h : IsolatedPair P A G) :
    image (P.plane A G) ∉ grass (programs 6) := by
  rw [six_window]
  intro he
  exact h.no_flag (extract_flag (by decide : 2^6 ≤ 64)
    (bounded_plane P h.standard.deg1 h.standard.deg2)
    (rank_plane P h.standard.deg1 h.standard.deg2) he)

theorem normalized_no_grass (z : InBox) :
    image ((seedPrefix z.val).plane (seedA z.val) (seedG z.val)) ∉ grass (programs 6) :=
  (seed_isolated z).no_grass

end
end StructureCompetition.PencilSelection
