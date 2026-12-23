module

public import StructureCompetition.PencilSelection.ScaledFlag

/-!
# No simultaneous approximation at a restored target

ONE-DIRECTION-SHARED.md §§1–4. The shift and old readout disappear
at the level of the common plane. The output degrees in the approximating
programs are subject only to the ordinary six-gate bound.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open ThreeShared SharedReadout

variable {P : Prefix} {A G w : ℝ[X]} {Y : ℝ[X]} {d : ℝ}

theorem head_plane_le (hw : w ∈ P.V) (b : ℝ) :
    P.plane A G ≤ P.plane (A+C b*G+w) G := by
  let W := P.plane (A+C b*G+w) G
  have hh : A+C b*G+w ∈ W := plane_left _ _ _
  have hg : G ∈ W := plane_right _ _ _
  have hv : P.V ≤ W := V_le_plane _ _ _
  refine plane_le P hv ?_ hg
  simpa only [add_sub_cancel_right] using W.sub_mem (W.sub_mem hh (hv hw)) (mul_C_mem b hg)

abbrev chosenSpace (Y : ℝ[X]) (d : ℝ) :=
  (chosenPrefix Y d).plane (chosenFirst Y d) (chosenSecond Y d)

theorem TailData.dimension (h : TailData Y d) : finrank ℝ (chosenSpace Y d) = 8 :=
  rank_plane _ h.recipe.standard.deg1 h.recipe.standard.deg2

theorem TailData.no_flag (h : TailData Y d) : ¬Nonempty (MovingFlag 6 (chosenSpace Y d)) := by
  have ht := seed_isolated ⟨_,Metric.ball_subset_closedBall h.box⟩
  apply ht.scaled_flag (tailScale_pos h.negative).ne' h.dimension
  rw [chosenSpace,chosen_first_identity]
  exact head_plane_le h.offset _

theorem TailData.no_grass (h : TailData Y d) : image (chosenSpace Y d) ∉ grass (programs 6) := by
  rw [six_window]
  intro he
  exact h.no_flag (extract_flag (by decide : 2^6 ≤ 64)
    (bounded_plane _ h.recipe.standard.deg1 h.recipe.standard.deg2) h.dimension he)

theorem TailData.common (h : TailData Y d) : CommonCosts 6 (chosenSpace Y d) := by
  obtain ⟨S,_,hs,he⟩ := h.chosen.seven
  exact common_of_no_flag h.dimension h.no_flag ⟨S,hs,he⟩

theorem TailData.pairs (h : TailData Y d) {f g : ℝ[X]}
    (hf : f ∈ chosenSpace Y d) (hg : g ∈ chosenSpace Y d) :
    (0 < rho24 f g ↔ IndependentMod (chosenPrefix Y d).V f g) ∧ (rho24 f g = 0 ↔ Joint24 f g) :=
  pair_dichotomy h.recipe.standard h.recipe.residue h.recipe.square.1 h.recipe.square.2
    h.guards h.no_grass hf hg

theorem TailData.positive (h : TailData Y d) :
    0 < rho24 (chosenFirst Y d) (chosenSecond Y d) :=
  (h.pairs (plane_left _ _ _) (plane_right _ _ _)).1.mpr (h.recipe.standard.independent _)

end
end StructureCompetition.PencilSelection
