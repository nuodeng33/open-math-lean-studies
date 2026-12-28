module

public import StructureCompetition.PencilSelection.OnlyMark

/-!
# Exactly two analytic rules at every restored solution

PENCIL-SELECTION.md §3. The unique mark shifts by the negative of
the restored coefficient of the lower pencil member. Its old-space
offset has no effect. The lower member itself is never a product.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {Y : ℝ[X]} {d t : ℝ}

theorem TailData.only_head (h : TailData Y d)
    (hp : oneProduct (chosenPrefix Y d).V (chosenHead Y d+C t*chosenSecond Y d)) : t=0 :=
  normalized_scale ⟨_,Metric.ball_subset_closedBall h.box⟩ (tailScale_pos h.negative).ne' hp

theorem TailData.mark_value (h : TailData Y d)
    (hm : mark (chosenPrefix Y d) (chosenFirst Y d) (chosenSecond Y d) t) :
    t = -chosenShift Y d := by
  rw [chosen_first_identity] at hm
  exact eq_neg_of_add_eq_zero_left (h.only_head (mark_product _ (original_mark h.offset hm)))

theorem TailData.only_mark (h : TailData Y d) (t : ℝ) :
    mark (chosenPrefix Y d) (chosenFirst Y d) (chosenSecond Y d) t ↔ t = -chosenShift Y d := by
  refine ⟨h.mark_value,fun ht => ?_⟩
  obtain ⟨a,ha⟩ := h.recipe.marked
  rwa [ht,← h.mark_value ha]

theorem TailData.no_lower (h : TailData Y d) :
    ¬oneProduct (chosenPrefix Y d).V (chosenSecond Y d) := by
  intro hp
  have hs := (tailScale_pos h.negative).ne'
  have hm := (hp.constant ((tailScale d)^4)).scale (inv_ne_zero hs)
  rw [chosenPrefix,chosenSecond,scaledPrefix_back hs,dilate_offset (by decide : 20 ≤ 24),
    dilate_back hs,show (tailScale d)⁻¹^(24-20)*(tailScale d)^4=1 by
      rw [show 24-20=4 from rfl,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hs)],map_one,one_mul] at hm
  exact (normalized_only ⟨_,Metric.ball_subset_closedBall h.box⟩).2 hm

theorem TailData.no_rule (h : TailData Y d) :
    ¬OnePositionRule (chosenPrefix Y d) (chosenFirst Y d) (chosenSecond Y d) := by
  have hs := h.recipe.standard
  exact one_position_impossible hs.first hs.deg1 hs.second hs.deg2 fun _ _ hx hy =>
    (h.mark_value hx).trans (h.mark_value hy).symm

theorem two_rules_required (h : centered44 Y) :
    ∃ (P : Prefix) (F G w : ℝ[X]), ChosenPencil Y P F G w ∧
      (∃! t, mark P F G t) ∧ ¬oneProduct P.V G ∧
      (∀ R, TwoRules P F G R ∧ FiniteArcs P F G R) ∧ ¬OnePositionRule P F G := by
  obtain ⟨d,hd⟩ := (one_direction_target h).exists
  exact ⟨_,_,_,_,hd.chosen,⟨_,(hd.only_mark _).2 rfl,fun _ => hd.mark_value⟩,
    hd.no_lower,fun R => ⟨hd.two_rules R,(hd.two_rules R).arcs⟩,hd.no_rule⟩

end
end StructureCompetition.PencilSelection
