import BothFactors
import StructureCompetition.PencilSelection.FiveTail
import StructureCompetition.PencilSelection.SelectedPlane

namespace Ch10Closure.OneDirection
open Polynomial Ch10Closure.PromotionFullRank StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

open Filter Topology
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

def PrintedBounds (x : List ℝ) : Prop :=
  let l := rHeadVals x
  let α := rAlpha l
  let β := rBeta l
  let Q := rq α β
  (9/10:ℝ) < |rThird l| ∧ (12/100:ℝ) < |rAt l 5| ∧ (6/100:ℝ) < |rAt l 6| ∧
    (4/10000:ℝ) < |rDet l α β (rK (rGHead x) Q) (rM (rGHead x) Q)|

def Linked (Y : ℝ[X]) (d : ℝ) : Prop :=
  let z := tailSeed Y d
  let x := listSeed z
  let r := tailScale d
  OriginalBox x ∧ PrintedBounds x ∧ (chosenPrefix Y d).d = d ∧
    chosenFirst Y d = dilate r 24 (realF x) ∧
    chosenSecond Y d = dilate r 20 (realG x) ∧
    Y = dilate r 44 (realTarget x) ∧
    SelectedPlane Y (chosenPrefix Y d) (chosenFirst Y d) (chosenSecond Y d) (chosenOld Y d)

theorem linked_at {Y : ℝ[X]} {d : ℝ} (h : TailData Y d) : Linked Y d := by
  have small : ‖seedMap (tailSeed Y d)‖ ≤ targetRadius := by
    rw [h.seed_value]
    exact h.small
  have hx := original_box_of_solution certified_system
    (Metric.ball_subset_closedBall h.box) small
  refine ⟨hx,original_box_guards _ hx,h.quartic,?_,?_,?_,h.selected⟩
  · exact congrArg (dilate (tailScale d) 24) (odF_poly (tailSeed Y d)).symm
  · exact congrArg (dilate (tailScale d) 20) (odG_poly (tailSeed Y d)).symm
  · rw [odTarget_poly,seedY,dilate_add,show 44=24+20 from rfl,dilate_mul]
    exact h.value

theorem linked_bounded_tail (M : ℝ) :
    ∀ᶠ d in atBot, ∀ Y : ℝ[X], centered44 Y → ‖lowTarget Y‖ ≤ M → Linked Y d :=
  (bounded_tail M).mono fun _ hd _ hy hb => linked_at (hd _ hy hb)

theorem linked_every_target {Y : ℝ[X]} (hy : centered44 Y) :
    ∀ᶠ d in atBot, Linked Y d :=
  (linked_bounded_tail ‖lowTarget Y‖).mono fun _ hd => hd _ hy le_rfl

#print axioms linked_every_target
end
end Ch10Closure.OneDirection
