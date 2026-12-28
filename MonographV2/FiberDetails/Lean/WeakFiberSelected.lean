import WeakFiberSection
import StructureCompetition.PencilSelection.SelectedPlane

/-! The same pencil works simultaneously for the direction theorem and
the regular 45-dimensional weak family, at every target on the tail. -/
namespace StructureCompetition.PencilSelection.WeakFiber
open Polynomial Module Filter Topology
open scoped ContDiff Polynomial
noncomputable section

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
theorem chosen_patch {Y : ℝ[X]} {d : ℝ} (hy : centered44 Y) (h : TailData Y d) :
    let x := liftSeed (tailSeed Y d)
    let r := tailScale d
    dataAt r x = (chosenPrefix Y d,chosenFirst Y d,chosenSecond Y d,chosenOld Y d) ∧
    PhysicalPatch Y r x := by
  have inside : tailSeed Y d ∈ jetBox seedCenter := Metric.ball_subset_closedBall h.box
  have sign : (seedPrefix (tailSeed Y d)).h ≠ 0 := (seed_residue inside).ne
  have smooth : DifferentiableAt ℝ seedMap (tailSeed Y d) :=
    seed_analytic.differentiable (by simp) _
  have patch := patch_on_level hy (tailScale_pos h.negative).ne' (tailSeed Y d)
    sign smooth h.regular h.value
  refine ⟨?_,patch⟩
  simp only [dataAt,prefixAt,firstAt,secondAt,oldAt,head_lift,high_lift,low_lift,residue_lift,
    chosenPrefix,chosenFirst,chosenSecond,chosenOld]

theorem selected_regular_tail (M : ℝ) :
    ∀ᶠ d in atBot, ∀ Y : ℝ[X], centered44 Y → ‖lowTarget Y‖ ≤ M →
      let x := liftSeed (tailSeed Y d)
      let r := tailScale d
      (prefixAt r x).d = d ∧ PhysicalPatch Y r x ∧
        SelectedPlane Y (prefixAt r x) (firstAt r x) (secondAt r x) (oldAt r x) := by
  filter_upwards [bounded_tail M] with d hd Y hy hb
  have h := hd Y hy hb
  refine ⟨h.quartic,(chosen_patch hy h).2,?_⟩
  simp only [prefixAt,firstAt,secondAt,oldAt,head_lift,high_lift,low_lift,residue_lift]
  exact h.selected

theorem selected_regular_patch {Y : ℝ[X]} (hy : centered44 Y) :
    ∃ (r : ℝ) (x : Input),
      PhysicalPatch Y r x ∧
      SelectedPlane Y (prefixAt r x) (firstAt r x) (secondAt r x) (oldAt r x) := by
  obtain ⟨d,hd⟩ := (selected_regular_tail ‖lowTarget Y‖).exists
  exact ⟨tailScale d,liftSeed (tailSeed Y d),(hd Y hy le_rfl).2⟩

#print axioms selected_regular_tail
#print axioms selected_regular_patch
end
end StructureCompetition.PencilSelection.WeakFiber
