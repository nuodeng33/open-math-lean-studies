module

public import StructureCompetition.PencilSelection.TestCoordinates

/-!
# A uniform ball avoiding every nonzero polynomial of bounded degree

SEVEN-COMPETITION.md §1. Compact induction replaces the derivative
bound by finitely many coefficient patches. The radius is chosen
before the polynomial and before the center or scale.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {d : ℕ} {f : E → ℝ} {s r : ℝ}

def TestHole (f : E → ℝ) (r : ℝ) :=
  ∃ x : E, ‖x‖ < 1/2 ∧ ∀ y ∈ Metric.ball x r, f y ≠ 0

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem TestHole.shrink (h : TestHole f r) (he : s ≤ r) : TestHole f s := by
  obtain ⟨x,hx,ha⟩ := h
  exact ⟨x,hx,fun y hy => ha y (Metric.ball_subset_ball he hy)⟩

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
include μ

theorem test_sphere_holes (d : ℕ) :
    ∃ r > (0:ℝ), ∀ w ∈ Metric.sphere (0 : TestVector E d) 1, TestHole (testIndex E d w).val r := by
  let P := fun S : Set (TestVector E d) =>
    ∃ r > (0:ℝ), ∀ w ∈ S, TestHole (testIndex E d w).val r
  apply (isCompact_sphere (0 : TestVector E d) 1).induction_on (p := P)
  · exact ⟨1,one_pos,fun _ h => (Set.notMem_empty _ h).elim⟩
  · rintro S T h ⟨r,hr,he⟩
    exact ⟨r,hr,fun _ hx => he _ (h hx)⟩
  · rintro S T ⟨r,hr,hS⟩ ⟨s,hs,hT⟩
    refine ⟨min r s,lt_min hr hs,fun w hw => ?_⟩
    rcases hw with hw|hw
    · exact (hS _ hw).shrink (min_le_left ..)
    exact (hT _ hw).shrink (min_le_right ..)
  intro w hw
  obtain ⟨U,hu,r,hr,x,hx,he⟩ := test_patch μ w hw
  exact ⟨U,mem_nhdsWithin_of_mem_nhds hu,r,hr,fun _ h => ⟨x,hx,he _ h⟩⟩

theorem test_holes (d : ℕ) :
    ∃ r > (0:ℝ), r ≤ 1/2 ∧ ∀ f ∈ testSpace E d, f ≠ 0 → TestHole f r := by
  obtain ⟨r,hr,he⟩ := test_sphere_holes μ d
  refine ⟨min r (1/2),lt_min hr (by norm_num),min_le_right ..,?_⟩
  intro f hf hn
  obtain ⟨v,hv⟩ := (testIndex E d).surjective ⟨f,hf⟩
  have hz : v ≠ 0 := by
    intro h
    rw [h,map_zero] at hv
    exact hn (congrArg Subtype.val hv.symm)
  have hh : ‖v‖⁻¹ • v ∈ Metric.sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  obtain ⟨x,hx,hu⟩ := (he _ hh).shrink (min_le_left r (1/2))
  refine ⟨x,hx,fun y hy hy' => hu _ hy ?_⟩
  rw [map_smul,hv]
  change ‖v‖⁻¹ * f y = 0
  rw [hy',mul_zero]

end
end StructureCompetition.PencilSelection
