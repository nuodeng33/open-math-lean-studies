module

public import StructureCompetition.SignedGluing.WrongSide

/-!
# Joint and individual sharpness for unsigned tests

FIVE-JOINT.md §§2–4. Both defects are linear from above in |η|,
but at least one fixed-prefix distance and the unrestricted six-gate
cost are bounded below uniformly. The same examples work for both signs.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

theorem unsigned_sharp :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ c > (0:ℝ), ∃ δ > (0:ℝ), ∀ η : ℝ, |η| < δ →
      let x := perturbed η
      x ∈ exampleBox ∧ residue (examplePrefix η) = η ∧
      (∀ i, trials x i ∈ testBox ∧ TestPoint (examplePrefix η) (trials x i) ∧
        rhoUnsigned (trials x i) ≤ K*|η|) ∧
      c ≤ jointError x ∧ ∀ i, 0 ≤ orient i η →
        c ≤ gammaDist (examplePrefix η) (trials x i) := by
  obtain ⟨K₁,h₁,left⟩ := perturbed_single false
  obtain ⟨K₂,_,right⟩ := perturbed_single true
  obtain ⟨c,hc,low⟩ := perturbed_lower
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
    (low.and ((wrong_near false).and (wrong_near true)))
  refine ⟨max K₁ K₂,h₁.trans (le_max_left ..),min c (epsilon (trials oppositeParams)/2),
    lt_min hc (half_pos opposite_signed_pos),min δ (1/4),lt_min hδ (by norm_num),?_⟩
  intro η hη
  obtain ⟨hδ',hη'⟩ := lt_min_iff.mp hη
  obtain ⟨hl,ha,hb⟩ := h (y:=η) (by rwa [dist_zero_right,Real.norm_eq_abs])
  have hx := perturbed_box hη'.le
  refine ⟨hx,example_eta η,?_,(min_le_left ..).trans hl,?_⟩
  · intro i
    refine ⟨trials_box hx _,trials_weak hx _,?_⟩
    cases i
    · exact (left _ hη'.le).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _))
    exact (right _ hη'.le).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _))
  intro i hi
  apply (min_le_right ..).trans
  cases i
  · exact ha hi
  exact hb hi

end
end StructureCompetition.SignedGluing
