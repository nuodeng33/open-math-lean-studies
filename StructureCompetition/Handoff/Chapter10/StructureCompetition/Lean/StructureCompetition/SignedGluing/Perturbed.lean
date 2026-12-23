module

public import StructureCompetition.SignedGluing.OppositeCosts

/-!
# Linear unsigned defects near the exceptional locus

FIVE-JOINT.md §4. The motion changes only the third coefficient of
the octic axis and keeps the free coordinates of the pair fixed.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def perturbed (η : ℝ) : Params := (η,0,0,0,1)

theorem perturbed_box {η : ℝ} (h : |η| ≤ 1/4) : perturbed η ∈ exampleBox :=
  ⟨abs_le.mp h,opposite_box.2⟩

theorem perturbed_distance (η : ℝ) : dist (perturbed η) oppositeParams = |η| := by
  rw [Prod.dist_eq]
  simp only [perturbed,oppositeParams,dist_self,dist_zero_right,Real.norm_eq_abs,
    max_eq_left (abs_nonneg η)]

theorem perturbed_lower : ∃ c > (0:ℝ), ∀ᶠ η in 𝓝 (0:ℝ),
    c ≤ jointError (perturbed η) := by
  refine ⟨jointError oppositeParams / 2,half_pos opposite_joint,?_⟩
  have hc : Continuous (fun η => jointError (perturbed η)) :=
    (Metric.continuous_infDist_pt jointImage).comp (example_continuous.comp
      (show Continuous perturbed by unfold perturbed;fun_prop))
  exact ((hc.tendsto 0).eventually_const_lt (half_lt_self opposite_joint)).mono fun _ h => h.le

theorem trial_smooth (i : Bool) (x : Params) :
    ContDiffAt ℝ 1 (fun y => trials y i) x := by
  cases i
  · exact sample_smooth (-1) x
  exact sample_smooth 1 x

theorem perturbed_single (i : Bool) : ∃ K : ℝ, 1 ≤ K ∧ ∀ η : ℝ, |η| ≤ 1/4 →
    rhoUnsigned (trials (perturbed η) i) ≤ K * |η| := by
  obtain ⟨K,hK,h⟩ := uniform_lipschitz example_compact (fun x _ => trial_smooth i x)
  refine ⟨K,hK,?_⟩
  intro η hη
  have ht : rhoUnsigned (trials (perturbed η) i) ≤ rhoUnsigned (trials oppositeParams i) +
      dist (trials (perturbed η) i) (trials oppositeParams i) :=
    Metric.infDist_le_infDist_add_dist
  rw [(opposite_failure i).1,zero_add] at ht
  rw [← perturbed_distance]
  exact ht.trans (h _ (perturbed_box hη) _ opposite_box)

end
end StructureCompetition.SignedGluing
