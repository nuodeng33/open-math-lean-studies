module

public import StructureCompetition.SignedGluing.Perturbed

/-!
# Separation of the incompatible individual sign

FIVE-JOINT.md §§3–4. Given a change of the exceptional coefficient,
choose the endpoint whose actual fixed products have the wrong sign.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

theorem wrong_side (i : Bool) :
    epsilon (trials oppositeParams) ≤ rhoFive i (trials oppositeParams i) := by
  apply (epsilon_le _ i).trans
  apply worst_le
  intro j
  by_cases h : i = j
  · rw [h]
  have he : i = !j := by cases i <;> cases j <;> simp_all
  rw [he,opposite_free]
  exact rhoFive_nonneg _ _

theorem wrong_near (i : Bool) :
    ∀ᶠ η in 𝓝 (0:ℝ), 0 ≤ orient i η →
      epsilon (trials oppositeParams)/2 ≤
        gammaDist (examplePrefix η) (trials (perturbed η) i) := by
  have hc : Continuous (fun η => rhoFive i (trials (perturbed η) i)) :=
    (Metric.continuous_infDist_pt _).comp
      ((continuous_iff_continuousAt.mpr fun x => (trial_smooth i x).continuousAt).comp
        (show Continuous perturbed by unfold perturbed;fun_prop))
  have ht := (hc.tendsto 0).eventually_const_lt
    ((half_lt_self opposite_signed_pos).trans_le (wrong_side i))
  filter_upwards [ht,Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1/4)] with η he hb
  intro hs
  rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hb
  exact he.le.trans (signed_fixed (trials_weak (perturbed_box hb.le) i)
    (by rwa [example_eta]))

end
end StructureCompetition.SignedGluing
