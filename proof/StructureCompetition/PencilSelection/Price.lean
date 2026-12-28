module

public import StructureCompetition.PencilSelection.NearbyTrials

/-!
# The coefficient-only price exists and is bounded locally

PAIR-OBSTRUCTION.md §5. One global inequality in the trial
distance encodes both a local Lipschitz estimate and a far
estimate against zero. This definition requires no choice of
radius or chart witness as part of the raw pair.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {x : TrialSpace} {c : ℝ}

theorem GuardedTrial.local_cost (h : GuardedTrial x) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ComparisonCost y C := by
  obtain ⟨c,M,r,hc,hr,hm,hb⟩ := h.bounds
  have hp : 0 < r/2 := by positivity
  refine ⟨max c (M/(r/2)),?_⟩
  filter_upwards [Metric.ball_mem_nhds x hp] with y hy
  have hd := Metric.mem_ball.mp hy
  have hu : y ∈ Metric.ball x r := Metric.mem_ball.mpr (by linarith)
  refine ⟨hc.trans (le_max_left ..),fun z => ?_⟩
  rcases lt_or_ge (dist y z) (r/2) with hn|hn
  · have hz : z ∈ Metric.ball x r := by
      rw [Metric.mem_ball',dist_comm x z]
      have ht := dist_triangle z y x
      rw [dist_comm z y] at ht
      linarith
    exact Or.inr ⟨(hb z hz).1,((hb y hu).2.2 z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg)⟩
  left
  refine (hb y hu).2.1.trans ?_
  calc
    M = M/(r/2)*(r/2) := (div_mul_cancel₀ _ hp.ne').symm
    _ ≤ max c (M/(r/2))*dist y z :=
      mul_le_mul (le_max_right ..) hn hp.le (le_trans (by linarith : 0 ≤ c) (le_max_left ..))

theorem comparison_closed (x : TrialSpace) : IsClosed {c | ComparisonCost x c} := by
  have he : {c | ComparisonCost x c} = Set.Ici 1 ∩
      ⋂ y : TrialSpace, ({c | ‖response x‖ ≤ c*dist x y} ∪
        ({_c : ℝ | Usable (upper y) (lower y)} ∩
          {c | dist (response x) (response y) ≤ c*dist x y})) := by
    ext c
    simp only [ComparisonCost,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_Ici,
      Set.mem_iInter,Set.mem_union]
  rw [he]
  exact isClosed_Ici.inter (isClosed_iInter (fun _ =>
    (isClosed_le continuous_const (continuous_id.mul continuous_const)).union
    (isClosed_const.inter (isClosed_le continuous_const (continuous_id.mul continuous_const)))))

theorem comparison_lower (x : TrialSpace) : BddBelow {c | ComparisonCost x c} :=
  ⟨1,fun _ h => h.1⟩

theorem ComparisonCost.price (h : ComparisonCost x c) : comparisonPrice x ≤ c :=
  csInf_le (comparison_lower x) h

theorem GuardedTrial.cost (h : GuardedTrial x) : ComparisonCost x (comparisonPrice x) := by
  obtain ⟨C,hC⟩ := h.local_cost
  exact (comparison_closed x).csInf_mem ⟨C,hC.self_of_nhds⟩ (comparison_lower x)

theorem GuardedTrial.price_pos (h : GuardedTrial x) : 0 < comparisonFactor x :=
  mul_pos (by norm_num) (zero_lt_one.trans_le h.cost.1)

theorem GuardedTrial.local_bound (h : GuardedTrial x) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, comparisonFactor y ≤ C := by
  obtain ⟨c,hc⟩ := h.local_cost
  exact ⟨65*c,hc.mono (fun _ hy => mul_le_mul_of_nonneg_left hy.price (by norm_num))⟩

end
end StructureCompetition.PencilSelection
