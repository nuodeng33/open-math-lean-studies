module

public import StructureCompetition.Intrinsic.EmptyInterior
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! Distance vectors have empty interior in one extra coordinate by the Lipschitz dimension bound. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace PowerEstimate
open RealProjection Metric MeasureTheory Module
variable {n : ℕ} {Y : Type} [NormedAddCommGroup Y]

def distances (S : Fin n → Set Y) (y : Y) : Chain n := fun i => infDist y (S i)

lemma distances_lipschitz (S : Fin n → Set Y) : LipschitzWith 1 (distances S) := by
  refine LipschitzWith.of_dist_le_mul fun x y => (dist_pi_le_iff (by positivity)).mpr ?_
  exact fun i => (lipschitz_infDist_pt (S i)).dist_le_mul x y

variable [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

lemma empty_distances (S : Fin (n+1) → Set Y) (hn : finrank ℝ Y ≤ n) :
    interior (range (distances S)) = ∅ := by
  by_contra h
  have e := Real.dimH_of_nonempty_interior (Set.ne_empty_iff_nonempty.mp h)
  have le := (distances_lipschitz S).dimH_range_le
  rw [e,Real.dimH_univ_eq_finrank,finrank_fin_fun] at le
  exact (Nat.not_succ_le_self n) ((Nat.cast_le.mp le).trans hn)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem distance_gap (S : E → Fin (n+1) → Set Y) (hn : finrank ℝ Y ≤ n)
    (h : Semi (fun z : E × Chain (n+1) => z.2 ∈ range (distances (S z.1)))) :
    ∃ B : ℕ, 0 < B ∧ ∀ p : E, ∃ δ > (0:ℝ), ∀ y : Y, infDist y (S p 0) < δ →
      (∀ i, 0 < infDist y (S p i)) →
        ∃ i : Fin n, infDist y (S p i.castSucc)^B < infDist y (S p i.succ) := by
  obtain ⟨B,hB,hg⟩ := gap h
  refine ⟨B,hB,fun p => ?_⟩
  obtain ⟨δ,hδ,he⟩ := hg p (empty_distances (S p) hn)
  exact ⟨δ,hδ,fun y hy hp => he _ hy hp (mem_range_self y)⟩

end PowerEstimate

end
end StructureCompetition.Intrinsic
