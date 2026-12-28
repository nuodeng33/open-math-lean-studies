module

public import StructureCompetition.SignedGluing.RegularRule

/-!
# Bounded lifting constants on regular compact sets

SIGNED-GLUING.md §4. The lift is evaluated only on a compact box
containing the two recovered values, the transported old readout and
all intervening scalar changes needed for the estimate.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

structure LiftBound (z : Code) (K M : ℝ) : Prop where
  one : 1 ≤ M
  size : ‖(scalarLift (z,0,z.1)).1‖ ≤ M
  variation : ∀ (a : ℝ) (y : TestPair), |a| ≤ K → dist z.1 y ≤ K →
    dist (scalarLift (z,0,z.1)) (scalarLift (z,a,y)) ≤ M * max |a| (dist z.1 y)

def liftBox (B : Set Code) (K : ℝ) : Set LiftArgs :=
  B ×ˢ Metric.closedBall (0:ℝ) K ×ˢ Metric.cthickening (K+1) (Prod.fst '' B)

variable {B : Set Code} {K M : ℝ}

theorem lift_box {z : Code} (hz : z ∈ B) {a : ℝ} {y : TestPair}
    (ha : |a| ≤ K) (hy : dist z.1 y ≤ K) : (z,a,y) ∈ liftBox B K := by
  refine ⟨hz,?_,?_⟩
  · rwa [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
  apply Metric.thickening_subset_cthickening
  refine Metric.mem_thickening_iff.mpr ⟨z.1,⟨z,hz,rfl⟩,?_⟩
  rw [dist_comm]
  exact hy.trans_lt (lt_add_one _)

theorem lift_bound (hB : IsCompact B) (hr : ∀ z ∈ B, ready z) (hk : 1 ≤ K) :
    ∃ M : ℝ, ∀ z ∈ B, LiftBound z K M := by
  have hc : IsCompact (liftBox B K) :=
    hB.prod ((isCompact_closedBall (0:ℝ) K).prod (hB.image continuous_fst).cthickening)
  obtain ⟨M,hM,hm⟩ := uniform_smooth hc (fun _ hx => scalar_smooth (hr _ hx.1))
  refine ⟨M,fun z hz => ?_⟩
  have hp := zero_le_one.trans hk
  have hi := hm (z,0,z.1) (lift_box hz (by rwa [abs_zero]) (by rwa [dist_self]))
  refine ⟨hM,?_,?_⟩
  · have h := hi.1
    rw [Prod.norm_def] at h
    exact (max_le_iff.mp h).1
  intro a y ha hy
  have h := hi.2 (z,a,y) (lift_box hz ha hy)
  have he : dist ((z,0,z.1) : LiftArgs) (z,a,y) = max |a| (dist z.1 y) := by
    rw [Prod.dist_eq,dist_self,Prod.dist_eq]
    change max 0 (max (dist (0:ℝ) a) (dist z.1 y)) = _
    rw [dist_zero_left,Real.norm_eq_abs,max_eq_right (le_max_of_le_left (abs_nonneg _))]
  rwa [he] at h

end
end StructureCompetition.SignedGluing
