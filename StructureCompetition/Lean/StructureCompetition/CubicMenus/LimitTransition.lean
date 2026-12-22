module

public import StructureCompetition.CubicMenus.LimitCubic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Exact discontinuity at zero (CUBIC-MENUS §2)

At positive parameter the two native cubic policies agree. Their common
limit is strictly larger than the zero-parameter error exactly for
capacities 1 through n on the unit sphere and the unit ball.
-/

@[expose] public section

namespace StructureCompetition.CubicMenus

open Filter Topology
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {a t : ℝ}

private lemma tends_to_value_iff {f : ℝ → ℝ} {L : ℝ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 L)) (h0 : f 0 = 0) :
    Tendsto f (𝓝[>] 0) (𝓝 (f 0)) ↔ L = 0 := by
  rw [h0]
  exact ⟨fun h => tendsto_nhds_unique hf h, fun h => h ▸ hf⟩

/-- The common right limit, its strict gap, and the exact criterion for
commutation with evaluation at zero. Both native component policies
are compared in the same Schatten target. -/
theorem cubic_noncommutation (ht : 1 ≤ t) (hn : 2 ≤ n)
    {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K) (hSK : Metric.sphere 0 1 ⊆ K)
    (hKB : K ⊆ Metric.closedBall 0 1) {j : ℕ} (hj : 1 ≤ j) :
    let R := fun a => W_R (cubic ht a) K j
    let M := fun a => W_M (cubic ht a) K j
    let L := W_R (squareEffective ht) K j
    R 0 = 0 ∧ M 0 = 0 ∧ W_M (squareEffective ht) K j = 0 ∧
    Tendsto R (𝓝[>] 0) (𝓝 L) ∧ Tendsto M (𝓝[>] 0) (𝓝 L) ∧
    (R 0 < L ↔ j ≤ n) ∧ (M 0 < L ↔ j ≤ n) ∧ (L = 0 ↔ n < j) ∧
    (Tendsto R (𝓝[>] 0) (𝓝 (R 0)) ↔ n < j) ∧
    (Tendsto M (𝓝[>] 0) (𝓝 (M 0)) ↔ n < j) := by
  intro R M L
  have hne := test_nonempty ht (show 0 < n by omega) hSK
  obtain ⟨hr, hm⟩ := cubic_zero_errors ht hK hne hj
  obtain ⟨hR, hM⟩ := cubic_tendsto_squareEffective ht hn hK hne hj
  have hL : (0 < L ↔ j ≤ n) ∧ (L = 0 ↔ n < j) := by
    rw [show L = _ from squareEffective_eq_sphere ht hn hK hSK hKB j]
    exact squareEffective_sphere_threshold 𝕜 ht hn hj
  refine ⟨hr, hm, squareEffective_stable_zero ht hn hne hj, hR, hM, ?_, ?_, hL.2,
    (tends_to_value_iff hR hr).trans hL.2, (tends_to_value_iff hM hm).trans hL.2⟩
  · exact (show R 0 = 0 from hr).symm ▸ hL.1
  · exact (show M 0 = 0 from hm).symm ▸ hL.1

/-- A direct specialization to the paper's two normalized tests. -/
theorem cubic_noncommutation_ball_sphere (𝕜 : Type*) [RCLike 𝕜] (ht : 1 ≤ t)
    (hn : 2 ≤ n) {j : ℕ} (hj : 1 ≤ j) :
    let L := W_R (squareEffective (𝕜 := 𝕜) (n := n) ht) (Metric.sphere 0 1) j
    ∀ K : Set (Schatten 𝕜 n ht), K = Metric.closedBall 0 1 ∨ K = Metric.sphere 0 1 →
      let R := fun a => W_R (cubic ht a) K j
      let M := fun a => W_M (cubic ht a) K j
      Tendsto R (𝓝[>] 0) (𝓝 L) ∧ Tendsto M (𝓝[>] 0) (𝓝 L) ∧
      (R 0 < L ↔ j ≤ n) ∧ (M 0 < L ↔ j ≤ n) ∧
      (Tendsto R (𝓝[>] 0) (𝓝 (R 0)) ↔ n < j) ∧
      (Tendsto M (𝓝[>] 0) (𝓝 (M 0)) ↔ n < j) := by
  intro L K h
  have hk : IsCompact K ∧ Metric.sphere 0 1 ⊆ K ∧ K ⊆ Metric.closedBall 0 1 := by
    rcases h with rfl|rfl
    · exact ⟨isCompact_closedBall _ _, Metric.sphere_subset_closedBall, Set.Subset.rfl⟩
    · exact ⟨isCompact_sphere _ _, Set.Subset.rfl, Metric.sphere_subset_closedBall⟩
  obtain ⟨-, -, -, hR, hM, hr, hm, -, he⟩ := cubic_noncommutation ht hn hk.1 hk.2.1 hk.2.2 hj
  rw [show L = _ from (squareEffective_eq_sphere ht hn hk.1 hk.2.1 hk.2.2 j).symm]
  exact ⟨hR, hM, hr, hm, he⟩

/-- Exact one-strategy limit in power form on both normalized tests. -/
theorem cubic_one_limit_rpow (ht : 1 ≤ t) (hn : 2 ≤ n)
    {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K) (hSK : Metric.sphere 0 1 ⊆ K)
    (hKB : K ⊆ Metric.closedBall 0 1) :
    let c := 1 - ((n / 2 : ℕ) : ℝ) / (n : ℝ)
    Tendsto (fun a => W_R (cubic ht a) K 1 ^ t) (𝓝[>] 0) (𝓝 c) ∧
    Tendsto (fun a => W_M (cubic ht a) K 1 ^ t) (𝓝[>] 0) (𝓝 c) := by
  intro c
  have hne := test_nonempty ht (show 0 < n by omega) hSK
  obtain ⟨hr, hm⟩ := cubic_tendsto_squareEffective ht hn hK hne (le_refl 1)
  have hc : W_R (squareEffective ht) K 1 ^ t = c := by
    rw [squareEffective_eq_sphere ht hn hK hSK hKB]
    exact squareEffective_sphere_one 𝕜 ht hn
  rw [← hc]
  exact ⟨hr.rpow_const (Or.inr (by linarith)), hm.rpow_const (Or.inr (by linarith))⟩

end StructureCompetition.CubicMenus
