module

public import StructureCompetition.CubicMenus.ClipDistance
public import StructureCompetition.Perturbation

/-!
# Uniform limit of the clipped cuts (CUBIC-MENUS §2)

Clipping at zero moves each point of the positive-height cut by at most
n^(1/t) b, without increasing its norm. This controls every target and
every menu capacity on a common compact test set.
-/

@[expose] public section

namespace StructureCompetition.CubicMenus

open MatrixPolynomial
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {a b t : ℝ}

lemma normCut_mono_height (ht : 1 ≤ t) (hab : a ≤ b) (p : Fin (n+1)) :
    normCut (𝕜 := 𝕜) ht a p ⊆ normCut ht b p := by
  apply Set.image_mono
  intro Y hY
  rw [mem_cut_iff] at hY ⊢
  exact fun i => ⟨fun hi => ((hY i).1 hi).trans hab,
    fun hi => (neg_le_neg hab).trans ((hY i).2 hi)⟩

lemma normCut_always_nonempty (ht : 1 ≤ t) (b : ℝ) (p : Fin (n+1)) :
    (normCut (𝕜 := 𝕜) ht b p).Nonempty :=
  ⟨_, (mem_normCut ht b p _).mpr (clipMatrix_mem_cut b p (0 : HermitianMat 𝕜 n))⟩

private lemma abs_clipValues_zero_le (p : Fin (n+1)) (y : Fin n → ℝ) (i : Fin n) :
    |clipValues 0 p y i| ≤ |y i| := by
  unfold clipValues
  rw [neg_zero]
  rcases le_total (y i) 0 with h|h
  · split <;> simp [min_eq_left h, max_eq_right h]
  · split <;> simp [min_eq_right h, max_eq_left h]

lemma norm_clipMatrix_zero_le (ht : 1 ≤ t) (p : Fin (n+1)) (Y : HermitianMat 𝕜 n) :
    ‖schattenEquiv 𝕜 n ht (clipMatrix 0 p Y)‖ ≤ ‖schattenEquiv 𝕜 n ht Y‖ := by
  have ht0 : 0 < t := by linarith
  rw [norm_schattenEquiv, norm_schattenEquiv, MatrixPolynomial.schattenNorm,
    MatrixPolynomial.schattenNorm, sortedEig_clipMatrix]
  refine Real.rpow_le_rpow (Finset.sum_nonneg (fun _ _ => by positivity)) ?_ (by positivity)
  exact Finset.sum_le_sum fun i _ =>
    Real.rpow_le_rpow (abs_nonneg _) (abs_clipValues_zero_le _ _ i) ht0.le

/-- Move a point of a cut into the limiting cut in the same eigenbasis. -/
theorem dist_clipMatrix_zero_le (ht : 1 ≤ t) (hb : 0 ≤ b) (p : Fin (n+1))
    {Y : HermitianMat 𝕜 n} (hY : Y ∈ cut b p) :
    dist (schattenEquiv 𝕜 n ht Y) (schattenEquiv 𝕜 n ht (clipMatrix 0 p Y)) ≤
      (n : ℝ) ^ (1/t) * b := by
  have ht0 : 0 < t := by linarith
  apply (Real.rpow_le_rpow_iff dist_nonneg (by positivity) ht0).mp
  rw [dist_clipMatrix_rpow, Real.mul_rpow (by positivity) hb,
    ← Real.rpow_mul (Nat.cast_nonneg n), one_div_mul_cancel ht0.ne', Real.rpow_one]
  have hs := (mem_cut_iff p Y).mp hY
  calc
    _ ≤ ∑ _ : Fin n, b ^ t := by
      apply Finset.sum_le_sum
      intro i _
      refine Real.rpow_le_rpow (clipExcess_nonneg _ _ _ i) ?_ ht0.le
      unfold clipExcess
      split
      · rename_i h
        exact max_le (by simpa using (hs i).1 h) hb
      · rename_i h
        exact max_le (by simpa using neg_le.mp ((hs i).2 (not_lt.mp h))) hb
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

theorem normCut_approx_zero (ht : 1 ≤ t) (hb : 0 ≤ b) (p : Fin (n+1))
    {x : Schatten 𝕜 n ht} (hx : x ∈ normCut ht b p) :
    ∃ z ∈ normCut ht 0 p, dist x z ≤ (n : ℝ) ^ (1/t) * b ∧ ‖z‖ ≤ ‖x‖ := by
  obtain ⟨Y, hY, rfl⟩ := hx
  exact ⟨_, (mem_normCut ht 0 p _).mpr (clipMatrix_mem_cut 0 p Y),
    dist_clipMatrix_zero_le ht hb p hY, norm_clipMatrix_zero_le ht p Y⟩

/-- Uniform Hausdorff control on every bounded ball, including at radius zero. -/
theorem hausdorffDist_normCut_ball_le (𝕜 : Type*) [RCLike 𝕜] (ht : 1 ≤ t)
    (hb : 0 ≤ b) (p : Fin (n+1)) (R : ℝ) :
    Metric.hausdorffDist (normCut (𝕜 := 𝕜) ht b p ∩ Metric.closedBall 0 R)
      (normCut ht 0 p ∩ Metric.closedBall 0 R) ≤ (n : ℝ) ^ (1/t) * b := by
  refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
  · rintro x ⟨hx, hR⟩
    obtain ⟨z, hz, hd, hn⟩ := normCut_approx_zero ht hb p hx
    refine ⟨z, ⟨hz, ?_⟩, hd⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hR ⊢
    exact hn.trans hR
  · rintro x ⟨hx, hR⟩
    exact ⟨x, ⟨normCut_mono_height ht hb p hx, hR⟩, by rw [dist_self]; positivity⟩

/-- Global uniform control of the distance functions, without restricting
the target to a ball. -/
theorem normCut_error_diff (ht : 1 ≤ t) (hb : 0 ≤ b) (p : Fin (n+1)) (x : Schatten 𝕜 n ht) :
    0 ≤ strategyErr (normCut ht 0) p x - strategyErr (normCut ht b) p x ∧
      strategyErr (normCut ht 0) p x - strategyErr (normCut ht b) p x ≤ (n : ℝ) ^ (1/t) * b := by
  obtain ⟨Y, rfl⟩ := (schattenEquiv 𝕜 n ht).surjective x
  rw [strategyErr_normCut_eq_dist_clip ht b, strategyErr_eq_infDist_S]
  constructor
  · apply sub_nonneg.mpr
    rw [← strategyErr_normCut_eq_dist_clip ht b, strategyErr_eq_infDist_S]
    exact Metric.infDist_le_infDist_of_subset (normCut_mono_height ht hb p)
      (normCut_always_nonempty ht 0 p)
  · let z := schattenEquiv 𝕜 n ht (clipMatrix b p Y)
    have hz : z ∈ normCut ht b p := (mem_normCut _ _ _ _).mpr (clipMatrix_mem_cut _ _ _)
    obtain ⟨w, hw, hd, -⟩ := normCut_approx_zero ht hb p hz
    rw [sub_le_iff_le_add']
    exact (Metric.infDist_le_dist_of_mem hw).trans
      ((dist_triangle _ z _).trans (add_le_add le_rfl hd))

/-- All positive menu capacities on every common nonempty compact
test set obey the same one-sided estimate. -/
theorem W_normCut_diff (ht : 1 ≤ t) (hb : 0 ≤ b) {K : Set (Schatten 𝕜 n ht)}
    (hK : IsCompact K) (hne : K.Nonempty) {j : ℕ} (hj : 1 ≤ j) :
    0 ≤ W (normCut ht 0) K j - W (normCut ht b) K j ∧
      W (normCut ht 0) K j - W (normCut ht b) K j ≤ (n : ℝ) ^ (1/t) * b := by
  constructor
  · exact sub_nonneg.mpr (W_le_of_domination _ _ hK hne (normCut_always_nonempty ht 0)
      (fun p => ⟨p, closure_mono (normCut_mono_height ht hb p)⟩) hj)
  · rw [sub_le_iff_le_add']
    have h := W_perturbation_one_way (normCut ht b) (normCut ht 0)
      (η := (n : ℝ) ^ (1/t) * b) (δ := 0) hK hK hne (fun y hy => ⟨y, hy, (dist_self _).le⟩)
      (fun p => ⟨p, fun y _ => sub_le_iff_le_add'.mp (normCut_error_diff ht hb p y).2⟩) hj
    simpa only [add_zero] using h

open Filter Topology

private lemma height_tendsto (n : ℕ) (t : ℝ) :
    Tendsto (fun b : ℝ => (n : ℝ) ^ (1/t) * b) (𝓝[>] 0) (𝓝 0) := by
  simpa using (tendsto_const_nhds (x := (n : ℝ) ^ (1/t))).mul
    (show Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)

/-- All ball radii and all cut labels share the same rate. -/
theorem tendstoUniformly_hausdorffDist_normCut (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (ht : 1 ≤ t) :
    TendstoUniformly (fun b (u : Fin (n+1) × ℝ) =>
      Metric.hausdorffDist (normCut (𝕜 := 𝕜) ht b u.1 ∩ Metric.closedBall 0 u.2)
        (normCut ht 0 u.1 ∩ Metric.closedBall 0 u.2))
      (fun _ => 0) (𝓝[>] (0 : ℝ)) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, (height_tendsto n t).eventually (gt_mem_nhds hε)]
    with b hb he u
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg Metric.hausdorffDist_nonneg]
  exact (hausdorffDist_normCut_ball_le 𝕜 ht (show 0 < b from hb).le u.1 u.2).trans_lt he

/-- Convergence is uniform over both cut labels and the entire target space. -/
theorem tendstoUniformly_normCut_error (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (ht : 1 ≤ t) :
    TendstoUniformly (fun b (u : Fin (n+1) × Schatten 𝕜 n ht) =>
      strategyErr (normCut ht b) u.1 u.2)
      (fun u => strategyErr (normCut ht 0) u.1 u.2) (𝓝[>] (0 : ℝ)) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, (height_tendsto n t).eventually (gt_mem_nhds hε)] with b hb he
  rintro ⟨p, x⟩
  obtain ⟨hl, hu⟩ := normCut_error_diff ht (show 0 < b from hb).le p x
  rw [Real.dist_eq, abs_of_nonneg hl]
  exact hu.trans_lt he

/-- The same estimate holds before optimization, for each prescribed menu. -/
theorem menuErr_normCut_diff (ht : 1 ≤ t) (hb : 0 ≤ b) {K : Set (Schatten 𝕜 n ht)}
    (hK : IsCompact K) (hne : K.Nonempty) (T : Finset (Fin (n+1))) (hT : T.Nonempty) :
    0 ≤ menuErr (normCut ht 0) K T hT - menuErr (normCut ht b) K T hT ∧
    menuErr (normCut ht 0) K T hT - menuErr (normCut ht b) K T hT ≤ (n : ℝ) ^ (1/t) * b := by
  constructor
  · rw [sub_nonneg, menuErr_le_iff _ hne _ _ _ hK]
    intro x hx
    refine le_trans ?_ (menuPointErr_le_menuErr _ hK T hT hx)
    exact Finset.inf'_mono_fun (fun p _ => sub_nonneg.mp (normCut_error_diff ht hb p x).1)
  · rw [sub_le_iff_le_add', menuErr_le_iff _ hne _ _ _ hK]
    intro x hx
    obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_inf' hT (fun p => strategyErr (normCut ht b) p x)
    have he' : menuPointErr (normCut ht b) T hT x = strategyErr (normCut ht b) p x := he
    have h := menuPointErr_le_menuErr (normCut ht b) hK T hT hx
    rw [he'] at h
    exact (Finset.inf'_le (fun q => strategyErr (normCut ht 0) q x) hp).trans
      ((sub_le_iff_le_add'.mp (normCut_error_diff ht hb p x).2).trans (add_le_add h le_rfl))

theorem tendstoUniformly_W_normCut (ht : 1 ≤ t) {K : Set (Schatten 𝕜 n ht)}
    (hK : IsCompact K) (hne : K.Nonempty) :
    TendstoUniformly (fun b (j : {j : ℕ // 1 ≤ j}) => W (normCut ht b) K j.val)
      (fun j => W (normCut ht 0) K j.val) (𝓝[>] (0 : ℝ)) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, (height_tendsto n t).eventually (gt_mem_nhds hε)] with b hb he j
  obtain ⟨hl, hu⟩ := W_normCut_diff ht (show 0 < b from hb).le hK hne j.property
  rw [Real.dist_eq, abs_of_nonneg hl]
  exact hu.trans_lt he

end StructureCompetition.CubicMenus
