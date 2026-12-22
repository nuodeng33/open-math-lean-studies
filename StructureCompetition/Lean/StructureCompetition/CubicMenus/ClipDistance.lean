module

public import StructureCompetition.CubicMenus.ClipMatrix

/-!
# Exact Schatten distance to one cut (CUBIC-MENUS §2)

This is the distance to the actual cut in the transported norm. The
optimizer is attained in the target eigenbasis. For a nonnegative band,
the two tails cannot both contribute at a fixed cut.
-/

@[expose] public section

namespace StructureCompetition.CubicMenus

open MatrixPolynomial
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {b t : ℝ}

theorem clipMatrix_minimizes (ht : 1 ≤ t) (p : Fin (n+1)) (Y Z : HermitianMat 𝕜 n)
    (hZ : Z ∈ cut b p) :
    dist (schattenEquiv 𝕜 n ht Y) (schattenEquiv 𝕜 n ht (clipMatrix b p Y)) ≤
      dist (schattenEquiv 𝕜 n ht Y) (schattenEquiv 𝕜 n ht Z) := by
  apply (Real.rpow_le_rpow_iff dist_nonneg dist_nonneg (by linarith : 0 < t)).mp
  rw [dist_clipMatrix_rpow]
  exact clipExcess_sum_le_dist_rpow ht p Y Z hZ

/-- The infimum over a full cut is attained in the target eigenbasis. -/
theorem strategyErr_normCut_eq_dist_clip (ht : 1 ≤ t) (b : ℝ) (p : Fin (n+1))
    (Y : HermitianMat 𝕜 n) :
    strategyErr (normCut ht b) p (schattenEquiv 𝕜 n ht Y) =
      dist (schattenEquiv 𝕜 n ht Y) (schattenEquiv 𝕜 n ht (clipMatrix b p Y)) := by
  have hmem := (mem_normCut ht b p _).mpr (clipMatrix_mem_cut b p Y)
  rw [strategyErr_eq_infDist_S]
  refine le_antisymm (Metric.infDist_le_dist_of_mem hmem) ?_
  apply (Metric.le_infDist ⟨_, hmem⟩).mpr
  rintro _ ⟨Z, hZ, rfl⟩
  exact clipMatrix_minimizes ht p Y Z hZ

theorem strategyErr_normCut_rpow_excess (ht : 1 ≤ t) (b : ℝ) (p : Fin (n+1))
    (Y : HermitianMat 𝕜 n) :
    strategyErr (normCut ht b) p (schattenEquiv 𝕜 n ht Y) ^ t =
      ∑ i, clipExcess b p Y.sortedEig i ^ t := by
  rw [strategyErr_normCut_eq_dist_clip, dist_clipMatrix_rpow]

/-- If the left block exceeds the upper cap, the right block already
satisfies the lower floor, and conversely. -/
lemma clip_one_side (hb : 0 ≤ b) (p : Fin (n+1)) {y : Fin n → ℝ} (hy : Monotone y) :
    (∀ i : Fin n, i.val < n - p.val → y i ≤ b) ∨
    (∀ i : Fin n, n - p.val ≤ i.val → -b ≤ y i) := by
  by_cases h : ∀ i : Fin n, i.val < n - p.val → y i ≤ b
  · exact Or.inl h
  push Not at h
  obtain ⟨i, hi, hx⟩ := h
  refine Or.inr (fun j hj => ?_)
  exact (neg_le_self hb).trans (hx.le.trans (hy (Fin.mk_le_mk.mpr (hi.le.trans hj))))

/-- Positive excess after retaining the largest p entries. -/
noncomputable def highTail (b t : ℝ) (x : Fin n → ℝ) (p : ℕ) : ℝ :=
  ∑ i : Fin n with i.val < n-p, max (x i - b) 0 ^ t

/-- Negative excess after retaining the smallest q entries. -/
noncomputable def lowTail (b t : ℝ) (x : Fin n → ℝ) (q : ℕ) : ℝ :=
  ∑ i : Fin n with q ≤ i.val, max (-x i - b) 0 ^ t

/-- At a nonnegative band the two tails cannot be positive together. -/
theorem highTail_or_lowTail_zero (ht : 1 ≤ t) (hb : 0 ≤ b) (p : Fin (n+1))
    {y : Fin n → ℝ} (hy : Monotone y) :
    highTail b t y p.val = 0 ∨ lowTail b t y (n-p.val) = 0 := by
  have ht0 : 0 < t := by linarith
  rcases clip_one_side hb p hy with h|h
  · left
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [max_eq_right (sub_nonpos.mpr (h i (Finset.mem_filter.mp hi).2)), Real.zero_rpow ht0.ne']
  · right
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [max_eq_right (sub_nonpos.mpr (neg_le.mp (h i (Finset.mem_filter.mp hi).2))),
      Real.zero_rpow ht0.ne']

/-- The single-cut error power and the mutually exclusive tail masses. -/
theorem strategyErr_normCut_rpow_tails (ht : 1 ≤ t) (hb : 0 ≤ b) (p : Fin (n+1))
    (Y : HermitianMat 𝕜 n) :
    let u := highTail b t Y.sortedEig p.val
    let v := lowTail b t Y.sortedEig (n-p.val)
    strategyErr (normCut ht b) p (schattenEquiv 𝕜 n ht Y) ^ t = u + v ∧
      (u = 0 ∨ v = 0) := by
  refine ⟨?_, highTail_or_lowTail_zero ht hb p Y.sortedEig_monotone⟩
  rw [strategyErr_normCut_rpow_excess]
  simp only [clipExcess, ite_pow, Finset.sum_ite, not_lt, highTail, lowTail]

/-- The distance power is the sum of the two thresholded tail masses. -/
theorem strategyErr_normCut_eq_tails (ht : 1 ≤ t) (hb : 0 ≤ b) (p : Fin (n+1))
    (Y : HermitianMat 𝕜 n) :
    strategyErr (normCut ht b) p (schattenEquiv 𝕜 n ht Y) ^ t =
      highTail b t Y.sortedEig p.val + lowTail b t Y.sortedEig (n-p.val) :=
  (strategyErr_normCut_rpow_tails ht hb p Y).1

/-- Exact single-cut formula in increasing eigenvalue order. The formula
includes p=0, p=n, and equality at a cap. -/
theorem strategyErr_normCut_rpow (ht : 1 ≤ t) (hb : 0 ≤ b) (p : Fin (n+1))
    (Y : HermitianMat 𝕜 n) :
    strategyErr (normCut ht b) p (schattenEquiv 𝕜 n ht Y) ^ t =
      ∑ i : Fin n, if i.val < n - p.val then max (Y.sortedEig i - b) 0 ^ t
        else max (-Y.sortedEig i - b) 0 ^ t := by
  rw [strategyErr_normCut_eq_tails ht hb p Y, Finset.sum_ite]
  simp only [not_lt, highTail, lowTail]

end StructureCompetition.CubicMenus
