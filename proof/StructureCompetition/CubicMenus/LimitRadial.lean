module

public import StructureCompetition.CubicMenus.ClipDistance
public import StructureCompetition.CubicMenus.Exact

/-!
# Radial reduction for every clipped menu (CUBIC-MENUS §§1–2)

Contraction by a nonnegative scalar at most one preserves each cut.
Consequently every target in the ball has a single radial witness on
the sphere that works for all the cuts simultaneously.
-/

@[expose] public section

namespace StructureCompetition.CubicMenus

open MatrixPolynomial
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {a b t : ℝ}

/-- The cuts are star-shaped about zero even when the band is nonzero. -/
theorem smul_mem_normCut (ht : 1 ≤ t) (hb : 0 ≤ b) (p : Fin (n+1))
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) {x : Schatten 𝕜 n ht}
    (hx : x ∈ normCut ht b p) : r • x ∈ normCut ht b p := by
  obtain ⟨Y, hY, rfl⟩ := hx
  let X : HermMat 𝕜 n := ⟨Y.val, Y.property⟩
  let Z : HermitianMat 𝕜 n := ⟨(r • X).val, (r • X).property⟩
  have he (i : Fin n) : Z.sortedEig i = r * Y.sortedEig i := by
    have hh := eigDesc_smul_nonneg hr X i.rev
    have hZ : HermMat.eigDesc (r • X) i.rev = Z.sortedEig i.rev.rev :=
      eigDesc_eq_sortedEig_rev Z i.rev
    rw [hZ, eigDesc_eq_sortedEig_rev Y, Fin.rev_rev] at hh
    exact hh
  refine ⟨Z, (mem_cut_iff p Z).mpr ?_, rfl⟩
  have hs := (mem_cut_iff p Y).mp hY
  have hrb : r*b ≤ b := mul_le_of_le_one_left hb hr1
  intro i
  rw [he]
  constructor
  · intro hi
    exact (mul_le_mul_of_nonneg_left ((hs i).1 hi) hr).trans hrb
  · intro hi
    have h := mul_le_mul_of_nonneg_left ((hs i).2 hi) hr
    rw [mul_neg] at h
    exact (neg_le_neg hrb).trans h

theorem strategyErr_normCut_smul_le (ht : 1 ≤ t) (hb : 0 ≤ b) (p : Fin (n+1))
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (x : Schatten 𝕜 n ht) :
    strategyErr (normCut ht b) p (r • x) ≤ strategyErr (normCut ht b) p x := by
  obtain ⟨Y, rfl⟩ := (schattenEquiv 𝕜 n ht).surjective x
  let z := schattenEquiv 𝕜 n ht (clipMatrix b p Y)
  have hz : z ∈ normCut ht b p := (mem_normCut ht b p _).mpr (clipMatrix_mem_cut b p Y)
  rw [strategyErr_eq_infDist_S, strategyErr_normCut_eq_dist_clip]
  refine (Metric.infDist_le_dist_of_mem (smul_mem_normCut ht hb p hr hr1 hz)).trans ?_
  change dist (r • schattenEquiv 𝕜 n ht Y) (r • z) ≤ dist (schattenEquiv 𝕜 n ht Y) z
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
  exact mul_le_of_le_one_left (norm_nonneg _) hr1

/-- A single sphere target dominates the given ball target for all labels. -/
theorem normCut_radial_witness (ht : 1 ≤ t) (hb : 0 ≤ b) (hn : 0 < n)
    {x : Schatten 𝕜 n ht} (hx : x ∈ Metric.closedBall 0 1) :
    ∃ y ∈ Metric.sphere (0 : Schatten 𝕜 n ht) 1, ∀ p : Fin (n+1),
      strategyErr (normCut ht b) p x ≤ strategyErr (normCut ht b) p y := by
  have hex : ∃ y ∈ Metric.sphere (0 : Schatten 𝕜 n ht) 1, ‖x‖ • y = x := by
    by_cases h : x = 0
    · obtain ⟨y, hy⟩ := test_nonempty (𝕜 := 𝕜) ht hn Set.Subset.rfl
      exact ⟨y, hy, by simp [h]⟩
    · refine ⟨‖x‖⁻¹ • x, ?_, smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  obtain ⟨y, hy, he⟩ := hex
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  refine ⟨y, hy, fun p => ?_⟩
  have h := strategyErr_normCut_smul_le ht hb p (norm_nonneg x) hx y
  rwa [he] at h

theorem menuErr_normCut_eq_sphere (ht : 1 ≤ t) (hb : 0 ≤ b) (hn : 0 < n)
    {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K) (hSK : Metric.sphere 0 1 ⊆ K)
    (hKB : K ⊆ Metric.closedBall 0 1) (T : Finset (Fin (n+1))) (hT : T.Nonempty) :
    menuErr (normCut ht b) K T hT =
      menuErr (normCut ht b) (Metric.sphere (0 : Schatten 𝕜 n ht) 1) T hT := by
  have hs : IsCompact (Metric.sphere (0 : Schatten 𝕜 n ht) 1) := isCompact_sphere _ _
  apply le_antisymm
  · rw [menuErr_le_iff _ (test_nonempty ht hn hSK) _ _ _ hK]
    intro x hx
    obtain ⟨y, hy, hd⟩ := normCut_radial_witness ht hb hn (hKB hx)
    refine le_trans ?_ (menuPointErr_le_menuErr _ hs T hT hy)
    exact Finset.inf'_mono_fun (fun p _ => hd p)
  · rw [menuErr_le_iff _ (test_nonempty ht hn Set.Subset.rfl) _ _ _ hs]
    exact fun _ hx => menuPointErr_le_menuErr _ hK _ _ (hSK hx)

theorem W_normCut_eq_sphere (ht : 1 ≤ t) (hb : 0 ≤ b) (hn : 0 < n)
    {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K) (hSK : Metric.sphere 0 1 ⊆ K)
    (hKB : K ⊆ Metric.closedBall 0 1) (j : ℕ) :
    W (normCut ht b) K j =
      W (normCut ht b) (Metric.sphere (0 : Schatten 𝕜 n ht) 1) j := by
  unfold W
  simp_rw [menuErr_normCut_eq_sphere ht hb hn hK hSK hKB]

end StructureCompetition.CubicMenus
