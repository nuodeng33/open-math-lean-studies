module

public import StructureCompetition.MatrixPolynomial.Main
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Properness in the parameter of the cubic family (§4)

The map retaining the parameter is proper. Forgetting an unrestricted
parameter allows unbounded solutions over a single target.
-/

@[expose] public section

namespace StructureCompetition.CubicMenus

open MatrixPolynomial
open scoped Matrix.Norms.L2Operator

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- Evaluate the manuscript's cubic as an equality of matrices. -/
theorem cubicPoly_val (a : ℝ) (A : HermitianMat 𝕜 n) :
    (matPoly (OddPosLeadPoly.cubicPoly a) A).val =
      A.val ^ 3 - ((3 * a ^ 2 : ℝ) : 𝕜) • A.val := by
  change Polynomial.aeval A.val ((Polynomial.X ^ 3 - Polynomial.C (3 * a ^ 2) * Polynomial.X : Polynomial ℝ).map
    (algebraMap ℝ 𝕜)) = _
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X, map_sub, map_pow, Polynomial.aeval_X, map_mul,
    Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- A scalar output eigenvalue bound in the original input eigenbasis.
No ordering of the transformed eigenvalues is assumed. -/
theorem abs_eval_sortedEig_le_opNorm (P : OddPosLeadPoly) (A : HermitianMat 𝕜 n) (i : Fin n) :
    |P.p.eval (A.sortedEig i)| ≤ ‖(matPoly P A).val‖ := by
  have h : ‖(matPoly P A).val.toEuclideanLin (A.sortedBasis i)‖ ≤
      ‖(matPoly P A).val‖ * ‖A.sortedBasis i‖ :=
    Matrix.l2_opNorm_mulVec (matPoly P A).val (A.sortedBasis i)
  rw [toEuclideanLin_matPoly_sortedBasis, norm_smul, A.sortedBasis.orthonormal.1 i, mul_one,
    mul_one, RCLike.norm_ofReal] at h
  exact h

/-- Every odd positive-leading matrix polynomial is proper. -/
theorem isProperMap_matPoly (P : OddPosLeadPoly) :
    IsProperMap (matPoly (𝕜 := 𝕜) (n := n) P) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_matPoly P, ?_⟩
  intro K hK
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : HermitianMat 𝕜 n)).mp
    hK.isBounded
  obtain ⟨u, hu⟩ := (Filter.tendsto_atTop.mp P.tendsto_atTop (r + 1)).exists_forall_of_atTop
  obtain ⟨l, hl⟩ := (Filter.tendsto_atBot.mp P.tendsto_atBot (-r - 1)).exists_forall_of_atBot
  refine (isCompact_closedBall (0 : HermitianMat 𝕜 n) (|l| + |u|)).of_isClosed_subset
    (hK.isClosed.preimage (continuous_matPoly P)) ?_
  intro A hA
  have hy : dist (matPoly P A) 0 ≤ r := hr hA
  rw [Subtype.dist_eq, show (0 : HermitianMat 𝕜 n).val = 0 from rfl, dist_zero_right] at hy
  rw [Metric.mem_closedBall, Subtype.dist_eq, show (0 : HermitianMat 𝕜 n).val = 0 from rfl,
    dist_zero_right, HermitianMat.opNorm_le_iff _ (by positivity : 0 ≤ |l| + |u|)]
  intro i
  obtain ⟨ha, hb⟩ := abs_le.mp ((abs_eval_sortedEig_le_opNorm P A i).trans hy)
  have h₁ : l < A.sortedEig i := by
    by_contra! h
    have := hl _ h
    linarith
  have h₂ : A.sortedEig i < u := by
    by_contra! h
    have := hu _ h
    linarith
  exact abs_le.mpr ⟨by linarith [neg_abs_le l, abs_nonneg u], by linarith [le_abs_self u, abs_nonneg l]⟩

/-- The family evaluation with its parameter retained in the target. -/
noncomputable def cubicFamily (p : ℝ × HermitianMat 𝕜 n) : ℝ × HermitianMat 𝕜 n :=
  (p.1, matPoly (OddPosLeadPoly.cubicPoly p.1) p.2)

theorem continuous_cubicFamily :
    Continuous (cubicFamily (𝕜 := 𝕜) (n := n)) := by
  refine continuous_fst.prodMk (continuous_induced_rng.mpr ?_)
  change Continuous (fun p : ℝ × HermitianMat 𝕜 n =>
    (matPoly (OddPosLeadPoly.cubicPoly p.1) p.2).val)
  simp only [cubicPoly_val]
  have hA : Continuous (fun p : ℝ × HermitianMat 𝕜 n => p.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  have hc : Continuous (fun p : ℝ × HermitianMat 𝕜 n => ((3 * p.1 ^ 2 : ℝ) : 𝕜)) :=
    RCLike.continuous_ofReal.comp (continuous_const.mul (continuous_fst.pow 2))
  exact (hA.pow 3).sub (hc.smul hA)

theorem surjective_cubicFamily :
    Function.Surjective (cubicFamily (𝕜 := 𝕜) (n := n)) := by
  rintro ⟨a, Y⟩
  obtain ⟨A, rfl⟩ := surjective_matPoly (OddPosLeadPoly.cubicPoly a) Y
  exact ⟨(a, A), rfl⟩

private lemma scalar_cubic_bound (a x : ℝ) :
    |x| ≤ max (2 * |a| + 1) |x ^ 3 - 3 * a ^ 2 * x| := by
  rcases le_or_gt |x| (2 * |a| + 1) with h|h
  · exact le_max_of_le_left h
  apply le_max_of_le_right
  have hx : (2 * |a| + 1) ^ 2 ≤ |x| ^ 2 :=
    pow_le_pow_left₀ (by positivity) h.le 2
  have he : 1 ≤ x ^ 2 - 3 * a ^ 2 := by
    rw [sq_abs] at hx
    nlinarith [sq_abs a, abs_nonneg a, sq_nonneg a]
  rw [show x ^ 3 - 3 * a ^ 2 * x = x * (x ^ 2 - 3 * a ^ 2) from by ring,
    abs_mul, abs_of_nonneg (by linarith : 0 ≤ x ^ 2 - 3 * a ^ 2)]
  exact le_mul_of_one_le_right (abs_nonneg x) he

/-- An explicit bound independent of the matrix size. -/
theorem cubicPoly_norm_bound (a : ℝ) (A : HermitianMat 𝕜 n) :
    ‖A.val‖ ≤ max (2 * |a| + 1) ‖(matPoly (OddPosLeadPoly.cubicPoly a) A).val‖ := by
  apply (HermitianMat.opNorm_le_iff _ (by positivity)).mpr
  intro i
  apply (scalar_cubic_bound a (A.sortedEig i)).trans
  apply max_le_max le_rfl
  simpa only [OddPosLeadPoly.cubicPoly, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] using
      abs_eval_sortedEig_le_opNorm (OddPosLeadPoly.cubicPoly a) A i

/-- Properness holds globally for the map retaining the parameter. -/
theorem isProperMap_cubicFamily :
    IsProperMap (cubicFamily (𝕜 := 𝕜) (n := n)) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_cubicFamily, ?_⟩
  intro K hK
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ × HermitianMat 𝕜 n)).mp
    hK.isBounded
  refine (isCompact_closedBall (0 : ℝ × HermitianMat 𝕜 n) (2 * r + 1)).of_isClosed_subset
    (hK.isClosed.preimage continuous_cubicFamily) ?_
  rintro ⟨a, A⟩ hA
  have h : dist (a, matPoly (OddPosLeadPoly.cubicPoly a) A) (0 : ℝ × HermitianMat 𝕜 n) ≤ r :=
    hr hA
  simp only [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Prod.fst_zero, Prod.snd_zero,
    Real.norm_eq_abs, Subtype.dist_eq, show (0 : HermitianMat 𝕜 n).val = 0 from rfl,
    dist_zero_right] at h ⊢
  have hr0 : 0 ≤ r := (abs_nonneg _).trans h.1
  refine ⟨by linarith [h.1], (cubicPoly_norm_bound a A).trans ?_⟩
  exact max_le (by linarith [h.1]) (by linarith [h.2])

/-- Every fixed parameter gives a proper map. -/
theorem isProperMap_cubicPoly (a : ℝ) :
    IsProperMap (matPoly (𝕜 := 𝕜) (n := n) (OddPosLeadPoly.cubicPoly a)) :=
  isProperMap_matPoly _

/-- Each member has the whole target space as its actual image. -/
theorem range_cubicPoly (a : ℝ) :
    Set.range (matPoly (𝕜 := 𝕜) (n := n) (OddPosLeadPoly.cubicPoly a)) = Set.univ :=
  (surjective_matPoly _).range_eq

/-- Uniform compactness over compact parameter and target sets. -/
theorem isCompact_cubic_solutions {S : Set ℝ} {K : Set (HermitianMat 𝕜 n)}
    (hS : IsCompact S) (hK : IsCompact K) :
    IsCompact {A | ∃ a ∈ S, matPoly (OddPosLeadPoly.cubicPoly a) A ∈ K} := by
  have h := (isProperMap_cubicFamily.isCompact_preimage (hS.prod hK)).image continuous_snd
  convert h using 1
  ext A
  constructor
  · exact fun ⟨a, ha, hA⟩ => ⟨(a, A), ⟨ha, hA⟩, rfl⟩
  · rintro ⟨⟨a, A⟩, ⟨ha, hA⟩, rfl⟩
    exact ⟨a, ha, hA⟩

open Filter Topology

/-- For any convergent parameters and targets, a subsequence of the chosen
preimages converges to an actual preimage at the limiting parameter. -/
theorem cubic_subsequence {a : ℕ → ℝ} {a₀ : ℝ}
    {A : ℕ → HermitianMat 𝕜 n} {Y : HermitianMat 𝕜 n}
    (ha : Tendsto a atTop (𝓝 a₀))
    (hY : Tendsto (fun i => matPoly (OddPosLeadPoly.cubicPoly (a i)) (A i)) atTop (𝓝 Y)) :
    ∃ B : HermitianMat 𝕜 n, matPoly (OddPosLeadPoly.cubicPoly a₀) B = Y ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (A ∘ φ) atTop (𝓝 B) := by
  have hc := isCompact_cubic_solutions ha.isCompact_insert_range hY.isCompact_insert_range
  obtain ⟨B, -, φ, hφ, hB⟩ := hc.tendsto_subseq (x := A) (fun i =>
    ⟨a i, Or.inr ⟨i, rfl⟩, Or.inr ⟨i, rfl⟩⟩)
  refine ⟨B, ?_, φ, hφ, hB⟩
  have h₁ : Tendsto (fun i => matPoly (OddPosLeadPoly.cubicPoly (a (φ i))) (A (φ i)))
      atTop (𝓝 (matPoly (OddPosLeadPoly.cubicPoly a₀) B)) :=
    (continuous_cubicFamily.snd.tendsto (a₀, B)).comp ((ha.comp hφ.tendsto_atTop).prodMk_nhds hB)
  exact tendsto_nhds_unique h₁ (hY.comp hφ.tendsto_atTop)

/-- With the parameter unrestricted, even a zero target has solutions
of arbitrarily large norm in each positive dimension. -/
theorem cubic_unbounded_zero_fiber (hn : 1 ≤ n) (R : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∃ A : HermitianMat 𝕜 n, R < ‖A.val‖ ∧
      matPoly (OddPosLeadPoly.cubicPoly a) A = 0 := by
  let a := |R| + 1
  let x := Real.sqrt 3 * a
  let A : HermitianMat 𝕜 n := HermitianMat.diag (fun _ => x)
  have ha : 0 < a := by unfold a; positivity
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs' : 1 ≤ Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have hx : R < x :=
    (show R < a by unfold a; linarith [le_abs_self R]).trans_le (le_mul_of_one_le_left ha.le hs')
  refine ⟨a, ha, A, ?_, ?_⟩
  · have h := (HermitianMat.opNorm_le_iff A (norm_nonneg _)).mp le_rfl ⟨0, hn⟩
    rw [show A.sortedEig = (fun _ => x) from HermitianMat.sortedEig_diag monotone_const] at h
    exact hx.trans_le ((le_abs_self _).trans h)
  · have hx2 : x ^ 2 = 3 * a ^ 2 := by rw [show x = Real.sqrt 3 * a from rfl, mul_pow, hs]
    have hz : (OddPosLeadPoly.cubicPoly a).p.eval x = 0 := by
      simp only [OddPosLeadPoly.cubicPoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C]
      rw [pow_succ, hx2, sub_self]
    rw [show A = HermitianMat.diag (fun _ => x) from rfl, matPoly_diag]
    apply Subtype.ext
    change Matrix.diagonal (fun _ : Fin n => (((OddPosLeadPoly.cubicPoly a).p.eval x : ℝ) : 𝕜)) = 0
    simp [hz]

/-- Projection away from the parameter destroys properness. -/
theorem not_isProperMap_cubic_forget_parameter (hn : 1 ≤ n) :
    ¬ IsProperMap (fun p : ℝ × HermitianMat 𝕜 n =>
      matPoly (OddPosLeadPoly.cubicPoly p.1) p.2) := by
  intro h
  have hb := ((h.isCompact_preimage (isCompact_singleton (x := (0 : HermitianMat 𝕜 n)))).image
    continuous_snd).isBounded
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : HermitianMat 𝕜 n)).mp hb
  obtain ⟨a, -, A, hA, hy⟩ := cubic_unbounded_zero_fiber (𝕜 := 𝕜) hn R
  have hle : dist A 0 ≤ R := hR (show A ∈ _ from ⟨(a, A), hy, rfl⟩)
  rw [Subtype.dist_eq, show (0 : HermitianMat 𝕜 n).val = 0 from rfl, dist_zero_right] at hle
  exact hA.not_ge hle

end StructureCompetition.CubicMenus
