module
public import AdaptiveComponents
public import CubicPolicies
public import CubicThreshold
public import MatrixNormPolicies
public import MatrixPolicies
public import StructureCompetition.CubicMenus.Exact
public import StructureCompetition.CubicTransition.Coverage
public import StructureCompetition.CubicTransition.CriticalLaw
public import StructureCompetition.MatrixPolynomial.GlobalPresentation
public import StructureCompetition.MatrixPolynomial.MaximalCover
public import StructureCompetition.Spacing.Counterexample
public import StructureCompetition.Spacing.Main
public import StructureCompetition.Spacing.Sequence
public import StructureCompetition.Symmetric.ComponentErrors
public import StructureCompetition.Symmetric.FramePaths
public import StructureCompetition.Symmetric.RawOvercomplete

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace StructureCompetition.BookEight
open MatrixPolynomial
open scoped Matrix Matrix.Norms.Elementwise
section
variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
/-- The direct weighted sum of Hermitian outer products in raw coordinates. -/
def sumRaw (P : RankOneAtom.Raw 𝕜 n m) : HermMat 𝕜 n :=
  ∑ i, (P i).1 • HermMat.rankOne (P i).2
/-- All closed outputs of actual raw components, without imposing sign labels. -/
def rawClosed (𝕜 : Type*) [RCLike 𝕜] (n m : ℕ)
    (c : ConnectedComponents (robustLocus (sumRaw (𝕜 := 𝕜) (n := n) (m := m)))) :=
  closure (sumRaw '' componentSet sumRaw c)
/-- At least as many raw columns as the dimension suffice for zero error, even with a single component and an arbitrary norm. -/
theorem raw_all_menus (hn : 1 ≤ n) (hm : n ≤ m) (N : RealNorm (HermMat 𝕜 n)) :
    WithNorm.W_inf_norm N (rawClosed 𝕜 n m) = 0 ∧
      ∀ j ≥ 1, WithNorm.W_norm N (rawClosed 𝕜 n m) j = 0 := RankOneAtom.raw_all_menus hn hm N
end
/-- The Schatten t norm, given by the t-sum of absolute eigenvalues. -/
def spectralSize {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (t : ℝ) (Y : HermMat 𝕜 n) : ℝ :=
  (∑ i, |HermMat.eigDesc Y i| ^ t) ^ (1/t)
/-- The displayed formula is subadditive, absolutely homogeneous and definite. -/
theorem spectralSize_laws (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (t : ℝ) (ht : 1 ≤ t) :
    (∀ X Y : HermMat 𝕜 n, spectralSize t (X+Y) ≤ spectralSize t X + spectralSize t Y) ∧
    (∀ (r : ℝ) (X : HermMat 𝕜 n), spectralSize t (r • X) = |r| * spectralSize t X) ∧
    (∀ X : HermMat 𝕜 n, spectralSize t X = 0 → X = 0) := by
  let N := StructureCompetition.schattenNorm 𝕜 n t ht
  exact ⟨N.map_add_le',N.map_smul',N.eq_zero_of_map_eq_zero'⟩
/-- Package this explicit eigenvalue formula with its norm laws. -/
def spectralMetric (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (t : ℝ) (ht : 1 ≤ t) : RealNorm (HermMat 𝕜 n) where
  toFun := spectralSize t
  map_add_le' := (spectralSize_laws 𝕜 n t ht).1
  map_smul' := (spectralSize_laws 𝕜 n t ht).2.1
  eq_zero_of_map_eq_zero' := (spectralSize_laws 𝕜 n t ht).2.2
section
open RankOneAtom
variable {n m : ℕ}
/-- For the effective components, both the adaptive error and one-component error have exact formulas. -/
theorem component_schatten (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m ≤ n)
    (t : ℝ) (ht : 1 ≤ t) :
    (WithNorm.W_inf_norm (spectralMetric 𝕜 n t ht) (outputs 𝕜 n m)) ^ t =
      1 - (m : ℝ) / (n : ℝ) ∧
    (WithNorm.W_norm (spectralMetric 𝕜 n t ht) (outputs 𝕜 n m) 1) ^ t =
      1 - ((m / 2 : ℕ) : ℝ) / (n : ℝ) := RankOneAtom.component_schatten 𝕜 h2 hm t ht
end
end StructureCompetition.BookEight
namespace StructureCompetition.BookEight
open MatrixPolynomial CubicMenus
open scoped Matrix Matrix.Norms.L2Operator
open Polynomial
universe u
lemma cubic_natDegree (a : ℝ) :
    (X ^ 3 - C (3 * a ^ 2) * X : ℝ[X]).natDegree = 3 := by
  have h1 : (X ^ 3 : ℝ[X]).natDegree = 3 := Polynomial.natDegree_X_pow 3
  have h2 : (C (3 * a ^ 2) * X : ℝ[X]).natDegree ≤ 1 := by
    calc (C (3 * a ^ 2) * X : ℝ[X]).natDegree
        ≤ (C (3 * a ^ 2) : ℝ[X]).natDegree + (X : ℝ[X]).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (show _ < _ from h2.trans_lt ((show (1:ℕ) < 3 from Nat.lt_succ_of_le (Nat.le_succ 1)).trans_eq h1.symm)), h1]
/-- The scalar cubic evaluated in the matrix functional calculus. -/
noncomputable def cubicPoly (a : ℝ) : OddPosLeadPoly where
  p := X ^ 3 - C (3 * a ^ 2) * X
  odd_deg := by rw [cubic_natDegree]; exact ⟨1, rfl⟩
  pos_lead := by
    have h1 : (X ^ 3 : ℝ[X]).natDegree = 3 := Polynomial.natDegree_X_pow 3
    have h2 : (C (3 * a ^ 2) * X : ℝ[X]).natDegree ≤ 1 := by
      calc (C (3 * a ^ 2) * X : ℝ[X]).natDegree
          ≤ (C (3 * a ^ 2) : ℝ[X]).natDegree + (X : ℝ[X]).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
    have hdeg_lt : (C (3 * a ^ 2) * X : ℝ[X]).degree < (X ^ 3 : ℝ[X]).degree :=
      Polynomial.degree_lt_degree (show _ < _ from h2.trans_lt ((show (1:ℕ) < 3 from Nat.lt_succ_of_le (Nat.le_succ 1)).trans_eq h1.symm))
    rw [Polynomial.leadingCoeff_sub_of_degree_lt hdeg_lt]
    simp
/-- Hermitian matrices with the specified Schatten metric. -/
abbrev SchattenTarget (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) {t : ℝ} (ht : 1 ≤ t) :=
  WithNorm (spectralMetric 𝕜 n t ht)
variable {𝕜 : Type*} [RCLike 𝕜] {n k : ℕ} {a t α : ℝ}
/-- Change only the target metric, keeping every entry unchanged. -/
def embedTarget (ht : 1 ≤ t) (A : HermitianMat 𝕜 n) : SchattenTarget 𝕜 n ht :=
  WithNorm.ofX (spectralMetric 𝕜 n t ht) ⟨A.val,A.property⟩
/-- The cut subset in the chosen metric. -/
def sampleCut (ht : 1 ≤ t) (b : ℝ) (p : Fin (n+1)) : Set (SchattenTarget 𝕜 n ht) :=
  embedTarget ht '' cut b p
/-- The cubic matrix map followed by the entrywise identity on its target. -/
def sampleCubic (ht : 1 ≤ t) (a : ℝ) : HermitianMat 𝕜 n → SchattenTarget 𝕜 n ht :=
  embedTarget ht ∘ matPoly (cubicPoly a)
/-- For compact targets between the unit sphere and ball, both policies have the same exact zero-error threshold. -/
theorem cubic_threshold (ht : 1 ≤ t) (ha : 0 < a) (hn : 0 < n)
    {K : Set (SchattenTarget 𝕜 n ht)} (hK : IsCompact K)
    (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1)
    {j : ℕ} (hj : 1 ≤ j) :
    let k := cutCount n (outlierCap n (2*a^3) t)
    W_inf_R (sampleCubic ht a) K = 0 ∧ W_inf_M (sampleCubic ht a) K = 0 ∧
    W_R (sampleCubic ht a) K j = W_M (sampleCubic ht a) K j ∧
    (W_R (sampleCubic ht a) K j = 0 ↔ k ≤ j) ∧ (0 < W_R (sampleCubic ht a) K j ↔ j < k) := CubicMenus.cubic_threshold ht ha hn hK hSK hKB hj
/-- Arbitrary semialgebraic presentations retain zero adaptive error and the lower bounds from the spectral cuts. -/
theorem cubic_actual_presentation (ht : 1 ≤ t) (ha : 0 < a)
    {Q : Type*} [TopologicalSpace Q] (q : Q → HermitianMat 𝕜 n)
    (hq : SemiGeometry.Presents (toHermitianSubmodule (𝕜 := 𝕜) (n := n)) q)
    {K : Set (SchattenTarget 𝕜 n ht)} (hK : IsCompact K) (hne : K.Nonempty) {j : ℕ} (hj : 1 ≤ j) :
    W_inf_R (sampleCubic ht a ∘ q) K = 0 ∧ W_inf_M (sampleCubic ht a ∘ q) K = 0 ∧
    W (sampleCut ht (2*a^3)) K j ≤ W_R (sampleCubic ht a ∘ q) K j ∧
    W (sampleCut ht (2*a^3)) K j ≤ W_M (sampleCubic ht a ∘ q) K j := ChapterEight.cubic_actual_presentation ht ha q hq hK hne hj
/-- Strict one-policy advantage in every semialgebraic presentation is equivalent to the strict outlier inequality. -/
theorem cubic_all_actual_iff {𝕜 : Type u} [RCLike 𝕜] {n : ℕ} {t a : ℝ}
    (ht : 1 ≤ t) (ha : 0 < a) (hn : 0 < n)
    {K : Set (SchattenTarget 𝕜 n ht)} (hK : IsCompact K)
    (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1) :
    (∀ (Q : Type u) [TopologicalSpace Q] (q : Q → HermitianMat 𝕜 n),
      SemiGeometry.Presents (toHermitianSubmodule (𝕜 := 𝕜) (n := n)) q →
      W_inf_R (sampleCubic ht a ∘ q) K < W_R (sampleCubic ht a ∘ q) K 1 ∧
      W_inf_M (sampleCubic ht a ∘ q) K < W_M (sampleCubic ht a ∘ q) K 1) ↔
      n < 2 * outlierCap n (2*a^3) t := ChapterEight.cubic_all_actual_iff ht ha hn hK hSK hKB
/-- At or above the stated critical parameter both component rules have zero error at budget k. -/
theorem critical_zero (ht : 1 ≤ t) (ha : 0 < a) (hn : 0 < n) (hk : 0 < k)
    (hα : 1/t ≤ α) (he : 2*a^3 = CubicTransition.criticalHeight t α n k)
    {K : Set (SchattenTarget 𝕜 n ht)} (hK : IsCompact K)
    (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1) :
    W_R (sampleCubic ht a) K k = 0 ∧ W_M (sampleCubic ht a) K k = 0 := CubicTransition.critical_zero ht ha hn hk hα he hK hSK hKB
end StructureCompetition.BookEight

end
#print axioms StructureCompetition.ChapterEight.adaptive_component_errors
#print axioms StructureCompetition.ChapterEight.dense_of_component_cover
#print axioms StructureCompetition.RankOneAtom.component_count
#print axioms StructureCompetition.MatrixPolynomial.OddPosLeadPoly.minimum_cover_maximalClosedOutputs
#print axioms StructureCompetition.MatrixPolynomial.global_presentation_isLeast
#print axioms StructureCompetition.ChapterEight.flagship_actual_semialgebraic
#print axioms StructureCompetition.ChapterEight.flagship_actual_any_norm
#print axioms StructureCompetition.Spacing.spacing
#print axioms StructureCompetition.Spacing.Assumptions.of_sequential
#print axioms StructureCompetition.Spacing.Oscillation.threshold_not_sequential
#print axioms StructureCompetition.CubicTransition.critical_sequential_law
#print axioms StructureCompetition.BookEight.raw_all_menus
#print axioms StructureCompetition.BookEight.spectralSize_laws
#print axioms StructureCompetition.BookEight.component_schatten
#print axioms StructureCompetition.BookEight.cubic_threshold
#print axioms StructureCompetition.BookEight.cubic_actual_presentation
#print axioms StructureCompetition.BookEight.cubic_all_actual_iff
#print axioms StructureCompetition.BookEight.critical_zero
