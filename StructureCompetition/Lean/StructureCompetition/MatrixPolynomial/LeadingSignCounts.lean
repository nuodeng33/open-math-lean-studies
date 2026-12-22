module

public import StructureCompetition.MatrixPolynomial.LeadingSignRanges
public import StructureCompetition.MatrixPolynomial.LeadingSignTransport

/-!
# Actual cover sizes and error curves without a leading-sign hypothesis

All counts below use the closed scalar images of the original
polynomial, and the component sets of its actual matrix evaluation.
-/

@[expose] public section

open scoped ENNReal Matrix.Norms.L2Operator

namespace StructureCompetition.MatrixPolynomial

open Set

section Cover

variable {X Y Z ι : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [TopologicalSpace Z]

/-- The cardinalities of finite global covers by actual closed outputs. -/
def globalCoverSizes (f : Z → X) : Set ℕ :=
  {m | ∃ T : Finset (ConnectedComponents (robustLocus f)), T.card = m ∧
    univ ⊆ ⋃ c ∈ T, closure (f '' componentSet f c)}

private lemma image_cover (e : X ≃ᵢ Y) (S : ι → Set X) (T : Finset ι) :
    (univ ⊆ ⋃ i ∈ T, closure (e '' S i)) ↔ univ ⊆ ⋃ i ∈ T, closure (S i) := by
  have him : (⋃ i ∈ T, closure (e '' S i)) = e '' (⋃ i ∈ T, closure (S i)) := by
    have hc (i : ι) : closure (e '' S i) = e '' closure (S i) :=
      (e.toHomeomorph.image_closure _).symm
    simp only [hc, Set.image_iUnion]
  rw [him]
  constructor
  · intro h x _
    obtain ⟨z,hz,hzx⟩ := h (mem_univ (e x))
    exact e.injective hzx ▸ hz
  · intro h y _
    obtain ⟨x,rfl⟩ := e.surjective y
    exact mem_image_of_mem _ (h (mem_univ _))

theorem globalCoverSizes_isometry (e : X ≃ᵢ Y) {f : Z → X} (hs : Function.Surjective f) :
    globalCoverSizes (e ∘ f) = globalCoverSizes f := by
  unfold globalCoverSizes componentSet
  rw [output_robust_isometry e hs]
  simp only [Set.image_comp, image_cover]

end Cover

namespace OddRealPoly

variable {𝕜 : Type*} [RCLike 𝕜] {n j : ℕ} {δ R : ℝ} (P : OddRealPoly)

/-- Exact cardinality in (1), with a covering family and a lower bound
for every finite family. -/
theorem exact_count :
    IsLeast (globalCoverSizes (P.evaluate (𝕜 := 𝕜) (n := n)))
      (Nat.choose (n + P.tau - 1) n) := by
  rw [evaluate,globalCoverSizes_isometry _ (surjective_matPoly P.positive),P.tau_eq]
  obtain ⟨hex,hlo⟩ := exact_global_strategy_count (𝕜 := 𝕜) (n := n) P.positive
  exact ⟨hex, by rintro _ ⟨T,rfl,hT⟩; exact hlo T hT⟩

theorem count_le_degree (n : ℕ) :
    Nat.choose (n + P.tau - 1) n ≤ Nat.choose (n + (P.p.natDegree - 1)/2) n := by
  rw [P.tau_eq,← P.positive_degree]
  exact P.positive.strategyCount_le_degree_bound n

theorem global_error (j : ℕ) :
    globalW_R (P.evaluate (𝕜 := 𝕜) (n := n)) j = globalW (compOutputs (𝕜 := 𝕜) (n := n) P.positive) j := by
  rw [evaluate,output_global_isometry _ (surjective_matPoly P.positive)]
  rfl

theorem global_curve (hδ : 0 ≤ δ) (hj : 1 ≤ j) :
    globalW_R (P.evaluate (𝕜 := 𝕜) (n := n)) j ≤ ENNReal.ofReal δ ↔
      Nat.choose (n + P.coverCount δ univ - 1) n ≤ j := by
  rw [P.global_error, P.coverCount_global hδ]
  exact globalW_le_iff P.positive hδ hj

theorem global_infinite (hj : 1 ≤ j) :
    globalW_R (P.evaluate (𝕜 := 𝕜) (n := n)) j = ∞ ↔ 1 < P.tau ∧ j ≤ n := by
  rw [P.global_error,P.tau_eq]
  exact globalW_eq_top_iff P.positive hj

theorem ball_errors (R : ℝ) :
    let K := Metric.closedBall (0 : HermitianMat 𝕜 n) R
    W_inf_R P.evaluate K = W_inf (compOutputs P.positive) K ∧
    ∀ j, W_R P.evaluate K j = W (compOutputs P.positive) K j := by
  have h := output_menu_isometry (X := HermitianMat 𝕜 n) (Y := HermitianMat 𝕜 n)
    P.matrixSign (surjective_matPoly P.positive) (Metric.closedBall 0 R)
  rw [IsometryEquiv.image_closedBall,P.matrixSign_zero] at h
  exact h

theorem ball_curve (hR : 0 < R) (hδ : 0 ≤ δ) (hj : 1 ≤ j) :
    W_R (P.evaluate (𝕜 := 𝕜) (n := n)) (Metric.closedBall 0 R) j ≤ δ ↔
      Nat.choose (n + P.coverCount δ (Icc (-R) R) - 1) n ≤ j := by
  rw [(P.ball_errors R).2 j,P.coverCount_ball R hδ]
  exact W_le_iff_ball P.positive hR hδ hj

/-- The singleton-alphabet case is handled separately from (5). -/
theorem sphere_curve (hn : 1 ≤ n) (hR : 0 < R) (hδ : 0 ≤ δ) (hj : 1 ≤ j) :
    let τ := P.coverCount δ (Icc (-R) R)
    W_R (P.evaluate (𝕜 := 𝕜) (n := n)) (Metric.sphere 0 R) j ≤ δ ↔
      (if τ ≤ 1 then 1 else Nat.choose (n+τ-1) n - Nat.choose (n+τ-3) n) ≤ j := by
  have h := (output_menu_isometry (X := HermitianMat 𝕜 n) (Y := HermitianMat 𝕜 n)
    P.matrixSign (surjective_matPoly P.positive) (Metric.sphere 0 R)).2 j
  rw [IsometryEquiv.image_sphere,P.matrixSign_zero] at h
  dsimp only
  rw [evaluate,h,P.coverCount_ball R hδ]
  split
  next hτ =>
    exact iff_of_true (W_le_sphere_of_tau_eq_one P.positive hn hR hδ
      (le_antisymm hτ (tauBall_pos P.positive hR hδ)) hj) hj
  exact W_le_iff_sphere_of_two_le P.positive hn hR hδ (by omega) hj

end OddRealPoly

end StructureCompetition.MatrixPolynomial
