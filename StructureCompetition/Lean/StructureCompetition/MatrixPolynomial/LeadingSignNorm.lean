module

public import StructureCompetition.MatrixPolynomial.LeadingSignPolicies

/-!
# The same large test ball for every real norm and either leading sign

Reflection in the target is an isometry for each norm separately.
The test set remains the original operator-norm ball.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace StructureCompetition.MatrixPolynomial.OddRealPoly

open Set

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (P : OddRealPoly)
  (N : RealNorm (hermitianSubmodule 𝕜 n))

noncomputable def normSign : WithNorm N ≃ᵢ WithNorm N :=
  if 0 < P.p.leadingCoeff then IsometryEquiv.refl _
  else (LinearIsometryEquiv.neg ℝ (E := WithNorm N)).toIsometryEquiv

lemma normSign_apply (A : HermitianMat 𝕜 n) :
    withHermitianNorm N (P.matrixSign A) = P.normSign N (withHermitianNorm N A) := by
  unfold matrixSign normSign
  split <;> rfl

lemma normSign_image (S : Set (HermitianMat 𝕜 n)) :
    withHermitianNorm N '' (P.matrixSign '' S) =
      P.normSign N '' (withHermitianNorm N '' S) := by
  rw [image_image,image_image]
  exact congrArg (fun g => g '' S) (funext (P.normSign_apply N))

theorem norm_errors (R : ℝ) :
    let S := fun c => withHermitianNorm N '' (P.evaluate '' componentSet P.evaluate c)
    let T := fun c => withHermitianNorm N '' compOutputs P.positive c
    let K := withHermitianNorm N '' Metric.closedBall (0 : HermitianMat 𝕜 n) R
    W_inf S K = W_inf T K ∧ ∀ j, W S K j = W T K j := by
  let T := fun c => withHermitianNorm N '' compOutputs P.positive c
  let K := withHermitianNorm N '' Metric.closedBall (0 : HermitianMat 𝕜 n) R
  have hK : P.normSign N '' K = K := by
    unfold K
    rw [← P.normSign_image,IsometryEquiv.image_closedBall,P.matrixSign_zero]
  have h := isometry_menu_errors (X := WithNorm N) (Y := WithNorm N) (P.normSign N) T K
  rw [hK] at h
  dsimp only
  unfold componentSet
  rw [P.robust_evaluate]
  simp only [evaluate,Set.image_comp,P.normSign_image]
  exact h

/-- The radius is fixed before choosing the real error norm. -/
theorem large_ball_all_norms (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ N : RealNorm (hermitianSubmodule 𝕜 n),
      let S := fun c => withHermitianNorm N '' (P.evaluate '' componentSet P.evaluate c)
      let K := withHermitianNorm N '' Metric.closedBall (0 : HermitianMat 𝕜 n) R
      W_inf S K = 0 ∧
      (∀ j : ℕ, 1 ≤ j → j < Nat.choose (n+P.tau-1) n → 0 < W S K j) ∧
      (∀ j : ℕ, Nat.choose (n+P.tau-1) n ≤ j → W S K j = 0) := by
  obtain ⟨R₀,hR₀,hτ⟩ := exists_threshold_radius P.positive
  refine ⟨R₀,hR₀,?_⟩
  intro R hR N S K
  obtain ⟨h₀,h₁,h₂⟩ := flagship_main_theorem_any_norm P.positive N (hR₀.trans_le hR) (hτ R hR)
  obtain ⟨hi,he⟩ := P.norm_errors N R
  rw [P.tau_eq]
  exact ⟨hi.trans h₀,fun j hj hl => (h₁ j hj hl).trans_eq (he j).symm,
    fun j hj => (he j).trans (h₂ j hj)⟩

end StructureCompetition.MatrixPolynomial.OddRealPoly
